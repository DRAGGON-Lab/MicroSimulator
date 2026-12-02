#include "flow.cuh"

namespace microsimulator::cuda {
namespace {

constexpr std::uint32_t threads_per_block = 256;

struct Coordinate {
  std::uint32_t values[3];
};

struct FaceCoordinate {
  std::uint32_t component;
  Coordinate coordinate;
  Coordinate dimensions;
};

__device__ std::uint32_t site_index(const Coordinate& coordinate, const FlowGridParameters& grid) {
  return (coordinate.values[0] * grid.dimensions[1] + coordinate.values[1]) * grid.dimensions[2] +
         coordinate.values[2];
}

__device__ Coordinate site_coordinate(std::uint32_t index, const FlowGridParameters& grid) {
  Coordinate result{};
  result.values[2] = index % grid.dimensions[2];
  index /= grid.dimensions[2];
  result.values[1] = index % grid.dimensions[1];
  result.values[0] = index / grid.dimensions[1];
  return result;
}

__device__ FaceCoordinate face_coordinate(std::uint32_t index, const FlowGridParameters& grid) {
  const auto component =
      index < grid.face_offsets[1] ? 0U : (index < grid.face_offsets[2] ? 1U : 2U);
  auto local = index - grid.face_offsets[component];
  FaceCoordinate result{.component = component};
  for (std::uint32_t axis = 0; axis < 3; ++axis) {
    result.dimensions.values[axis] = grid.dimensions[axis] + (axis == component ? 1U : 0U);
  }
  result.coordinate.values[2] = local % result.dimensions.values[2];
  local /= result.dimensions.values[2];
  result.coordinate.values[1] = local % result.dimensions.values[1];
  result.coordinate.values[0] = local / result.dimensions.values[1];
  return result;
}

__device__ std::uint32_t face_index(std::uint32_t component, const Coordinate& coordinate,
                                    const FlowGridParameters& grid) {
  if (component == 0) {
    return grid.face_offsets[0] +
           (coordinate.values[0] * grid.dimensions[1] + coordinate.values[1]) * grid.dimensions[2] +
           coordinate.values[2];
  }
  if (component == 1) {
    return grid.face_offsets[1] +
           (coordinate.values[0] * (grid.dimensions[1] + 1) + coordinate.values[1]) *
               grid.dimensions[2] +
           coordinate.values[2];
  }
  return grid.face_offsets[2] +
         (coordinate.values[0] * grid.dimensions[1] + coordinate.values[1]) *
             (grid.dimensions[2] + 1) +
         coordinate.values[2];
}

__device__ float harmonic_mean(float first, float second) {
  const auto sum = first + second;
  return sum > 0.0F ? 2.0F * first * second / sum : 0.0F;
}

__global__ void depth_flow_operator_double(const double* input, const std::uint32_t* neighbors,
                                           const float* conductance,
                                           const float* boundary_conductance, double* output,
                                           DepthFlowScales scales, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= count) return;
  // The site's coupling to the pressures held beyond its open exterior faces.
  double result = static_cast<double>(boundary_conductance[index]) * input[index];
  for (std::uint32_t slot = 0; slot < 6; ++slot) {
    const auto neighbor = neighbors[6 * index + slot];
    if (neighbor == 0xffffffffU) continue;
    const auto scaled =
        static_cast<double>(conductance[6 * index + slot]) * scales.inverse_square[slot / 2];
    result += scaled * (input[index] - input[neighbor]);
  }
  output[index] = result;
}

__global__ void depth_flow_scatter(const double* active, const std::uint32_t* sites,
                                   double* pressure, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) pressure[sites[index]] = active[index];
}

__global__ void depth_flow_velocity_double(const double* pressure, const float* mobility,
                                           const float* face_conductance,
                                           const float* face_pressure, float* velocity,
                                           FlowGridParameters grid) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= grid.total_face_count) return;
  const auto face = face_coordinate(index, grid);
  const auto component = face.component;
  const auto has_lower = face.coordinate.values[component] > 0;
  const auto has_upper = face.coordinate.values[component] < grid.dimensions[component];
  auto lower_coordinate = face.coordinate;
  if (has_lower) --lower_coordinate.values[component];
  const auto lower = has_lower ? site_index(lower_coordinate, grid) : 0;
  const auto upper = has_upper ? site_index(face.coordinate, grid) : 0;
  const auto spacing = static_cast<double>(grid.spacing[component]);
  double value = 0.0;
  if (has_lower && has_upper) {
    value = -static_cast<double>(harmonic_mean(mobility[lower], mobility[upper])) *
            (pressure[upper] - pressure[lower]) / spacing;
  } else {
    // An exterior face: closed unless it carries a conductance to the
    // pressure held beyond it.
    const auto site = has_upper ? upper : lower;
    value = static_cast<double>(face_conductance[index]) *
            (static_cast<double>(face_pressure[index]) - pressure[site]);
  }
  velocity[index] = static_cast<float>(value);
}

__global__ void resolved_flow_momentum(const float* input, const std::uint8_t* active,
                                       const std::uint8_t* exists, const float* face_drag,
                                       float* output, FlowGridParameters grid) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= grid.total_face_count) {
    return;
  }
  if (active[index] == 0) {
    output[index] = 0.0F;
    return;
  }
  const auto face = face_coordinate(index, grid);
  auto result = face_drag[index] * input[index];
  for (std::uint32_t axis = 0; axis < 3; ++axis) {
    if (grid.dimensions[axis] == 1) {
      continue;
    }
    for (int offset = -1; offset <= 1; offset += 2) {
      const auto in_bounds = offset < 0
                                 ? face.coordinate.values[axis] > 0
                                 : face.coordinate.values[axis] + 1 < face.dimensions.values[axis];
      std::uint32_t neighbor_index = 0;
      if (in_bounds) {
        auto coordinate = face.coordinate;
        if (offset < 0) {
          --coordinate.values[axis];
        } else {
          ++coordinate.values[axis];
        }
        neighbor_index = face_index(face.component, coordinate, grid);
      }
      float neighbor = 0.0F;
      if (axis == face.component) {
        neighbor = in_bounds ? input[neighbor_index] : input[index];
      } else if (in_bounds && exists[neighbor_index] != 0) {
        neighbor = input[neighbor_index];
      } else {
        neighbor = -input[index];
      }
      result -= (neighbor - input[index]) * grid.inverse_spacing_squared[axis];
    }
  }
  output[index] = result;
}

__global__ void resolved_flow_gradient(const float* pressure, const std::uint8_t* fluid,
                                       const std::uint8_t* active, float* gradient,
                                       FlowGridParameters grid) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= grid.total_face_count) {
    return;
  }
  if (active[index] == 0) {
    gradient[index] = 0.0F;
    return;
  }
  const auto face = face_coordinate(index, grid);
  const auto component = face.component;
  const auto has_lower = face.coordinate.values[component] > 0;
  const auto has_upper = face.coordinate.values[component] < grid.dimensions[component];
  auto lower_coordinate = face.coordinate;
  if (has_lower) {
    --lower_coordinate.values[component];
  }
  const auto lower = has_lower ? site_index(lower_coordinate, grid) : 0;
  const auto upper = has_upper ? site_index(face.coordinate, grid) : 0;
  const auto lower_value = has_lower && fluid[lower] != 0 ? pressure[lower] : 0.0F;
  const auto upper_value = has_upper && fluid[upper] != 0 ? pressure[upper] : 0.0F;
  gradient[index] = (upper_value - lower_value) / grid.spacing[component];
}

__global__ void resolved_flow_divergence(const float* velocity, const std::uint8_t* fluid,
                                         float* divergence, FlowGridParameters grid) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= grid.site_count) {
    return;
  }
  if (fluid[index] == 0) {
    divergence[index] = 0.0F;
    return;
  }
  const auto coordinate = site_coordinate(index, grid);
  auto result = 0.0F;
  for (std::uint32_t component = 0; component < 3; ++component) {
    auto upper = coordinate;
    ++upper.values[component];
    result += (velocity[face_index(component, upper, grid)] -
               velocity[face_index(component, coordinate, grid)]) /
              grid.spacing[component];
  }
  divergence[index] = result;
}

// What the velocity of `component` carries of itself through the side that
// the control volume of its face at `at` shares with that of the next face
// along `axis`.
__device__ float momentum_flux(const float* velocity, const std::uint8_t* exists,
                               std::uint32_t component, const Coordinate& at,
                               const Coordinate& dimensions, std::uint32_t axis,
                               const FlowGridParameters& grid) {
  auto next = at;
  ++next.values[axis];
  const auto here = face_index(component, at, grid);
  const auto there = face_index(component, next, grid);
  auto carrier = 0.0F;
  if (axis == component) {
    carrier = 0.5F * (velocity[here] + velocity[there]);
  } else {
    // A wall lies between two faces unless fluid touches both.
    if (exists[here] == 0 || exists[there] == 0) {
      return 0.0F;
    }
    // The side spans the faces of `axis` above the two sites beside the
    // face, or above the one site an exterior face has.
    auto sum = 0.0F;
    auto count = 0.0F;
    if (at.values[component] > 0) {
      auto site = at;
      --site.values[component];
      ++site.values[axis];
      sum += velocity[face_index(axis, site, grid)];
      count += 1.0F;
    }
    if (at.values[component] < grid.dimensions[component]) {
      auto site = at;
      ++site.values[axis];
      sum += velocity[face_index(axis, site, grid)];
      count += 1.0F;
    }
    carrier = sum / count;
  }
  const auto forward = carrier >= 0.0F;
  const auto upwind = velocity[forward ? here : there];
  const auto downwind = velocity[forward ? there : here];
  auto far = upwind;
  auto beyond = forward ? at : next;
  const auto inside =
      forward ? at.values[axis] > 0 : next.values[axis] + 1 < dimensions.values[axis];
  if (inside) {
    if (forward) {
      --beyond.values[axis];
    } else {
      ++beyond.values[axis];
    }
    const auto index = face_index(component, beyond, grid);
    if (axis == component || exists[index] != 0) {
      far = velocity[index];
    }
  }
  const auto ahead = downwind - upwind;
  const auto behind = upwind - far;
  auto increment = 0.0F;
  if (ahead != 0.0F && behind * ahead > 0.0F) {
    const auto ratio = behind / ahead;
    increment = 0.5F * (2.0F * ratio / (1.0F + ratio)) * ahead;
  }
  return carrier * (upwind + increment);
}

// The divergence of the flux of momentum, div(u u), at every face that
// carries flow.
__global__ void resolved_flow_convection(const float* velocity, const std::uint8_t* active,
                                         const std::uint8_t* exists, float* output,
                                         FlowGridParameters grid) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= grid.total_face_count) {
    return;
  }
  if (active[index] == 0) {
    output[index] = 0.0F;
    return;
  }
  const auto face = face_coordinate(index, grid);
  auto result = 0.0F;
  for (std::uint32_t axis = 0; axis < 3; ++axis) {
    if (grid.dimensions[axis] == 1) {
      continue;
    }
    const auto through_end = axis == face.component ? velocity[index] * velocity[index] : 0.0F;
    auto upper = through_end;
    auto lower = through_end;
    if (face.coordinate.values[axis] + 1 < face.dimensions.values[axis]) {
      upper = momentum_flux(velocity, exists, face.component, face.coordinate, face.dimensions,
                            axis, grid);
    }
    if (face.coordinate.values[axis] > 0) {
      auto below = face.coordinate;
      --below.values[axis];
      lower = momentum_flux(velocity, exists, face.component, below, face.dimensions, axis, grid);
    }
    result += (upper - lower) / grid.spacing[axis];
  }
  output[index] = result;
}

__global__ void resolved_flow_wall_shear(const float* velocity, const std::uint8_t* fluid,
                                         float* shear, FlowGridParameters grid,
                                         WallShearParameters parameters) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= grid.site_count) {
    return;
  }
  if (fluid[index] == 0) {
    shear[index] = 0.0F;
    return;
  }
  const auto at = site_coordinate(index, grid);
  float here[3];
  for (std::uint32_t component = 0; component < 3; ++component) {
    auto upper = at;
    ++upper.values[component];
    here[component] = 0.5F * (velocity[face_index(component, at, grid)] +
                              velocity[face_index(component, upper, grid)]);
  }
  auto largest = 0.0F;
  for (std::uint32_t normal = 0; normal < 3; ++normal) {
    if (grid.dimensions[normal] == 1) {
      continue;
    }
    for (int offset = -1; offset <= 1; offset += 2) {
      const auto inside =
          offset < 0 ? at.values[normal] > 0 : at.values[normal] + 1 < grid.dimensions[normal];
      auto wall = false;
      if (inside) {
        auto neighbor = at;
        neighbor.values[normal] = offset < 0 ? at.values[normal] - 1 : at.values[normal] + 1;
        wall = fluid[site_index(neighbor, grid)] == 0;
      } else if (parameters.periodic[normal] == 0) {
        auto face = at;
        if (offset > 0) {
          ++face.values[normal];
        }
        wall = velocity[face_index(normal, face, grid)] == 0.0F;
      }
      if (!wall) {
        continue;
      }
      auto square = 0.0F;
      for (std::uint32_t tangent = 0; tangent < 3; ++tangent) {
        if (tangent != normal) {
          square += here[tangent] * here[tangent];
        }
      }
      largest = fmaxf(largest, 2.0F * parameters.viscosity * sqrtf(square) / grid.spacing[normal]);
    }
  }
  shear[index] = largest;
}

__global__ void flow_pcg_initialize(const float* right_hand_side, const float* diagonal,
                                    float* solution, float* residual, float* preconditioned,
                                    float* direction, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= count) {
    return;
  }
  const auto value = right_hand_side[index];
  const auto scaled = diagonal[index] > 0.0F ? value / diagonal[index] : 0.0F;
  solution[index] = 0.0F;
  residual[index] = value;
  preconditioned[index] = scaled;
  direction[index] = scaled;
}

__global__ void flow_pcg_update(float* solution, float* residual, const float* direction,
                                const float* transformed, float alpha, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    solution[index] += alpha * direction[index];
    residual[index] -= alpha * transformed[index];
  }
}

__global__ void flow_pcg_precondition(const float* residual, const float* diagonal,
                                      float* preconditioned, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    preconditioned[index] = diagonal[index] > 0.0F ? residual[index] / diagonal[index] : 0.0F;
  }
}

__global__ void flow_pcg_direction(const float* preconditioned, float* direction, float beta,
                                   std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    direction[index] = preconditioned[index] + beta * direction[index];
  }
}

__global__ void depth_flow_pcg_initialize(const double* right_hand_side, const float* diagonal,
                                          double* solution, double* residual,
                                          double* preconditioned, double* direction,
                                          std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= count) return;
  const auto value = right_hand_side[index];
  const auto scaled = diagonal[index] > 0.0F ? value / diagonal[index] : 0.0;
  solution[index] = 0.0;
  residual[index] = value;
  preconditioned[index] = scaled;
  direction[index] = scaled;
}

__global__ void depth_flow_pcg_update(double* solution, double* residual, const double* direction,
                                      const double* transformed, const double* scalars,
                                      std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    const auto alpha = scalars[depth_alpha];
    solution[index] += alpha * direction[index];
    residual[index] -= alpha * transformed[index];
  }
}

__global__ void depth_flow_pcg_precondition(const double* residual, const float* diagonal,
                                            double* preconditioned, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    preconditioned[index] = diagonal[index] > 0.0F ? residual[index] / diagonal[index] : 0.0;
  }
}

__global__ void depth_flow_pcg_direction(const double* preconditioned, double* direction,
                                         const double* scalars, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    direction[index] = preconditioned[index] + scalars[depth_beta] * direction[index];
  }
}

// One thread adds one fixed-width group of block partials, in order.
__global__ void depth_flow_fold(const double* partials, double* folded,
                                std::uint32_t partial_count) {
  const auto group = blockIdx.x * blockDim.x + threadIdx.x;
  const auto first = group * depth_fold_width;
  if (first >= partial_count) return;
  const auto last =
      first + depth_fold_width < partial_count ? first + depth_fold_width : partial_count;
  double sum = 0.0;
  for (auto block = first; block < last; ++block) sum += partials[block];
  folded[group] = sum;
}

// One thread adds the terms of a dot product and keeps the sum among the
// solve's scalars.
__global__ void depth_flow_total(const double* terms, double* scalars, std::uint32_t term_count,
                                 std::uint32_t place) {
  if (blockIdx.x != 0 || threadIdx.x != 0) return;
  double sum = 0.0;
  for (std::uint32_t term = 0; term < term_count; ++term) sum += terms[term];
  scalars[place] = sum;
}

__global__ void depth_flow_step_length(double* scalars, std::uint32_t* counters) {
  if (blockIdx.x != 0 || threadIdx.x != 0) return;
  scalars[depth_alpha] = 0.0;
  if (counters[depth_stopped] != 0) return;
  counters[depth_iterations] += 1;
  const auto curvature = scalars[depth_curvature];
  if (!isfinite(curvature) || !(curvature > 0.0)) {
    counters[depth_failure] = 1;
    counters[depth_stopped] = 1;
    return;
  }
  const auto alpha = scalars[depth_rho] / curvature;
  if (!isfinite(alpha)) {
    counters[depth_failure] = 2;
    counters[depth_stopped] = 1;
    return;
  }
  scalars[depth_alpha] = alpha;
}

__global__ void depth_flow_step_weight(double* scalars, std::uint32_t* counters, double threshold) {
  if (blockIdx.x != 0 || threadIdx.x != 0) return;
  scalars[depth_beta] = 0.0;
  if (counters[depth_stopped] != 0) return;
  const auto residual_squared = scalars[depth_residual_squared];
  if (!isfinite(residual_squared)) {
    counters[depth_failure] = 3;
    counters[depth_stopped] = 1;
    return;
  }
  if (residual_squared <= threshold) {
    counters[depth_converged] = 1;
    counters[depth_stopped] = 1;
    return;
  }
  const auto rho = scalars[depth_rho];
  const auto next_rho = scalars[depth_next_rho];
  if (!isfinite(next_rho) || rho == 0.0) {
    counters[depth_failure] = 4;
    counters[depth_stopped] = 1;
    return;
  }
  const auto beta = next_rho / rho;
  if (!isfinite(beta)) {
    counters[depth_failure] = 5;
    counters[depth_stopped] = 1;
    return;
  }
  scalars[depth_beta] = beta;
  scalars[depth_rho] = next_rho;
}

__global__ void flow_vector_negate(const float* input, float* output, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    output[index] = -input[index];
  }
}

__global__ void flow_vector_zero(float* output, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    output[index] = 0.0F;
  }
}

struct PressureCoordinate {
  std::uint32_t at[3];
};

__device__ inline std::uint32_t pressure_site(const PressureCoordinate& coordinate,
                                              const std::uint32_t* dimensions) {
  return (coordinate.at[0] * dimensions[1] + coordinate.at[1]) * dimensions[2] + coordinate.at[2];
}

__device__ inline PressureCoordinate pressure_coordinate(std::uint32_t site,
                                                         const std::uint32_t* dimensions) {
  return {{site / (dimensions[1] * dimensions[2]), (site / dimensions[2]) % dimensions[1],
           site % dimensions[2]}};
}

// sought - L correction at one site of a level, with L the level's
// seven-point pressure operator.
__device__ inline float pressure_residual(const float* sought, const float* correction,
                                          const float* diagonal, const float* lower,
                                          const float* upper, const PressureCoordinate& at,
                                          std::uint32_t site,
                                          const PressureLevelParameters& level) {
  float value = sought[site] - diagonal[site] * correction[site];
  for (std::uint32_t axis = 0; axis < 3; ++axis) {
    const auto entry = axis * level.site_count + site;
    if (lower[entry] > 0.0F) {
      auto next = at;
      next.at[axis] -= 1;
      value += lower[entry] * correction[pressure_site(next, level.dimensions)];
    }
    if (upper[entry] > 0.0F) {
      auto next = at;
      next.at[axis] += 1;
      value += upper[entry] * correction[pressure_site(next, level.dimensions)];
    }
  }
  return value;
}

__global__ void pressure_dense_solve(const float* sought, const float* inverse, float* correction,
                                     std::uint32_t count) {
  const auto row = blockIdx.x * blockDim.x + threadIdx.x;
  if (row >= count) {
    return;
  }
  float sum = 0.0F;
  for (std::uint32_t column = 0; column < count; ++column) {
    sum += inverse[row * count + column] * sought[column];
  }
  correction[row] = sum;
}

__global__ void pressure_smooth(const float* sought, const float* correction, float* next,
                                const float* diagonal, const float* lower, const float* upper,
                                PressureLevelParameters level) {
  const auto site = blockIdx.x * blockDim.x + threadIdx.x;
  if (site >= level.site_count) {
    return;
  }
  if (!(diagonal[site] > 0.0F)) {
    next[site] = 0.0F;
    return;
  }
  const auto at = pressure_coordinate(site, level.dimensions);
  next[site] = correction[site] +
               level.weight *
                   pressure_residual(sought, correction, diagonal, lower, upper, at, site, level) /
                   diagonal[site];
}

__global__ void pressure_restrict(const float* sought, const float* correction,
                                  const float* diagonal, const float* lower, const float* upper,
                                  float* coarse, PressureLevelParameters level) {
  const auto site = blockIdx.x * blockDim.x + threadIdx.x;
  const auto* dimensions = level.coarse_dimensions;
  if (site >= dimensions[0] * dimensions[1] * dimensions[2]) {
    return;
  }
  const auto at = pressure_coordinate(site, dimensions);
  float sum = 0.0F;
  for (std::uint32_t i = 0; i <= level.halved[0]; ++i) {
    for (std::uint32_t j = 0; j <= level.halved[1]; ++j) {
      for (std::uint32_t k = 0; k <= level.halved[2]; ++k) {
        // A point's block along a halved axis is the two points whose
        // shifted indices halve to it. An index below zero wraps past the
        // lattice and is passed over with those beyond its end.
        const PressureCoordinate child{
            {(at.at[0] << level.halved[0]) - level.halved[0] * level.shift[0] + i,
             (at.at[1] << level.halved[1]) - level.halved[1] * level.shift[1] + j,
             (at.at[2] << level.halved[2]) - level.halved[2] * level.shift[2] + k}};
        if (child.at[0] >= level.dimensions[0] || child.at[1] >= level.dimensions[1] ||
            child.at[2] >= level.dimensions[2]) {
          continue;
        }
        const auto fine = pressure_site(child, level.dimensions);
        if (diagonal[fine] > 0.0F) {
          sum += pressure_residual(sought, correction, diagonal, lower, upper, child, fine, level);
        }
      }
    }
  }
  coarse[site] = sum;
}

__global__ void pressure_prolong(const float* coarse, const float* diagonal, float* correction,
                                 PressureLevelParameters level) {
  const auto site = blockIdx.x * blockDim.x + threadIdx.x;
  if (site >= level.site_count || !(diagonal[site] > 0.0F)) {
    return;
  }
  const auto at = pressure_coordinate(site, level.dimensions);
  const PressureCoordinate parent{
      {(at.at[0] + level.halved[0] * level.shift[0]) >> level.halved[0],
       (at.at[1] + level.halved[1] * level.shift[1]) >> level.halved[1],
       (at.at[2] + level.halved[2] * level.shift[2]) >> level.halved[2]}};
  correction[site] += coarse[pressure_site(parent, level.coarse_dimensions)];
}

__global__ void flow_vector_combine(const float* source, float* target, float alpha, float beta,
                                    std::uint32_t count) {
  const auto i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < count) target[i] = alpha * source[i] + beta * target[i];
}

__global__ void flow_vector_subtract(const float* left, const float* right, float* output,
                                     std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    output[index] = left[index] - right[index];
  }
}

__global__ void flow_dot_partial(const float* left, const float* right, float* partials,
                                 std::uint32_t count) {
  __shared__ float values[flow_reduction_width];
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  values[threadIdx.x] = index < count ? left[index] * right[index] : 0.0F;
  __syncthreads();
  for (std::uint32_t stride = flow_reduction_width / 2; stride > 0; stride >>= 1) {
    if (threadIdx.x < stride) {
      values[threadIdx.x] += values[threadIdx.x + stride];
    }
    __syncthreads();
  }
  if (threadIdx.x == 0) {
    partials[blockIdx.x] = values[0];
  }
}

__global__ void depth_flow_dot_partial(const double* left, const double* right, double* partials,
                                       std::uint32_t count) {
  __shared__ double values[flow_reduction_width];
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  values[threadIdx.x] = index < count ? left[index] * right[index] : 0.0;
  __syncthreads();
  for (std::uint32_t stride = flow_reduction_width / 2; stride > 0; stride >>= 1) {
    if (threadIdx.x < stride) values[threadIdx.x] += values[threadIdx.x + stride];
    __syncthreads();
  }
  if (threadIdx.x == 0) partials[blockIdx.x] = values[0];
}

std::uint32_t block_count(std::uint32_t count, std::uint32_t width = threads_per_block) {
  return ((count - 1) / width) + 1;
}

}  // namespace

void launch_depth_flow_operator_double(const double* input, const std::uint32_t* neighbors,
                                       const float* conductance, const float* boundary_conductance,
                                       double* output, DepthFlowScales scales, std::uint32_t count,
                                       cudaStream_t stream) {
  depth_flow_operator_double<<<block_count(count), threads_per_block, 0, stream>>>(
      input, neighbors, conductance, boundary_conductance, output, scales, count);
}

void launch_depth_flow_scatter(const double* active, const std::uint32_t* sites, double* pressure,
                               std::uint32_t count, cudaStream_t stream) {
  depth_flow_scatter<<<block_count(count), threads_per_block, 0, stream>>>(active, sites, pressure,
                                                                           count);
}

void launch_depth_flow_velocity_double(const double* pressure, const float* mobility,
                                       const float* face_conductance, const float* face_pressure,
                                       float* velocity, const FlowGridParameters& grid,
                                       cudaStream_t stream) {
  depth_flow_velocity_double<<<block_count(grid.total_face_count), threads_per_block, 0, stream>>>(
      pressure, mobility, face_conductance, face_pressure, velocity, grid);
}

void launch_depth_flow_pcg_initialize(const double* right_hand_side, const float* diagonal,
                                      double* solution, double* residual, double* preconditioned,
                                      double* direction, std::uint32_t count, cudaStream_t stream) {
  depth_flow_pcg_initialize<<<block_count(count), threads_per_block, 0, stream>>>(
      right_hand_side, diagonal, solution, residual, preconditioned, direction, count);
}

void launch_depth_flow_pcg_update(double* solution, double* residual, const double* direction,
                                  const double* transformed, const double* scalars,
                                  std::uint32_t count, cudaStream_t stream) {
  depth_flow_pcg_update<<<block_count(count), threads_per_block, 0, stream>>>(
      solution, residual, direction, transformed, scalars, count);
}

void launch_depth_flow_pcg_precondition(const double* residual, const float* diagonal,
                                        double* preconditioned, std::uint32_t count,
                                        cudaStream_t stream) {
  depth_flow_pcg_precondition<<<block_count(count), threads_per_block, 0, stream>>>(
      residual, diagonal, preconditioned, count);
}

void launch_depth_flow_pcg_direction(const double* preconditioned, double* direction,
                                     const double* scalars, std::uint32_t count,
                                     cudaStream_t stream) {
  depth_flow_pcg_direction<<<block_count(count), threads_per_block, 0, stream>>>(
      preconditioned, direction, scalars, count);
}

void launch_depth_flow_sum(const double* partials, double* folded, double* scalars,
                           std::uint32_t partial_count, std::uint32_t place, cudaStream_t stream) {
  // The partials are added in groups, and the groups by one thread, so that
  // no thread adds more than a few hundred values.
  const double* terms = partials;
  auto term_count = partial_count;
  if (partial_count > 2 * depth_fold_width) {
    const auto group_count = ((partial_count - 1) / depth_fold_width) + 1;
    depth_flow_fold<<<block_count(group_count), threads_per_block, 0, stream>>>(partials, folded,
                                                                                partial_count);
    terms = folded;
    term_count = group_count;
  }
  depth_flow_total<<<1, 1, 0, stream>>>(terms, scalars, term_count, place);
}

void launch_depth_flow_step_length(double* scalars, std::uint32_t* counters, cudaStream_t stream) {
  depth_flow_step_length<<<1, 1, 0, stream>>>(scalars, counters);
}

void launch_depth_flow_step_weight(double* scalars, std::uint32_t* counters, double threshold,
                                   cudaStream_t stream) {
  depth_flow_step_weight<<<1, 1, 0, stream>>>(scalars, counters, threshold);
}

void launch_depth_flow_dot_partial(const double* left, const double* right, double* partials,
                                   std::uint32_t count, cudaStream_t stream) {
  depth_flow_dot_partial<<<block_count(count, flow_reduction_width), flow_reduction_width, 0,
                           stream>>>(left, right, partials, count);
}

void launch_resolved_flow_momentum(const float* input, const std::uint8_t* active,
                                   const std::uint8_t* exists, const float* face_drag,
                                   float* output, const FlowGridParameters& grid,
                                   cudaStream_t stream) {
  resolved_flow_momentum<<<block_count(grid.total_face_count), threads_per_block, 0, stream>>>(
      input, active, exists, face_drag, output, grid);
}

void launch_resolved_flow_gradient(const float* pressure, const std::uint8_t* fluid,
                                   const std::uint8_t* active, float* gradient,
                                   const FlowGridParameters& grid, cudaStream_t stream) {
  resolved_flow_gradient<<<block_count(grid.total_face_count), threads_per_block, 0, stream>>>(
      pressure, fluid, active, gradient, grid);
}

void launch_resolved_flow_divergence(const float* velocity, const std::uint8_t* fluid,
                                     float* divergence, const FlowGridParameters& grid,
                                     cudaStream_t stream) {
  resolved_flow_divergence<<<block_count(grid.site_count), threads_per_block, 0, stream>>>(
      velocity, fluid, divergence, grid);
}

void launch_resolved_flow_convection(const float* velocity, const std::uint8_t* active,
                                     const std::uint8_t* exists, float* output,
                                     const FlowGridParameters& grid, cudaStream_t stream) {
  resolved_flow_convection<<<block_count(grid.total_face_count), threads_per_block, 0, stream>>>(
      velocity, active, exists, output, grid);
}

void launch_resolved_flow_wall_shear(const float* velocity, const std::uint8_t* fluid, float* shear,
                                     const FlowGridParameters& grid,
                                     const WallShearParameters& parameters, cudaStream_t stream) {
  resolved_flow_wall_shear<<<block_count(grid.site_count), threads_per_block, 0, stream>>>(
      velocity, fluid, shear, grid, parameters);
}

void launch_flow_pcg_initialize(const float* right_hand_side, const float* diagonal,
                                float* solution, float* residual, float* preconditioned,
                                float* direction, std::uint32_t count, cudaStream_t stream) {
  flow_pcg_initialize<<<block_count(count), threads_per_block, 0, stream>>>(
      right_hand_side, diagonal, solution, residual, preconditioned, direction, count);
}

void launch_flow_pcg_update(float* solution, float* residual, const float* direction,
                            const float* transformed, float alpha, std::uint32_t count,
                            cudaStream_t stream) {
  flow_pcg_update<<<block_count(count), threads_per_block, 0, stream>>>(
      solution, residual, direction, transformed, alpha, count);
}

void launch_flow_pcg_precondition(const float* residual, const float* diagonal,
                                  float* preconditioned, std::uint32_t count, cudaStream_t stream) {
  flow_pcg_precondition<<<block_count(count), threads_per_block, 0, stream>>>(
      residual, diagonal, preconditioned, count);
}

void launch_flow_pcg_direction(const float* preconditioned, float* direction, float beta,
                               std::uint32_t count, cudaStream_t stream) {
  flow_pcg_direction<<<block_count(count), threads_per_block, 0, stream>>>(preconditioned,
                                                                           direction, beta, count);
}

void launch_flow_vector_negate(const float* input, float* output, std::uint32_t count,
                               cudaStream_t stream) {
  flow_vector_negate<<<block_count(count), threads_per_block, 0, stream>>>(input, output, count);
}

void launch_flow_vector_zero(float* output, std::uint32_t count, cudaStream_t stream) {
  flow_vector_zero<<<block_count(count), threads_per_block, 0, stream>>>(output, count);
}

void launch_pressure_dense_solve(const float* sought, const float* inverse, float* correction,
                                 std::uint32_t count, cudaStream_t stream) {
  pressure_dense_solve<<<block_count(count), threads_per_block, 0, stream>>>(sought, inverse,
                                                                             correction, count);
}

void launch_pressure_smooth(const float* sought, const float* correction, float* next,
                            const float* diagonal, const float* lower, const float* upper,
                            const PressureLevelParameters& level, cudaStream_t stream) {
  pressure_smooth<<<block_count(level.site_count), threads_per_block, 0, stream>>>(
      sought, correction, next, diagonal, lower, upper, level);
}

void launch_pressure_restrict(const float* sought, const float* correction, const float* diagonal,
                              const float* lower, const float* upper, float* coarse,
                              const PressureLevelParameters& level, cudaStream_t stream) {
  const auto count =
      level.coarse_dimensions[0] * level.coarse_dimensions[1] * level.coarse_dimensions[2];
  pressure_restrict<<<block_count(count), threads_per_block, 0, stream>>>(
      sought, correction, diagonal, lower, upper, coarse, level);
}

void launch_pressure_prolong(const float* coarse, const float* diagonal, float* correction,
                             const PressureLevelParameters& level, cudaStream_t stream) {
  pressure_prolong<<<block_count(level.site_count), threads_per_block, 0, stream>>>(
      coarse, diagonal, correction, level);
}

void launch_flow_vector_combine(const float* source, float* target, float alpha, float beta,
                                std::uint32_t count, cudaStream_t stream) {
  flow_vector_combine<<<block_count(count), threads_per_block, 0, stream>>>(source, target, alpha,
                                                                            beta, count);
}

void launch_flow_vector_subtract(const float* left, const float* right, float* output,
                                 std::uint32_t count, cudaStream_t stream) {
  flow_vector_subtract<<<block_count(count), threads_per_block, 0, stream>>>(left, right, output,
                                                                             count);
}

void launch_flow_dot_partial(const float* left, const float* right, float* partials,
                             std::uint32_t count, cudaStream_t stream) {
  flow_dot_partial<<<block_count(count, flow_reduction_width), flow_reduction_width, 0, stream>>>(
      left, right, partials, count);
}

}  // namespace microsimulator::cuda

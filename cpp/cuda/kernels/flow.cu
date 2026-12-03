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

// The sum of a block's values, left at its first: one value a thread, added
// in a fixed tree.
__device__ inline void reduce_block(float* values) {
  __syncthreads();
  for (std::uint32_t stride = flow_reduction_width / 2; stride > 0; stride >>= 1) {
    if (threadIdx.x < stride) {
      values[threadIdx.x] += values[threadIdx.x + stride];
    }
    __syncthreads();
  }
}

// What the momentum operator makes of `input` at one face.
__device__ inline float momentum_value(const float* input, const std::uint8_t* active,
                                       const std::uint8_t* exists, const float* face_drag,
                                       std::uint32_t index, const FlowGridParameters& grid) {
  if (active[index] == 0) {
    return 0.0F;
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
  return result;
}

// The gradient of `pressure` at one face.
__device__ inline float gradient_value(const float* pressure, const std::uint8_t* fluid,
                                       const std::uint8_t* active, std::uint32_t index,
                                       const FlowGridParameters& grid) {
  if (active[index] == 0) {
    return 0.0F;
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
  return (upper_value - lower_value) / grid.spacing[component];
}

// The divergence at one site of what the faces carry: each face's velocity
// times its weight.
__device__ inline float divergence_value(const float* velocity, const float* weight,
                                         const std::uint8_t* fluid, std::uint32_t index,
                                         const FlowGridParameters& grid) {
  if (fluid[index] == 0) {
    return 0.0F;
  }
  const auto coordinate = site_coordinate(index, grid);
  auto result = 0.0F;
  for (std::uint32_t component = 0; component < 3; ++component) {
    auto upper = coordinate;
    ++upper.values[component];
    const auto above = face_index(component, upper, grid);
    const auto below = face_index(component, coordinate, grid);
    result += (weight[above] * velocity[above] - weight[below] * velocity[below]) /
              grid.spacing[component];
  }
  return result;
}

__global__ void resolved_flow_momentum(const float* input, const std::uint8_t* active,
                                       const std::uint8_t* exists, const float* face_drag,
                                       float* output, FlowGridParameters grid) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < grid.total_face_count) {
    output[index] = momentum_value(input, active, exists, face_drag, index, grid);
  }
}

// The momentum operator, and with it the block partials of the dot of what
// it is given with what it makes.
__global__ void resolved_flow_momentum_dot(const float* input, const std::uint8_t* active,
                                           const std::uint8_t* exists, const float* face_drag,
                                           float* output, float* partials,
                                           FlowGridParameters grid) {
  __shared__ float values[flow_reduction_width];
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  auto product = 0.0F;
  if (index < grid.total_face_count) {
    const auto value = momentum_value(input, active, exists, face_drag, index, grid);
    output[index] = value;
    product = value * input[index];
  }
  values[threadIdx.x] = product;
  reduce_block(values);
  if (threadIdx.x == 0) {
    partials[blockIdx.x] = values[0];
  }
}

__global__ void resolved_flow_gradient(const float* pressure, const std::uint8_t* fluid,
                                       const std::uint8_t* active, float* gradient,
                                       FlowGridParameters grid) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < grid.total_face_count) {
    gradient[index] = gradient_value(pressure, fluid, active, index, grid);
  }
}

__global__ void resolved_flow_divergence(const float* velocity, const float* weight,
                                         const std::uint8_t* fluid, float* divergence,
                                         FlowGridParameters grid) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < grid.site_count) {
    divergence[index] = divergence_value(velocity, weight, fluid, index, grid);
  }
}

// The block operator on a vector that holds the faces and then the sites:
// the momentum operator and the pressure gradient at a face, and the scaled
// divergence at a site.
__global__ void resolved_flow_block_operator(const float* input, const std::uint8_t* active,
                                             const std::uint8_t* exists, const float* face_drag,
                                             const float* weight, const std::uint8_t* fluid,
                                             float* output, float continuity_scale,
                                             FlowGridParameters grid) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  const auto faces = grid.total_face_count;
  if (index < faces) {
    output[index] = momentum_value(input, active, exists, face_drag, index, grid) +
                    gradient_value(input + faces, fluid, active, index, grid);
  } else if (index < faces + grid.site_count) {
    output[index] = continuity_scale * divergence_value(input, weight, fluid, index - faces, grid);
  }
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
                                         const float* reach, float* shear, FlowGridParameters grid,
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
      if (inside && reach[index] > 0.0F) {
        const auto whole = (here[0] * here[0]) + (here[1] * here[1]) + (here[2] * here[2]);
        largest = fmaxf(largest, parameters.viscosity * sqrtf(whole) / reach[index]);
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

// Starts a solve from a solution of zero, where the residual is the
// right-hand side, and leaves the block partials of that residual's dot with
// itself.
__global__ void flow_pcg_initialize(const float* right_hand_side, float* solution, float* residual,
                                    float* partials, std::uint32_t count) {
  __shared__ float values[flow_reduction_width];
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  auto product = 0.0F;
  if (index < count) {
    const auto value = right_hand_side[index];
    solution[index] = 0.0F;
    residual[index] = value;
    product = value * value;
  }
  values[threadIdx.x] = product;
  reduce_block(values);
  if (threadIdx.x == 0) {
    partials[blockIdx.x] = values[0];
  }
}

__global__ void flow_pcg_precondition(const float* residual, const float* diagonal,
                                      float* preconditioned, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    preconditioned[index] = diagonal[index] > 0.0F ? residual[index] / diagonal[index] : 0.0F;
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

// What a level's seven-point operator L makes of `input` at one site.
__device__ inline float pressure_apply_value(const float* input, const float* diagonal,
                                             const float* lower, const float* upper,
                                             std::uint32_t site,
                                             const PressureLevelParameters& level) {
  if (!(diagonal[site] > 0.0F)) {
    return 0.0F;
  }
  const auto at = pressure_coordinate(site, level.dimensions);
  float value = diagonal[site] * input[site];
  for (std::uint32_t axis = 0; axis < 3; ++axis) {
    const auto entry = axis * level.site_count + site;
    if (lower[entry] > 0.0F) {
      auto next = at;
      next.at[axis] -= 1;
      value -= lower[entry] * input[pressure_site(next, level.dimensions)];
    }
    if (upper[entry] > 0.0F) {
      auto next = at;
      next.at[axis] += 1;
      value -= upper[entry] * input[pressure_site(next, level.dimensions)];
    }
  }
  return value;
}

// output = L input over a level, and with it the block partials of the dot
// of the two.
__global__ void pressure_operator_dot(const float* input, float* output, const float* diagonal,
                                      const float* lower, const float* upper, float* partials,
                                      PressureLevelParameters level) {
  __shared__ float values[flow_reduction_width];
  const auto site = blockIdx.x * blockDim.x + threadIdx.x;
  auto product = 0.0F;
  if (site < level.site_count) {
    const auto value = pressure_apply_value(input, diagonal, lower, upper, site, level);
    output[site] = value;
    product = value * input[site];
  }
  values[threadIdx.x] = product;
  reduce_block(values);
  if (threadIdx.x == 0) {
    partials[blockIdx.x] = values[0];
  }
}

// One sweep of damped Jacobi at a site from a correction of zero.
__device__ inline float pressure_first_sweep(const float* sought, const float* diagonal,
                                             std::uint32_t site, float weight) {
  return diagonal[site] > 0.0F ? weight * sought[site] / diagonal[site] : 0.0F;
}

// Two sweeps of damped Jacobi on a level from a correction of zero, into
// `next`. The first sweep's value at a site is its right-hand side over its
// diagonal, so the second reads it from those two where it needs it.
__global__ void pressure_smooth_pair(const float* sought, float* next, const float* diagonal,
                                     const float* lower, const float* upper,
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
  const auto first = pressure_first_sweep(sought, diagonal, site, level.weight);
  float value = sought[site] - diagonal[site] * first;
  for (std::uint32_t axis = 0; axis < 3; ++axis) {
    const auto entry = axis * level.site_count + site;
    if (lower[entry] > 0.0F) {
      auto beside = at;
      beside.at[axis] -= 1;
      value += lower[entry] * pressure_first_sweep(sought, diagonal,
                                                   pressure_site(beside, level.dimensions),
                                                   level.weight);
    }
    if (upper[entry] > 0.0F) {
      auto beside = at;
      beside.at[axis] += 1;
      value += upper[entry] * pressure_first_sweep(sought, diagonal,
                                                   pressure_site(beside, level.dimensions),
                                                   level.weight);
    }
  }
  next[site] = first + level.weight * value / diagonal[site];
}

// One sweep of damped Jacobi at a site of a level, from `correction`.
__device__ inline float pressure_sweep(const float* sought, const float* correction,
                                       const float* diagonal, const float* lower,
                                       const float* upper, std::uint32_t site,
                                       const PressureLevelParameters& level) {
  if (!(diagonal[site] > 0.0F)) {
    return 0.0F;
  }
  const auto at = pressure_coordinate(site, level.dimensions);
  return correction[site] +
         level.weight *
             pressure_residual(sought, correction, diagonal, lower, upper, at, site, level) /
             diagonal[site];
}

__global__ void pressure_smooth(const float* sought, const float* correction, float* next,
                                const float* diagonal, const float* lower, const float* upper,
                                PressureLevelParameters level) {
  const auto site = blockIdx.x * blockDim.x + threadIdx.x;
  if (site < level.site_count) {
    next[site] = pressure_sweep(sought, correction, diagonal, lower, upper, site, level);
  }
}

// One sweep of damped Jacobi on a level, and with it the block partials of
// the dot of the right-hand side with what the sweep leaves.
__global__ void pressure_smooth_dot(const float* sought, const float* correction, float* next,
                                    const float* diagonal, const float* lower, const float* upper,
                                    float* partials, PressureLevelParameters level) {
  __shared__ float values[flow_reduction_width];
  const auto site = blockIdx.x * blockDim.x + threadIdx.x;
  auto product = 0.0F;
  if (site < level.site_count) {
    const auto value = pressure_sweep(sought, correction, diagonal, lower, upper, site, level);
    next[site] = value;
    product = value * sought[site];
  }
  values[threadIdx.x] = product;
  reduce_block(values);
  if (threadIdx.x == 0) {
    partials[blockIdx.x] = values[0];
  }
}

// A site's correction with that of the coarse site that joins it added.
__device__ inline float pressure_prolonged(const float* correction, const float* coarse,
                                           const PressureCoordinate& at,
                                           const PressureLevelParameters& level) {
  const PressureCoordinate parent{
      {(at.at[0] + level.halved[0] * level.shift[0]) >> level.halved[0],
       (at.at[1] + level.halved[1] * level.shift[1]) >> level.halved[1],
       (at.at[2] + level.halved[2] * level.shift[2]) >> level.halved[2]}};
  return correction[pressure_site(at, level.dimensions)] +
         coarse[pressure_site(parent, level.coarse_dimensions)];
}

// Adds to a level's correction that of the next level, and takes one sweep
// of damped Jacobi from the sum into `next`. A weight joins only sites of
// the operator, so the sum is read wherever a weight leads.
__global__ void pressure_prolong_smooth(const float* sought, const float* correction,
                                        const float* coarse, float* next, const float* diagonal,
                                        const float* lower, const float* upper,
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
  const auto own = pressure_prolonged(correction, coarse, at, level);
  float value = sought[site] - diagonal[site] * own;
  for (std::uint32_t axis = 0; axis < 3; ++axis) {
    const auto entry = axis * level.site_count + site;
    if (lower[entry] > 0.0F) {
      auto beside = at;
      beside.at[axis] -= 1;
      value += lower[entry] * pressure_prolonged(correction, coarse, beside, level);
    }
    if (upper[entry] > 0.0F) {
      auto beside = at;
      beside.at[axis] += 1;
      value += upper[entry] * pressure_prolonged(correction, coarse, beside, level);
    }
  }
  next[site] = own + level.weight * value / diagonal[site];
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
  reduce_block(values);
  if (threadIdx.x == 0) {
    partials[blockIdx.x] = values[0];
  }
}

// One thread's share of the block partials of a dot product: a run of them
// added in order, with a running compensation for what each addition rounds
// off.
__device__ inline float partial_share(const float* partials, std::uint32_t block_count) {
  const auto width = (block_count + flow_reduction_width - 1) / flow_reduction_width;
  const auto first = min(block_count, threadIdx.x * width);
  const auto last = min(block_count, first + width);
  float sum = 0.0F;
  float lost = 0.0F;
  for (auto block = first; block < last; ++block) {
    const float term = partials[block] - lost;
    const float next = sum + term;
    lost = (next - sum) - term;
    sum = next;
  }
  return sum;
}

// Adds the block partials of a dot product, one block of threads for them
// all, and keeps the sum among a solve's scalars.
__global__ void flow_partial_reduce(const float* partials, float* scalars,
                                    std::uint32_t block_count, std::uint32_t place) {
  __shared__ float values[flow_reduction_width];
  values[threadIdx.x] = partial_share(partials, block_count);
  reduce_block(values);
  if (threadIdx.x == 0) {
    scalars[place] = values[0];
  }
}

// Begins a solve from the block partials of r . r and of r . z: the residual
// it is to reach, a first direction of z, and a solve of a zero right-hand
// side stopped before it starts. One block of threads.
__global__ void flow_pcg_begin(float* scalars, std::uint32_t* counters, float tolerance_squared,
                               const float* residual_partials, const float* weighed_partials,
                               std::uint32_t residual_blocks, std::uint32_t weighed_blocks) {
  __shared__ float values[flow_reduction_width];
  values[threadIdx.x] = partial_share(residual_partials, residual_blocks);
  reduce_block(values);
  const float start = threadIdx.x == 0 ? values[0] : 0.0F;
  __syncthreads();
  values[threadIdx.x] = partial_share(weighed_partials, weighed_blocks);
  reduce_block(values);
  if (threadIdx.x != 0) {
    return;
  }
  scalars[flow_residual_squared] = start;
  scalars[flow_rho] = values[0];
  scalars[flow_threshold] = tolerance_squared * start;
  scalars[flow_alpha] = 0.0F;
  scalars[flow_beta] = 0.0F;
  counters[flow_iterations] = 0;
  counters[flow_failure] = 0;
  counters[flow_converged] = start == 0.0F ? 1 : 0;
  counters[flow_stopped] = (start == 0.0F || !isfinite(start)) ? 1 : 0;
  if (!isfinite(start)) {
    counters[flow_failure] = 3;
  }
}

// Begins an iteration: the curvature from the block partials the operator
// left, and the step length from it. A solve that has stopped takes a step
// of no length, which changes nothing. One block of threads.
__global__ void flow_pcg_step_length(float* scalars, std::uint32_t* counters, const float* partials,
                                     std::uint32_t block_count) {
  __shared__ float values[flow_reduction_width];
  values[threadIdx.x] = partial_share(partials, block_count);
  reduce_block(values);
  if (threadIdx.x != 0) {
    return;
  }
  scalars[flow_alpha] = 0.0F;
  if (counters[flow_stopped] != 0) {
    return;
  }
  counters[flow_iterations] += 1;
  const float curvature = values[0];
  scalars[flow_curvature] = curvature;
  if (!isfinite(curvature) || !(curvature > 0.0F)) {
    counters[flow_failure] = 1;
    counters[flow_stopped] = 1;
    return;
  }
  const float alpha = scalars[flow_rho] / curvature;
  if (!isfinite(alpha)) {
    counters[flow_failure] = 2;
    counters[flow_stopped] = 1;
    return;
  }
  scalars[flow_alpha] = alpha;
}

// x += alpha p and r -= alpha A p, with the step length the solve holds, and
// with them the block partials of the residual's dot with itself.
__global__ void flow_pcg_step(float* solution, float* residual, const float* direction,
                              const float* transformed, const float* scalars, float* partials,
                              std::uint32_t count) {
  __shared__ float values[flow_reduction_width];
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  const float alpha = scalars[flow_alpha];
  auto product = 0.0F;
  if (index < count) {
    float value = residual[index];
    if (alpha != 0.0F) {
      solution[index] += alpha * direction[index];
      value -= alpha * transformed[index];
      residual[index] = value;
    }
    product = value * value;
  }
  values[threadIdx.x] = product;
  reduce_block(values);
  if (threadIdx.x == 0) {
    partials[blockIdx.x] = values[0];
  }
}

// Ends an iteration from the block partials of r . r and of r . z: the solve
// stops if its residual has reached what it was to reach, and otherwise
// takes the weight of its next direction. One block of threads.
__global__ void flow_pcg_step_weight(float* scalars, std::uint32_t* counters,
                                     const float* residual_partials, const float* weighed_partials,
                                     std::uint32_t residual_blocks, std::uint32_t weighed_blocks) {
  __shared__ float values[flow_reduction_width];
  values[threadIdx.x] = partial_share(residual_partials, residual_blocks);
  reduce_block(values);
  const float residual = threadIdx.x == 0 ? values[0] : 0.0F;
  __syncthreads();
  values[threadIdx.x] = partial_share(weighed_partials, weighed_blocks);
  reduce_block(values);
  if (threadIdx.x != 0 || counters[flow_stopped] != 0) {
    return;
  }
  const float next = values[0];
  scalars[flow_residual_squared] = residual;
  if (!isfinite(residual)) {
    counters[flow_failure] = 3;
    counters[flow_stopped] = 1;
    return;
  }
  if (residual <= scalars[flow_threshold]) {
    counters[flow_converged] = 1;
    counters[flow_stopped] = 1;
    return;
  }
  const float rho = scalars[flow_rho];
  if (!isfinite(next) || rho == 0.0F) {
    counters[flow_failure] = 4;
    counters[flow_stopped] = 1;
    return;
  }
  const float beta = next / rho;
  if (!isfinite(beta)) {
    counters[flow_failure] = 5;
    counters[flow_stopped] = 1;
    return;
  }
  scalars[flow_beta] = beta;
  scalars[flow_rho] = next;
}

// p = z + beta p with the weight the solve holds, unless it has stopped. A
// weight of zero, as a solve begins with, takes z alone.
__global__ void flow_pcg_turn(const float* preconditioned, float* direction, const float* scalars,
                              const std::uint32_t* counters, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= count || counters[flow_stopped] != 0) {
    return;
  }
  const float beta = scalars[flow_beta];
  direction[index] =
      beta == 0.0F ? preconditioned[index] : preconditioned[index] + beta * direction[index];
}

// target -= scalars[place] * source, and with it the block partials of the
// dot of what that leaves with `next`, or with itself where `next` is null.
__global__ void flow_vector_project_dot(const float* source, float* target, const float* next,
                                        const float* scalars, float* partials, std::uint32_t place,
                                        std::uint32_t count) {
  __shared__ float values[flow_reduction_width];
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  auto product = 0.0F;
  if (index < count) {
    const float value = target[index] - scalars[place] * source[index];
    target[index] = value;
    product = value * (next == nullptr ? value : next[index]);
  }
  values[threadIdx.x] = product;
  reduce_block(values);
  if (threadIdx.x == 0) {
    partials[blockIdx.x] = values[0];
  }
}

// scalars[to] = 1 / sqrt(scalars[from]), or zero where that square is too
// small to divide by.
__global__ void flow_scalar_inverse_root(float* scalars, std::uint32_t from, std::uint32_t to) {
  if (blockIdx.x == 0 && threadIdx.x == 0) {
    const float square = scalars[from];
    scalars[to] = square > 1.0e-28F ? 1.0F / sqrtf(square) : 0.0F;
  }
}

// target = scalars[place] * source.
__global__ void flow_vector_scale(const float* source, float* target, const float* scalars,
                                  std::uint32_t place, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    target[index] = scalars[place] * source[index];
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

void launch_resolved_flow_divergence(const float* velocity, const float* weight,
                                     const std::uint8_t* fluid, float* divergence,
                                     const FlowGridParameters& grid, cudaStream_t stream) {
  resolved_flow_divergence<<<block_count(grid.site_count), threads_per_block, 0, stream>>>(
      velocity, weight, fluid, divergence, grid);
}

void launch_resolved_flow_convection(const float* velocity, const std::uint8_t* active,
                                     const std::uint8_t* exists, float* output,
                                     const FlowGridParameters& grid, cudaStream_t stream) {
  resolved_flow_convection<<<block_count(grid.total_face_count), threads_per_block, 0, stream>>>(
      velocity, active, exists, output, grid);
}

void launch_resolved_flow_wall_shear(const float* velocity, const std::uint8_t* fluid,
                                     const float* reach, float* shear,
                                     const FlowGridParameters& grid,
                                     const WallShearParameters& parameters, cudaStream_t stream) {
  resolved_flow_wall_shear<<<block_count(grid.site_count), threads_per_block, 0, stream>>>(
      velocity, fluid, reach, shear, grid, parameters);
}

void launch_resolved_flow_momentum_dot(const float* input, const std::uint8_t* active,
                                       const std::uint8_t* exists, const float* face_drag,
                                       float* output, float* partials,
                                       const FlowGridParameters& grid, cudaStream_t stream) {
  resolved_flow_momentum_dot<<<block_count(grid.total_face_count, flow_reduction_width),
                               flow_reduction_width, 0, stream>>>(input, active, exists, face_drag,
                                                                  output, partials, grid);
}

void launch_resolved_flow_block_operator(const float* input, const std::uint8_t* active,
                                         const std::uint8_t* exists, const float* face_drag,
                                         const float* weight, const std::uint8_t* fluid,
                                         float* output, float continuity_scale,
                                         const FlowGridParameters& grid, cudaStream_t stream) {
  resolved_flow_block_operator<<<block_count(grid.total_face_count + grid.site_count),
                                 threads_per_block, 0, stream>>>(
      input, active, exists, face_drag, weight, fluid, output, continuity_scale, grid);
}

void launch_flow_pcg_initialize(const float* right_hand_side, float* solution, float* residual,
                                float* partials, std::uint32_t count, cudaStream_t stream) {
  flow_pcg_initialize<<<block_count(count, flow_reduction_width), flow_reduction_width, 0,
                        stream>>>(right_hand_side, solution, residual, partials, count);
}

void launch_flow_pcg_begin(float* scalars, std::uint32_t* counters, float tolerance_squared,
                           const float* residual_partials, const float* weighed_partials,
                           std::uint32_t residual_blocks, std::uint32_t weighed_blocks,
                           cudaStream_t stream) {
  flow_pcg_begin<<<1, flow_reduction_width, 0, stream>>>(scalars, counters, tolerance_squared,
                                                         residual_partials, weighed_partials,
                                                         residual_blocks, weighed_blocks);
}

void launch_flow_pcg_step_length(float* scalars, std::uint32_t* counters, const float* partials,
                                 std::uint32_t partial_count, cudaStream_t stream) {
  flow_pcg_step_length<<<1, flow_reduction_width, 0, stream>>>(scalars, counters, partials,
                                                               partial_count);
}

void launch_flow_pcg_step(float* solution, float* residual, const float* direction,
                          const float* transformed, const float* scalars, float* partials,
                          std::uint32_t count, cudaStream_t stream) {
  flow_pcg_step<<<block_count(count, flow_reduction_width), flow_reduction_width, 0, stream>>>(
      solution, residual, direction, transformed, scalars, partials, count);
}

void launch_flow_pcg_step_weight(float* scalars, std::uint32_t* counters,
                                 const float* residual_partials, const float* weighed_partials,
                                 std::uint32_t residual_blocks, std::uint32_t weighed_blocks,
                                 cudaStream_t stream) {
  flow_pcg_step_weight<<<1, flow_reduction_width, 0, stream>>>(
      scalars, counters, residual_partials, weighed_partials, residual_blocks, weighed_blocks);
}

void launch_flow_pcg_turn(const float* preconditioned, float* direction, const float* scalars,
                          const std::uint32_t* counters, std::uint32_t count, cudaStream_t stream) {
  flow_pcg_turn<<<block_count(count), threads_per_block, 0, stream>>>(preconditioned, direction,
                                                                      scalars, counters, count);
}

void launch_flow_partial_reduce(const float* partials, float* scalars, std::uint32_t partial_count,
                                std::uint32_t place, cudaStream_t stream) {
  flow_partial_reduce<<<1, flow_reduction_width, 0, stream>>>(partials, scalars, partial_count,
                                                              place);
}

void launch_flow_vector_project_dot(const float* source, float* target, const float* next,
                                    const float* scalars, float* partials, std::uint32_t place,
                                    std::uint32_t count, cudaStream_t stream) {
  flow_vector_project_dot<<<block_count(count, flow_reduction_width), flow_reduction_width, 0,
                            stream>>>(source, target, next, scalars, partials, place, count);
}

void launch_flow_scalar_inverse_root(float* scalars, std::uint32_t from, std::uint32_t to,
                                     cudaStream_t stream) {
  flow_scalar_inverse_root<<<1, 1, 0, stream>>>(scalars, from, to);
}

void launch_flow_vector_scale(const float* source, float* target, const float* scalars,
                              std::uint32_t place, std::uint32_t count, cudaStream_t stream) {
  flow_vector_scale<<<block_count(count), threads_per_block, 0, stream>>>(source, target, scalars,
                                                                          place, count);
}

void launch_flow_pcg_precondition(const float* residual, const float* diagonal,
                                  float* preconditioned, std::uint32_t count, cudaStream_t stream) {
  flow_pcg_precondition<<<block_count(count), threads_per_block, 0, stream>>>(
      residual, diagonal, preconditioned, count);
}

void launch_pressure_dense_solve(const float* sought, const float* inverse, float* correction,
                                 std::uint32_t count, cudaStream_t stream) {
  pressure_dense_solve<<<block_count(count), threads_per_block, 0, stream>>>(sought, inverse,
                                                                             correction, count);
}

void launch_pressure_operator_dot(const float* input, float* output, const float* diagonal,
                                  const float* lower, const float* upper, float* partials,
                                  const PressureLevelParameters& level, cudaStream_t stream) {
  pressure_operator_dot<<<block_count(level.site_count, flow_reduction_width), flow_reduction_width,
                          0, stream>>>(input, output, diagonal, lower, upper, partials, level);
}

void launch_pressure_smooth_pair(const float* sought, float* next, const float* diagonal,
                                 const float* lower, const float* upper,
                                 const PressureLevelParameters& level, cudaStream_t stream) {
  pressure_smooth_pair<<<block_count(level.site_count), threads_per_block, 0, stream>>>(
      sought, next, diagonal, lower, upper, level);
}

void launch_pressure_smooth(const float* sought, const float* correction, float* next,
                            const float* diagonal, const float* lower, const float* upper,
                            const PressureLevelParameters& level, cudaStream_t stream) {
  pressure_smooth<<<block_count(level.site_count), threads_per_block, 0, stream>>>(
      sought, correction, next, diagonal, lower, upper, level);
}

void launch_pressure_smooth_dot(const float* sought, const float* correction, float* next,
                                const float* diagonal, const float* lower, const float* upper,
                                float* partials, const PressureLevelParameters& level,
                                cudaStream_t stream) {
  pressure_smooth_dot<<<block_count(level.site_count, flow_reduction_width), flow_reduction_width,
                        0, stream>>>(sought, correction, next, diagonal, lower, upper, partials,
                                     level);
}

void launch_pressure_prolong_smooth(const float* sought, const float* correction,
                                    const float* coarse, float* next, const float* diagonal,
                                    const float* lower, const float* upper,
                                    const PressureLevelParameters& level, cudaStream_t stream) {
  pressure_prolong_smooth<<<block_count(level.site_count), threads_per_block, 0, stream>>>(
      sought, correction, coarse, next, diagonal, lower, upper, level);
}

void launch_pressure_restrict(const float* sought, const float* correction, const float* diagonal,
                              const float* lower, const float* upper, float* coarse,
                              const PressureLevelParameters& level, cudaStream_t stream) {
  const auto count =
      level.coarse_dimensions[0] * level.coarse_dimensions[1] * level.coarse_dimensions[2];
  pressure_restrict<<<block_count(count), threads_per_block, 0, stream>>>(
      sought, correction, diagonal, lower, upper, coarse, level);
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

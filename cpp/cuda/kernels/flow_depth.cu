#include <cooperative_groups.h>
#include <math_constants.h>

#include <algorithm>

#include "flow_depth.cuh"
#include "flow_grid.cuh"

namespace microsimulator::cuda {
namespace {

using namespace device;

__device__ double depth_operator_site(const double* input, const std::uint32_t* neighbors,
                                      const float* conductance, const float* boundary_conductance,
                                      DepthFlowScales scales, std::uint32_t index) {
  // The site's coupling to the pressures held beyond its open exterior faces.
  double result = static_cast<double>(boundary_conductance[index]) * input[index];
  for (std::uint32_t slot = 0; slot < 6; ++slot) {
    const auto neighbor = neighbors[6 * index + slot];
    if (neighbor == 0xffffffffU) continue;
    const auto scaled =
        static_cast<double>(conductance[6 * index + slot]) * scales.inverse_square[slot / 2];
    result += scaled * (input[index] - input[neighbor]);
  }
  return result;
}

__global__ void depth_flow_operator_double(const double* input, const std::uint32_t* neighbors,
                                           const float* conductance,
                                           const float* boundary_conductance, double* output,
                                           DepthFlowScales scales, std::uint32_t count) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index < count) {
    output[index] =
        depth_operator_site(input, neighbors, conductance, boundary_conductance, scales, index);
  }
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

__global__ void depth_flow_pcg_initialize(const double* right_hand_side, const float* diagonal,
                                          double* solution, double* residual,
                                          double* preconditioned, double* direction,
                                          std::uint32_t count, const unsigned* validation,
                                          unsigned* counters) {
  const auto index = blockIdx.x * blockDim.x + threadIdx.x;
  if (index >= count) return;
  // A rejected deposit takes the existing zero-RHS exit. Its status travels
  // with the first progress read, before any pressure is published.
  const auto invalid = validation ? *validation : 0u;
  if (!index) counters[depth_validation] = invalid;
  const auto value = invalid ? 0.0 : right_hand_side[index];
  const auto scaled = diagonal[index] > 0.0F ? value / diagonal[index] : 0.0;
  solution[index] = 0.0;
  residual[index] = value;
  preconditioned[index] = scaled;
  direction[index] = scaled;
}

__global__ void depth_flow_pcg_direction(const double* preconditioned, double* direction,
                                         const double* scalars, const std::uint32_t* counters,
                                         std::uint32_t count) {
  if (counters[depth_stopped]) return;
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

__device__ void depth_step_length(double* scalars, std::uint32_t* counters) {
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

__device__ void depth_step_weight(double* scalars, std::uint32_t* counters, double threshold) {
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

// The two halves of each 64-site tile meet before the warp reduction.
// Both dot products follow exactly the same independent binary64 trees.
template <bool paired>
__device__ double2 reduce_depth_pair(double2 a, double2 b) {
  a.x = __dadd_rn(a.x, b.x);
  if constexpr (paired) a.y = __dadd_rn(a.y, b.y);
  for (unsigned stride = 16; stride; stride >>= 1) {
    a.x += __shfl_down_sync(0xffffffffU, a.x, stride);
    if constexpr (paired) a.y += __shfl_down_sync(0xffffffffU, a.y, stride);
  }
  return a;
}

template <bool paired, typename Product>
__device__ void depth_tiles(Product product, double2* partials, unsigned count) {
  static_assert(flow_reduction_width == 64);
  const auto lane = threadIdx.x % 32;
  const auto tiles = (count - 1) / 64 + 1;
  for (auto tile = (blockIdx.x * blockDim.x + threadIdx.x) / 32; tile < tiles;
       tile += gridDim.x * blockDim.x / 32) {
    auto first = tile * 64 + lane;
    auto a = first < count ? product(first) : make_double2(0, 0);
    auto b = first + 32 < count ? product(first + 32) : make_double2(0, 0);
    a = reduce_depth_pair<paired>(a, b);
    if (!lane) partials[tile] = a;
  }
}

__device__ double2 depth_sum(const double2* values, unsigned n) {
  double2 total{};
  for (unsigned i = 0; i < n; ++i) {
    total.x += values[i].x;
    total.y += values[i].y;
  }
  return total;
}

__global__ void depth_curvature_tiles(const double* direction, const unsigned* neighbors,
                                      const float* conductance, const float* boundary,
                                      double* transformed, DepthFlowScales scales, unsigned count,
                                      const unsigned* counters, double2* partials) {
  if (counters[depth_stopped]) return;
  depth_tiles<false>(
      [&](unsigned i) {
        const auto v = depth_operator_site(direction, neighbors, conductance, boundary, scales, i);
        transformed[i] = v;
        return make_double2(direction[i] * v, 0);
      },
      partials, count);
}

__device__ double2 depth_update_site(unsigned i, double* solution, double* residual,
                                     double* preconditioned, const double* direction,
                                     const double* transformed, const float* diagonal,
                                     double alpha) {
  solution[i] += alpha * direction[i];
  const double value = residual[i] - alpha * transformed[i];
  const double scaled = diagonal[i] > 0.0F ? value / diagonal[i] : 0.0;
  residual[i] = value;
  preconditioned[i] = scaled;
  return make_double2(value * value, value * scaled);
}

__global__ void depth_update_tiles(double* solution, double* residual, double* preconditioned,
                                   const double* direction, const double* transformed,
                                   const float* diagonal, const double* scalars,
                                   const unsigned* counters, unsigned count, double2* partials) {
  if (counters[depth_stopped]) return;
  depth_tiles<true>(
      [&](unsigned i) {
        return depth_update_site(i, solution, residual, preconditioned, direction, transformed,
                                 diagonal, scalars[depth_alpha]);
      },
      partials, count);
}

// Above 128 tiles, fold consecutive groups of 64 before the final ordered sum.
template <bool paired>
__global__ void depth_finish(const double2* partials, unsigned tiles, double* scalars,
                             unsigned* counters) {
  if (counters[depth_stopped]) return;
  __shared__ double2 folded[128];
  double2 total{};
  if (tiles > 2 * depth_fold_width) {
    const auto groups = (tiles - 1) / depth_fold_width + 1;
    for (unsigned base = 0; base < groups; base += blockDim.x) {
      const auto first = (base + threadIdx.x) * depth_fold_width;
      if (first < tiles)
        folded[threadIdx.x] = depth_sum(partials + first, min(tiles - first, depth_fold_width));
      __syncthreads();
      if (!threadIdx.x) {
        for (unsigned i = 0; i < min(groups - base, blockDim.x); ++i) {
          total.x += folded[i].x;
          total.y += folded[i].y;
        }
      }
      __syncthreads();
    }
  } else if (!threadIdx.x)
    total = depth_sum(partials, tiles);
  if (threadIdx.x) return;
  if constexpr (paired) {
    scalars[depth_residual_squared] = total.x;
    scalars[depth_next_rho] = total.y;
    depth_step_weight(scalars, counters, scalars[depth_threshold]);
  } else {
    scalars[depth_curvature] = total.x;
    depth_step_length(scalars, counters);
  }
}

// Each lane holds two sites of the 64-site tile. The two reductions use
// disjoint partials, so each block can compute the same ordered totals locally.
struct DepthSite {
  unsigned adjacent[6];
  double weight[6], edge, diagonal;
  __device__ void load(unsigned i, const unsigned* neighbors, const float* conductance,
                       const float* boundary, const float* diagonal, DepthFlowScales scales) {
    edge = boundary[i];
    this->diagonal = diagonal[i];
#pragma unroll
    for (unsigned j = 0; j < 6; ++j) {
      adjacent[j] = neighbors[6 * i + j];
      weight[j] = adjacent[j] == 0xffffffffU
                      ? 0.0
                      : static_cast<double>(conductance[6 * i + j]) * scales.inverse_square[j / 2];
    }
  }
  __device__ double apply(const double* d, double center) const {
    double v = edge * center;
#pragma unroll
    for (unsigned j = 0; j < 6; ++j)
      if (adjacent[j] != 0xffffffffU) v += weight[j] * (center - d[adjacent[j]]);
    return v;
  }
};

// Mirror batched_conjugate_gradient: round the square root and both
// products in double precision, including for subsequent batches.
__device__ double depth_stopping_threshold(double squared_norm, float tolerance) {
  const double bound = static_cast<double>(tolerance) * __dsqrt_rn(squared_norm);
  return bound * bound;
}

__global__ void depth_cooperative(double* solution, double* residual, double* direction,
                                  const float* diagonal, const unsigned* neighbors,
                                  const float* conductance, const float* boundary, double* scalars,
                                  unsigned* counters, DepthFlowScales scales, unsigned count,
                                  unsigned iterations, double2* partials, float tolerance) {
  if (scalars[depth_rhs_squared] == 0.0) return;
  const double threshold = depth_stopping_threshold(scalars[depth_rhs_squared], tolerance);
  auto grid = cooperative_groups::this_grid();
  const auto tiles = (count - 1) / 64 + 1;
  const unsigned lane = threadIdx.x % 32, tile = grid.thread_rank() / 32;
  const auto first = tile * 64 + lane;
  __shared__ double local[depth_scalar_count];
  __shared__ unsigned flags[depth_counter_count];
  static_assert(depth_cooperative_threads >= depth_cooperative_sites / flow_reduction_width);
  __shared__ double2 terms[depth_cooperative_threads];
  if (threadIdx.x < depth_scalar_count) local[threadIdx.x] = scalars[threadIdx.x];
  if (threadIdx.x < depth_counter_count) flags[threadIdx.x] = counters[threadIdx.x];
  DepthSite site[2];
  double x[2], r[2], d[2], v[2], z[2];
#pragma unroll
  for (unsigned k = 0; k < 2; ++k) {
    unsigned i = first + 32 * k;
    if (i < count) {
      site[k].load(i, neighbors, conductance, boundary, diagonal, scales);
      x[k] = solution[i];
      r[k] = residual[i];
      d[k] = direction[i];
    }
  }
  // All blocks see the same ordered sums and stop together. The three
  // grid barriers publish curvature, residual products, then the new
  // direction. Only the direction is needed by neighboring sites.
  for (unsigned iter = 0; iter < iterations; ++iter) {
    double2 product[2]{};
#pragma unroll
    for (unsigned k = 0; k < 2; ++k)
      if (first + 32 * k < count) {
        v[k] = site[k].apply(direction, d[k]);
        product[k].x = d[k] * v[k];
      }
    auto sum = reduce_depth_pair<false>(product[0], product[1]);
    if (!lane && tile < tiles) partials[tile] = sum;
    grid.sync();
    if (threadIdx.x < tiles) terms[threadIdx.x] = partials[threadIdx.x];
    __syncthreads();
    if (!threadIdx.x) {
      local[depth_curvature] = depth_sum(terms, tiles).x;
      depth_step_length(local, flags);
    }
    __syncthreads();
    if (flags[depth_stopped]) break;
#pragma unroll
    for (unsigned k = 0; k < 2; ++k)
      if (first + 32 * k < count) {
        x[k] += local[depth_alpha] * d[k];
        r[k] -= local[depth_alpha] * v[k];
        z[k] = site[k].diagonal > 0 ? r[k] / site[k].diagonal : 0;
        product[k] = make_double2(r[k] * r[k], r[k] * z[k]);
      }
    sum = reduce_depth_pair<true>(product[0], product[1]);
    if (!lane && tile < tiles) partials[tiles + tile] = sum;
    grid.sync();
    if (threadIdx.x < tiles) terms[threadIdx.x] = partials[tiles + threadIdx.x];
    __syncthreads();
    if (!threadIdx.x) {
      auto total = depth_sum(terms, tiles);
      local[depth_residual_squared] = total.x;
      local[depth_next_rho] = total.y;
      depth_step_weight(local, flags, threshold);
    }
    __syncthreads();
    if (flags[depth_stopped]) break;
#pragma unroll
    for (unsigned k = 0; k < 2; ++k)
      if (first + 32 * k < count) {
        d[k] = z[k] + local[depth_beta] * d[k];
        direction[first + 32 * k] = d[k];
      }
    grid.sync();
  }
#pragma unroll
  for (unsigned k = 0; k < 2; ++k)
    if (first + 32 * k < count) {
      solution[first + 32 * k] = x[k];
      residual[first + 32 * k] = r[k];
    }
  if (!grid.thread_rank()) {
    scalars[depth_rho] = local[depth_rho];
    scalars[depth_residual_squared] = local[depth_residual_squared];
    for (int i = 0; i < depth_counter_count; i++) counters[i] = flags[i];
  }
}

__global__ void depth_flow_pcg_group(double* solution, double* residual, double* preconditioned,
                                     double* direction, double* transformed, const float* diagonal,
                                     const std::uint32_t* neighbors, const float* conductance,
                                     const float* boundary_conductance, double* scalars,
                                     std::uint32_t* counters, DepthFlowScales scales,
                                     std::uint32_t count, float tolerance,
                                     std::uint32_t iterations) {
  if (scalars[depth_rhs_squared] == 0.0) return;
  const double threshold = depth_stopping_threshold(scalars[depth_rhs_squared], tolerance);
  static_assert(depth_group_sites <= 2 * depth_fold_width * flow_reduction_width);
  __shared__ double2
      partials[(depth_group_sites + flow_reduction_width - 1) / flow_reduction_width];
  const auto lane = threadIdx.x;
  for (std::uint32_t iteration = 0; iteration < iterations; ++iteration) {
    const auto tiles = (count - 1) / flow_reduction_width + 1;
    depth_tiles<false>(
        [&](std::uint32_t index) {
          const auto value = depth_operator_site(direction, neighbors, conductance,
                                                 boundary_conductance, scales, index);
          transformed[index] = value;
          return make_double2(direction[index] * value, 0);
        },
        partials, count);
    __syncthreads();
    if (lane == 0) {
      scalars[depth_curvature] = depth_sum(partials, tiles).x;
      depth_step_length(scalars, counters);
    }
    __syncthreads();
    if (counters[depth_stopped] != 0) {
      return;
    }
    depth_tiles<true>(
        [&](unsigned i) {
          return depth_update_site(i, solution, residual, preconditioned, direction, transformed,
                                   diagonal, scalars[depth_alpha]);
        },
        partials, count);
    __syncthreads();
    if (lane == 0) {
      const auto sums = depth_sum(partials, tiles);
      scalars[depth_residual_squared] = sums.x;
      scalars[depth_next_rho] = sums.y;
      depth_step_weight(scalars, counters, threshold);
    }
    __syncthreads();
    if (counters[depth_stopped] != 0) {
      return;
    }
    const auto beta = scalars[depth_beta];
    for (auto index = lane; index < count; index += blockDim.x) {
      direction[index] = preconditioned[index] + beta * direction[index];
    }
    __syncthreads();
  }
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
                                      double* direction, std::uint32_t count,
                                      const unsigned* validation, unsigned* counters,
                                      cudaStream_t stream) {
  depth_flow_pcg_initialize<<<block_count(count), threads_per_block, 0, stream>>>(
      right_hand_side, diagonal, solution, residual, preconditioned, direction, count, validation,
      counters);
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

void launch_depth_flow_dot_partial(const double* left, const double* right, double* partials,
                                   std::uint32_t count, cudaStream_t stream) {
  depth_flow_dot_partial<<<block_count(count, flow_reduction_width), flow_reduction_width, 0,
                           stream>>>(left, right, partials, count);
}

cudaError_t depth_cooperative_capacity(int& capacity) {
  int device, supported, sms, active;
  auto status = cudaGetDevice(&device);
  if (status != cudaSuccess) return status;
  status = cudaDeviceGetAttribute(&supported, cudaDevAttrCooperativeLaunch, device);
  if (status != cudaSuccess) return status;
  if (!supported) {
    capacity = 0;
    return cudaSuccess;
  }
  status = cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, device);
  if (status != cudaSuccess) return status;
  status = cudaOccupancyMaxActiveBlocksPerMultiprocessor(&active, depth_cooperative,
                                                         depth_cooperative_threads, 0);
  if (status != cudaSuccess) return status;
  capacity = active * sms;
  return cudaSuccess;
}

cudaError_t launch_depth_cooperative(double* solution, double* residual, double* direction,
                                     const float* diagonal, const unsigned* neighbors,
                                     const float* conductance, const float* boundary,
                                     double* scalars, unsigned* counters, DepthFlowScales scales,
                                     unsigned count, unsigned iterations, double2* partials,
                                     float tolerance, cudaStream_t stream) {
  constexpr unsigned threads = depth_cooperative_threads;
  const auto blocks = depth_cooperative_blocks(count);
  void* args[] = {&solution,    &residual,   &direction, &diagonal, &neighbors,
                  &conductance, &boundary,   &scalars,   &counters, &scales,
                  &count,       &iterations, &partials,  &tolerance};
  return cudaLaunchCooperativeKernel(reinterpret_cast<const void*>(depth_cooperative), blocks,
                                     threads, args, 0, stream);
}

void launch_depth_flow_pcg_batch(double* solution, double* residual, double* preconditioned,
                                 double* direction, double* transformed, const float* diagonal,
                                 const std::uint32_t* neighbors, const float* conductance,
                                 const float* boundary_conductance, double* scalars,
                                 std::uint32_t* counters, DepthFlowScales scales,
                                 std::uint32_t count, std::uint32_t iterations, double2* partials,
                                 cudaStream_t stream) {
  const auto tiles = (count - 1) / flow_reduction_width + 1;
  const auto blocks = (tiles - 1) / 8 + 1;
  for (unsigned i = 0; i < iterations; ++i) {
    depth_curvature_tiles<<<blocks, 256, 0, stream>>>(direction, neighbors, conductance,
                                                      boundary_conductance, transformed, scales,
                                                      count, counters, partials);
    depth_finish<false><<<1, 128, 0, stream>>>(partials, tiles, scalars, counters);
    depth_update_tiles<<<blocks, 256, 0, stream>>>(solution, residual, preconditioned, direction,
                                                   transformed, diagonal, scalars, counters, count,
                                                   partials);
    depth_finish<true><<<1, 128, 0, stream>>>(partials, tiles, scalars, counters);
    depth_flow_pcg_direction<<<block_count(count), threads_per_block, 0, stream>>>(
        preconditioned, direction, scalars, counters, count);
  }
}

void launch_depth_flow_pcg_group(double* solution, double* residual, double* preconditioned,
                                 double* direction, double* transformed, const float* diagonal,
                                 const std::uint32_t* neighbors, const float* conductance,
                                 const float* boundary_conductance, double* scalars,
                                 std::uint32_t* counters, DepthFlowScales scales,
                                 std::uint32_t count, float tolerance, std::uint32_t iterations,
                                 cudaStream_t stream) {
  depth_flow_pcg_group<<<1, threads_per_block, 0, stream>>>(
      solution, residual, preconditioned, direction, transformed, diagonal, neighbors, conductance,
      boundary_conductance, scalars, counters, scales, count, tolerance, iterations);
}

// One pair per face keeps both contributions separate until inlet scaling.
namespace {

// Preserve make_flow_drag's division before depth averaging. One bit per
// site lets the final force sum skip empty sites in ascending order.
__global__ void deposit_loads(DepthAssembly g, const unsigned* status, std::size_t cells) {
  const unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
  for (std::size_t cell = i; cell < cells; cell += std::size_t(gridDim.x) * blockDim.x)
    if (status[cell]) atomicOr(g.invalid, unsigned(depth_no_support));
  const unsigned sites = g.nx * g.ny * g.nz;
  float4 load{};
  if (i < sites) {
    const unsigned z = i % g.nz;
    if (z >= g.bottom && z - g.bottom < g.layers[i / g.nz]) {
      const auto* p = g.channels + i;
      load = make_float4(__fdiv_rn(p[0], g.viscosity), __fdiv_rn(p[sites], g.viscosity),
                         __fdiv_rn(p[2ull * sites], g.viscosity),
                         __fdiv_rn(p[3ull * sites], g.viscosity));
      if (!isfinite(load.x) || load.x < 0 || !isfinite(load.y) || !isfinite(load.z) ||
          !isfinite(load.w))
        atomicOr(g.invalid, unsigned(depth_invalid_operator));
    }
    g.loads[i] = load;
  }
  const auto mask =
      __ballot_sync(0xffffffff, load.x != 0 || load.y != 0 || load.z != 0 || load.w != 0);
  if (i < sites && i % 32 == 0) g.masks[i / 32] = mask;
}

__global__ void deposit_columns(DepthAssembly g) {
  const unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= g.nx * g.ny) return;
  float m = g.base[i];
  float2 f{};
  if (m > 0) {
    double drag = 0, sx = 0, sy = 0;
    for (unsigned k = 0; k < g.layers[i]; ++k) {
      const auto v = g.loads[i * g.nz + g.bottom + k];
      drag += v.x;
      sx += v.y;
      sy += v.z;
    }
    const double n = g.layers[i], h = g.heights[i];
    m = float(double(m) / (1.0 + __dmul_rn(h * h, drag / n) / 12.0));
    f = make_float2(float(g.force_scale * sx / n), float(g.force_scale * sy / n));
    // Underflow can close a column and change the active topology.
    if (!(m > 0) || !isfinite(f.x) || !isfinite(f.y))
      atomicOr(g.invalid, unsigned(depth_invalid_operator));
  }
  g.mobility[i] = m;
  g.force[i] = f;
}

// Use one writer per horizontal face. Both neighboring columns subsequently
// read the same rounded flux when forming the correction right hand side.
__global__ void deposit_faces(DepthAssembly g) {
  const unsigned face = blockIdx.x * blockDim.x + threadIdx.x;
  const unsigned offset = (g.nx + 1) * g.ny;
  if (face >= offset + g.nx * (g.ny + 1)) return;
  const bool x = face < offset;
  const unsigned index = x ? face : face - offset;
  const unsigned at = x ? index / g.ny : index % (g.ny + 1);
  const unsigned stride = x ? g.ny : 1;
  const unsigned hi = x ? index : index - index / (g.ny + 1);
  float flux = 0, conductance = 0, pressure = 0;
  if (at && at < (x ? g.nx : g.ny)) {
    const unsigned lo = hi - stride;
    const float l = x ? g.force[lo].x : g.force[lo].y;
    const float r = x ? g.force[hi].x : g.force[hi].y;
    flux =
        harmonic_mean(g.mobility[lo], g.mobility[hi]) * (__fmul_rn(0.5f, l) + __fmul_rn(0.5f, r));
  } else if (g.axis == (x ? 0u : 1u)) {
    const unsigned site = at ? hi - stride : hi;
    const float v = g.mobility[site];
    if (v > 0) {
      flux = v * (x ? g.force[site].x : g.force[site].y);
      conductance = __fdiv_rn((at ? -2.0f : 2.0f) * v, x ? g.dx : g.dy);
      pressure = at ? 0.0f : 1.0f;
    }
  }
  g.flux[face] = flux;
  g.face_conductance[face] = conductance;
  g.face_pressure[face] = pressure;
}

// Mirror DepthAveragedFlowSystem's x-/x+/y-/y+ addition order.
__global__ void deposit_operator(DepthAssembly g) {
  const unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= g.active) return;
  const unsigned site = g.sites[i];
  const float m = g.mobility[site];
  float diagonal = 0, boundary = 0, rhs = 0, correction = 0;
  for (unsigned a = 0; a < 2; ++a) {
    const unsigned at = a ? site % g.ny : site / g.ny;
    const unsigned stride = a ? 1 : g.ny;
    const unsigned face = a ? (g.nx + 1) * g.ny + site + site / g.ny : site;
    const float spacing = a ? g.dy : g.dx;
    correction += __fdiv_rn(g.flux[face] - g.flux[face + stride], spacing);
    const float inv = __fdiv_rn(1.0f, spacing * spacing);
    for (unsigned side = 0; side < 2; ++side) {
      float weight = 0;
      if (side ? at + 1 < (a ? g.ny : g.nx) : at > 0) {
        weight = harmonic_mean(m, g.mobility[side ? site + stride : site - stride]);
        diagonal += __fmul_rn(weight, inv);
      } else if (a == g.axis) {
        const float v = __fmul_rn(2.0f * m, inv);
        diagonal += v;
        boundary += v;
        if (!side) rhs += v;
      }
      g.weights[6 * i + 2 * a + side] = weight;
    }
  }
  if (!(diagonal > 0) || !isfinite(diagonal)) atomicOr(g.invalid, unsigned(depth_invalid_operator));
  g.weights[6 * i + 4] = g.weights[6 * i + 5] = 0;
  g.diagonal[i] = diagonal;
  g.boundary[i] = boundary;
  g.rhs[i] = rhs;
  g.correction[i] = correction;
}

__global__ void lift_horizontal(DepthLift g, const float* pressure, const float* correction,
                                const float* body, float2* faces) {
  const unsigned face = blockIdx.x * blockDim.x + threadIdx.x;
  if (face >= g.horizontal) return;
  const unsigned offset = (g.nx + 1) * g.ny;
  const bool x = face < offset;
  const unsigned index = x ? face : face - offset;
  const unsigned axis = x ? index / g.ny : index % (g.ny + 1);
  const unsigned stride = x ? g.ny : 1;
  const unsigned site = x ? index : index - index / (g.ny + 1);
  const unsigned lo = axis ? site - stride : site;
  const unsigned hi = axis == (x ? g.nx : g.ny) ? lo : site;
  const float height = fminf(g.heights[lo], g.heights[hi]);
  const unsigned end = g.bottom + min(g.layers[lo], g.layers[hi]);
  float2 v{};
  if (height > 0) {
    v.x = __fdiv_rn(pressure[face], height);
    v.y = __fdiv_rn(body[face] + correction[face], height);
  }
  for (unsigned z = 0; z < g.nz; ++z)
    faces[face * g.nz + z] = z >= g.bottom && z < end ? v : float2{};
}

__global__ void lift_vertical(DepthLift g, float2* faces) {
  const unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= g.nx * g.ny) return;
  const unsigned y = (g.nx + 1) * g.ny + i + i / g.ny;
  auto* out = faces + g.horizontal * g.nz + i * (g.nz + 1);
  for (unsigned z = 0; z <= g.nz; ++z) out[z] = {};
  const unsigned n = g.layers[i];
  if (n < 2) return;
  // Repeat the divergence calculation to avoid per-thread scratch.
  // Accumulate in the same order and precision as ShallowFlowReduction.
  double2 mean{}, vertical{};
  for (unsigned pass = 0; pass < 2; ++pass) {
    for (unsigned k = 0; k < n - pass; ++k) {
      const unsigned z = g.bottom + k;
      const auto a = faces[i * g.nz + z], b = faces[(i + g.ny) * g.nz + z];
      const auto c = faces[y * g.nz + z], d = faces[(y + 1) * g.nz + z];
      const double dx =
          static_cast<double>(__fdiv_rn(b.x - a.x, g.dx)) + __fdiv_rn(d.x - c.x, g.dy);
      const double dy =
          static_cast<double>(__fdiv_rn(b.y - a.y, g.dx)) + __fdiv_rn(d.y - c.y, g.dy);
      if (!pass) {
        mean.x += dx;
        mean.y += dy;
      } else {
        vertical.x -= __dmul_rn(g.dz, dx - mean.x);
        vertical.y -= __dmul_rn(g.dz, dy - mean.y);
        out[z + 1] = make_float2(float(vertical.x), float(vertical.y));
      }
    }
    if (!pass) {
      mean.x /= n;
      mean.y /= n;
    }
  }
}

// The inlet is a short strip. Preserve the serial double sum over open faces.
__global__ void inlet_scale(DepthLift g, const float2* faces, DepthScale* scale) {
  double2 sum{};
  unsigned count = 0;
  for (unsigned j = 0; j < (g.axis ? g.nx : g.ny); ++j) {
    const unsigned site = g.axis ? j * g.ny : j;
    if (g.mobility[site] <= 0) continue;
    const unsigned face = g.axis ? (g.nx + 1) * g.ny + j * (g.ny + 1) : j;
    for (unsigned k = 0; k < g.layers[site]; ++k) {
      const auto v = faces[face * g.nz + g.bottom + k];
      sum.x += v.x;
      sum.y += v.y;
      ++count;
    }
  }
  *scale = {};
  scale->count = count;
  if (count) {
    scale->mean = float(sum.x / count);
    if (scale->mean != 0)
      scale->factor = __fdiv_rn(g.requested - float(sum.y / count), scale->mean);
  }
}

__global__ void combine_faces(DepthLift g, const float2* faces, DepthScale* scale, float* output) {
  const unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
  float peak = 0;
  if (i < g.nx * g.ny) g.pressure[i] = __dmul_rn(g.pressure[i], scale->factor) + g.correction[i];
  if (i < g.total) {
    const auto v = faces[i];
    output[i] = __fmul_rn(v.x, scale->factor) + v.y;
    if (!isfinite(output[i])) atomicExch(&scale->invalid, 1u);
    peak = isfinite(v.x) ? fabsf(v.x) : CUDART_INF_F;
  }
  for (int step = 16; step; step /= 2) peak = fmaxf(peak, __shfl_down_sync(0xffffffff, peak, step));
  if (!(threadIdx.x % 32)) atomicMax(&scale->peak_bits, __float_as_uint(peak));
}

// Only the two faces on the flow axis are fixed for this fast path.
// Match signal_operator_diagonal's float arithmetic and axis order.
__global__ void depth_transport(DepthLift g, const float* field, float diffusion, float* boundaries,
                                DepthScale* result) {
  const unsigned site = blockIdx.x * blockDim.x + threadIdx.x;
  if (site >= g.nx * g.ny * g.nz) return;
  const unsigned i = site / g.nz, z = site % g.nz;
  const unsigned x = i / g.ny, y = i % g.ny;
  const unsigned at[] = {x, y, z};
  const unsigned dims[] = {g.nx, g.ny, g.nz};
  const unsigned stride[] = {g.ny * g.nz, g.nz, 1};
  const unsigned lo[] = {site, ((g.nx + 1) * g.ny + i + x) * g.nz + z,
                         g.horizontal * g.nz + site + i};
  const float spacing[] = {g.dx, g.dy, g.dz};
  if (!at[g.axis] || at[g.axis] + 1 == dims[g.axis]) {
    const unsigned width = g.axis ? g.nx : g.ny;
    const unsigned j = (g.axis ? x : y) * g.nz + z;
    if (!at[g.axis]) boundaries[j] = field[lo[g.axis]];
    if (at[g.axis] + 1 == dims[g.axis])
      boundaries[width * g.nz + j] = field[lo[g.axis] + stride[g.axis]];
  }
  if (z < g.bottom || z >= g.bottom + g.layers[i]) return;
  float diagonal = 0;
  for (unsigned a = 0; a < 3; ++a) {
    if (dims[a] == 1) continue;
    const bool lower =
        at[a] == 0 ? a != g.axis
                   : (a == 2 ? z == g.bottom : z >= g.bottom + g.layers[i - (a ? 1 : g.ny)]);
    const bool upper = at[a] + 1 == dims[a]
                           ? a != g.axis
                           : (a == 2 ? z + 1 == g.bottom + g.layers[i]
                                     : z >= g.bottom + g.layers[i + (a ? 1 : g.ny)]);
    const auto inv = __fdiv_rn(1.0f, spacing[a]);
    const auto d = __fmul_rn(diffusion * inv, inv);
    diagonal -= 2.0f * d;
    if (lower) diagonal += d;
    if (upper) diagonal += d;
    const auto l = field[lo[a]], h = field[lo[a] + stride[a]];
    if (!upper && h > 0) diagonal -= __fmul_rn(h, inv);
    if (!lower && l < 0) diagonal += __fmul_rn(l, inv);
  }
  if (diagonal < 0) atomicMax(&result->diagonal_bits, __float_as_uint(-diagonal));
}

// Only sites touched by the deposit contribute. Keep the host's ascending
// site order and double additions, including for cancellation near balance.
__global__ void depth_received(DepthLift g, const float* field, const DepthForce* forces,
                               unsigned count, DepthScale* result) {
  double sum[3]{};
  const auto words = g.masks ? 1 + (g.nx * g.ny * g.nz - 1) / 32 : count;
  for (unsigned k = 0; k < words; ++k) {
    unsigned mask = g.masks ? g.masks[k] : 1u;
    while (mask) {
      DepthForce f;
      if (g.masks) {
        const unsigned site = k * 32 + __ffs(mask) - 1;
        const auto load = g.loads[site];
        f = {site, load.x, {load.y, load.z, load.w}};
      } else {
        f = forces[k];
      }
      mask &= mask - 1;
      const unsigned site = f.site, i = site / g.nz;
      const unsigned lo[] = {site, ((g.nx + 1) * g.ny + i + i / g.ny) * g.nz + site % g.nz,
                             g.horizontal * g.nz + site + i};
      const unsigned stride[] = {g.ny * g.nz, g.nz, 1};
      for (unsigned a = 0; a < 3; ++a) {
        const float v = 0.5f * (field[lo[a]] + field[lo[a] + stride[a]]);
        sum[a] += double(f.source[a]) - __dmul_rn(double(f.drag), double(v));
      }
    }
  }
  for (unsigned a = 0; a < 3; ++a) result->received[a] = sum[a];
}

}  // namespace

void launch_depth_assembly(DepthAssembly g, const unsigned* status, std::size_t cells,
                           cudaStream_t stream) {
  const unsigned columns = g.nx * g.ny;
  const unsigned faces = (g.nx + 1) * g.ny + g.nx * (g.ny + 1);
  deposit_loads<<<1 + (columns * g.nz - 1) / 256, 256, 0, stream>>>(g, status, cells);
  deposit_columns<<<1 + (columns - 1) / 256, 256, 0, stream>>>(g);
  deposit_faces<<<1 + (faces - 1) / 256, 256, 0, stream>>>(g);
  if (g.active) deposit_operator<<<1 + (g.active - 1) / 256, 256, 0, stream>>>(g);
}

void launch_depth_summary(DepthLift grid, const float* field, float diffusion,
                          const DepthForce* forces, unsigned count, float* boundaries,
                          DepthScale* result, cudaStream_t stream) {
  depth_transport<<<1 + (grid.nx * grid.ny * grid.nz - 1) / 256, 256, 0, stream>>>(
      grid, field, diffusion, boundaries, result);
  depth_received<<<1, 1, 0, stream>>>(grid, field, forces, count, result);
}

void launch_depth_lift(DepthLift g, const float* pressure, const float* correction,
                       const float* body, float2* faces, DepthScale* scale, float* output,
                       cudaStream_t stream) {
  lift_horizontal<<<1 + (g.horizontal - 1) / 256, 256, 0, stream>>>(g, pressure, correction, body,
                                                                    faces);
  lift_vertical<<<1 + (g.nx * g.ny - 1) / 256, 256, 0, stream>>>(g, faces);
  inlet_scale<<<1, 1, 0, stream>>>(g, faces, scale);
  combine_faces<<<1 + (g.total - 1) / 256, 256, 0, stream>>>(g, faces, scale, output);
}
}  // namespace microsimulator::cuda

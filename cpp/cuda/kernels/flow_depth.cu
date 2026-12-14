#include <cooperative_groups.h>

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

__global__ void depth_cooperative(double* solution, double* residual, double* direction,
                                  const float* diagonal, const unsigned* neighbors,
                                  const float* conductance, const float* boundary, double* scalars,
                                  unsigned* counters, DepthFlowScales scales, unsigned count,
                                  unsigned iterations, double2* partials, double threshold) {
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
                                     std::uint32_t count, double threshold,
                                     std::uint32_t iterations) {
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
                                      double* direction, std::uint32_t count, cudaStream_t stream) {
  depth_flow_pcg_initialize<<<block_count(count), threads_per_block, 0, stream>>>(
      right_hand_side, diagonal, solution, residual, preconditioned, direction, count);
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
                                     double threshold, cudaStream_t stream) {
  constexpr unsigned threads = depth_cooperative_threads;
  const auto blocks = depth_cooperative_blocks(count);
  void* args[] = {&solution,    &residual,   &direction, &diagonal, &neighbors,
                  &conductance, &boundary,   &scalars,   &counters, &scales,
                  &count,       &iterations, &partials,  &threshold};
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
                                 std::uint32_t count, double threshold, std::uint32_t iterations,
                                 cudaStream_t stream) {
  depth_flow_pcg_group<<<1, threads_per_block, 0, stream>>>(
      solution, residual, preconditioned, direction, transformed, diagonal, neighbors, conductance,
      boundary_conductance, scalars, counters, scales, count, threshold, iterations);
}

}  // namespace microsimulator::cuda

#include <cmath>

#include "signals.cuh"

namespace microsimulator::cuda {
namespace {

struct TransportPoint {
  float rate;
  float diagonal;
};

// The share of the diffusivity that a face between two sites keeps: the
// harmonic mean of theirs, which carries the flux of two half spacings in
// series.
__device__ float face_share(float own, float other) {
  const auto both = own + other;
  return both > 0.0F ? 2.0F * own * other / both : 0.0F;
}

// The rate at a site under the grid's transport and reaction. With `whole` it
// is that of the levels `field` under upwind transport, with what the
// reservoirs and the sources bring in. Without, it is that of the change
// `field` of the grid's levels: neither alters it, and the limiter, which
// reads both, adds its whole correction.
__device__ TransportPoint transport_point(const float* field, bool whole,
                                          const SignalOperatorGpu& grid, std::uint32_t index) {
  const auto& shape = grid.shape;
  const auto& boundaries = grid.boundaries;
  const auto* obstacles = grid.obstacles;
  const auto* fixed_values = grid.fixed_values;
  const auto signal_count = grid.signal_count;
  const auto signal = signal_count == 1 ? 0U : index / shape.sites;
  const auto site = index - signal * shape.sites;
  const auto x = shape.y * shape.z == 1 ? site : site / (shape.y * shape.z);
  const auto yz = site - x * shape.y * shape.z;
  const auto y = shape.z == 1 ? yz : yz / shape.z;
  const auto z = yz - y * shape.z;
  if (obstacles[site] != 0) {
    return {.rate = 0.0F, .diagonal = 0.0F};
  }
  const auto current = field[index];

  float lower[3];
  float upper[3];
  lower[0] = x == 0
                 ? exterior_value(boundaries.x_lower, fixed_values, whole, 0, boundaries.offsets[0],
                                  y * shape.z + z, signal, signal_count, current)
                 : grid_level(field, shape, signal, x - 1, y, z);
  upper[0] = x + 1 == shape.x
                 ? exterior_value(boundaries.x_upper, fixed_values, whole, 1, boundaries.offsets[1],
                                  y * shape.z + z, signal, signal_count, current)
                 : grid_level(field, shape, signal, x + 1, y, z);
  if (shape.y > 1) {
    lower[1] =
        y == 0 ? exterior_value(boundaries.y_lower, fixed_values, whole, 2, boundaries.offsets[2],
                                x * shape.z + z, signal, signal_count, current)
               : grid_level(field, shape, signal, x, y - 1, z);
    upper[1] = y + 1 == shape.y ? exterior_value(boundaries.y_upper, fixed_values, whole, 3,
                                                 boundaries.offsets[3], x * shape.z + z, signal,
                                                 signal_count, current)
                                : grid_level(field, shape, signal, x, y + 1, z);
  }
  if (shape.z > 1) {
    lower[2] =
        z == 0 ? exterior_value(boundaries.z_lower, fixed_values, whole, 4, boundaries.offsets[4],
                                x * shape.y + y, signal, signal_count, current)
               : grid_level(field, shape, signal, x, y, z - 1);
    upper[2] = z + 1 == shape.z ? exterior_value(boundaries.z_upper, fixed_values, whole, 5,
                                                 boundaries.offsets[5], x * shape.y + y, signal,
                                                 signal_count, current)
                                : grid_level(field, shape, signal, x, y, z + 1);
  }
  const std::uint32_t dimensions[3]{shape.x, shape.y, shape.z};
  const auto faces = grid_face_state(shape, boundaries, obstacles, grid.x_faces, grid.y_faces,
                                     grid.z_faces, grid.has_velocity_field, x, y, z);
  const bool* closed_lower = faces.closed_lower;
  const bool* closed_upper = faces.closed_upper;
  const float* face_lower = faces.lower;
  const float* face_upper = faces.upper;
  const std::uint32_t coordinate[3]{x, y, z};
  const std::uint32_t stride[3]{shape.y * shape.z, shape.z, 1};
  const float grid_spacing[3]{grid.spacing.x, grid.spacing.y, grid.spacing.z};
  // A face on the exterior keeps the site's own share of the diffusivity.
  float lower_share[3]{1.0F, 1.0F, 1.0F};
  float upper_share[3]{1.0F, 1.0F, 1.0F};
  if (grid.diffusion_share != nullptr) {
    const auto own = grid.diffusion_share[site];
    for (std::uint32_t axis = 0; axis < 3; ++axis) {
      lower_share[axis] =
          coordinate[axis] == 0 ? own : face_share(own, grid.diffusion_share[site - stride[axis]]);
      upper_share[axis] = coordinate[axis] + 1 == dimensions[axis]
                              ? own
                              : face_share(own, grid.diffusion_share[site + stride[axis]]);
    }
  }
  float rate = 0.0F;
  float diagonal = 0.0F;
  for (std::uint32_t axis = 0; axis < 3; ++axis) {
    if (dimensions[axis] == 1) {
      continue;
    }
    if (closed_lower[axis]) {
      lower[axis] = current;
    }
    if (closed_upper[axis]) {
      upper[axis] = current;
    }
    const auto inverse_spacing = 1.0F / grid_spacing[axis];
    const auto diffusion_scale = grid.diffusion[signal] * inverse_spacing * inverse_spacing;
    rate += diffusion_scale * (lower_share[axis] * (lower[axis] - current) +
                               upper_share[axis] * (upper[axis] - current));
    diagonal -= diffusion_scale * (lower_share[axis] + upper_share[axis]);
    if (closed_lower[axis]) {
      diagonal += diffusion_scale * lower_share[axis];
    }
    if (closed_upper[axis]) {
      diagonal += diffusion_scale * upper_share[axis];
    }
    auto lower_flux =
        face_lower[axis] >= 0.0F ? face_lower[axis] * lower[axis] : face_lower[axis] * current;
    auto upper_flux =
        face_upper[axis] >= 0.0F ? face_upper[axis] * current : face_upper[axis] * upper[axis];
    if (closed_lower[axis]) {
      lower_flux = 0.0F;
    }
    if (closed_upper[axis]) {
      upper_flux = 0.0F;
    }
    rate -= (upper_flux - lower_flux) * inverse_spacing;
    if (!whole && boundaries.advection_scheme == 1) {
      rate -= van_leer_correction(grid.levels, field, obstacles, index, site, coordinate[axis],
                                  dimensions[axis], stride[axis], closed_lower[axis],
                                  closed_upper[axis], face_lower[axis], face_upper[axis]) *
              inverse_spacing;
    }
    if (!closed_upper[axis] && face_upper[axis] > 0.0F) {
      diagonal -= face_upper[axis] * inverse_spacing;
    }
    if (!closed_lower[axis] && face_lower[axis] < 0.0F) {
      diagonal += face_lower[axis] * inverse_spacing;
    }
  }
  rate += (whole ? grid.reaction_source[index] : 0.0F) - grid.reaction_loss[index] * current;
  diagonal -= grid.reaction_loss[index];
  return {.rate = rate, .diagonal = diagonal};
}

__global__ void signal_square_terms(const float* input, float* terms, SignalOperatorGpu grid) {
  const auto entry = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (entry < grid.level_count()) {
    const auto value = input[fluid_level(grid.fluid, grid.shape.sites, entry)];
    terms[entry] = value * value;
  }
}

__global__ void begin_signal_change(float* change, SignalOperatorGpu grid) {
  const auto entry = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (entry < grid.level_count()) {
    const auto index = fluid_level(grid.fluid, grid.shape.sites, entry);
    change[index] += grid.dt * transport_point(grid.levels, true, grid, index).rate;
  }
}

__global__ void add_signal_change(const float* change, float* output, SignalOperatorGpu grid) {
  const auto entry = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (entry < grid.level_count()) {
    const auto index = fluid_level(grid.fluid, grid.shape.sites, entry);
    output[index] = grid.levels[index] + change[index];
  }
}

__device__ void signal_implicit_jacobi_at(const float* current, float* output,
                                          const float* right_hand_side,
                                          const SignalOperatorGpu& grid, std::uint32_t* error,
                                          std::uint32_t entry) {
  const auto index = fluid_level(grid.fluid, grid.shape.sites, entry);
  const auto transport = transport_point(current, false, grid, index);
  const auto remainder = transport.rate - transport.diagonal * current[index];
  const auto update =
      (right_hand_side[index] + grid.dt * remainder) / (1.0F - grid.dt * transport.diagonal);
  const auto relaxation =
      grid.boundaries.advection_scheme == 1 ? shared::van_leer_relaxation : 1.0F;
  const auto candidate = current[index] + relaxation * (update - current[index]);
  output[index] = candidate;
  if (!isfinite(candidate)) {
    atomicOr(error, 1U);
  }
}

__global__ void signal_implicit_jacobi(const float* current, float* output,
                                       const float* right_hand_side, SignalOperatorGpu grid,
                                       std::uint32_t* error, const std::uint32_t* gate) {
  const auto entry = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (entry >= grid.level_count() || (gate != nullptr && *gate != 0U)) {
    return;
  }
  signal_implicit_jacobi_at(current, output, right_hand_side, grid, error, entry);
}

__device__ void signal_implicit_residual_terms_at(const float* current,
                                                  const float* right_hand_side, float* terms,
                                                  const SignalOperatorGpu& grid,
                                                  std::uint32_t entry) {
  const auto index = fluid_level(grid.fluid, grid.shape.sites, entry);
  const auto transport = transport_point(current, false, grid, index);
  const auto residual = right_hand_side[index] - current[index] + grid.dt * transport.rate;
  *terms = residual * residual;
}

// Ascending shuffle distances reproduce adjacent-pair sums. Do not add
// padding to an odd tail, even on the last partial warp.
__device__ float warp_pairs(float value, unsigned index, unsigned count) {
#pragma unroll
  for (unsigned stride = 1; stride < 32; stride *= 2) {
    const float other = __shfl_down_sync(0xffffffffU, value, stride);
    if (index + stride < count) value += other;
  }
  return value;
}

__device__ void reduce_tile(float* terms, unsigned count) {
  static_assert(signal_tile == 256);
  __shared__ float sums[signal_tile / 32];
  const unsigned lane = threadIdx.x % 32;
  const unsigned warp = threadIdx.x / 32;
  __syncthreads();
  const float value = threadIdx.x < count ? terms[threadIdx.x] : 0.0F;
  const float sum = warp_pairs(value, threadIdx.x, count);
  if (!lane) sums[warp] = sum;
  __syncthreads();
  if (warp == 0) {
    const unsigned warps = (count + 31) / 32;
    const float total = warp_pairs(lane < warps ? sums[lane] : 0.0F, lane, warps);
    if (!lane) terms[0] = total;
  }
  __syncthreads();
}

// Each level combines exactly the adjacent pairs of the previous level.
// Leave an unpaired tail in place, including at a partial tile boundary.
__device__ void reduce_group(float* terms, std::uint32_t count) {
  __syncthreads();
  for (unsigned stride = 1; stride < count; stride *= 2) {
    for (unsigned i = threadIdx.x * (2 * stride); i + stride < count;
         i += blockDim.x * (2 * stride)) {
      terms[i] += terms[i + stride];
    }
    __syncthreads();
  }
}

__global__ void signal_implicit_residual_terms(const float* current, const float* right_hand_side,
                                               float* terms, SignalOperatorGpu grid,
                                               const std::uint32_t* gate) {
  if (gate && *gate) return;
  __shared__ float tile[signal_tile];
  const unsigned base = blockIdx.x * signal_tile;
  const unsigned size = min(grid.level_count() - base, signal_tile);
  if (threadIdx.x < size) {
    signal_implicit_residual_terms_at(current, right_hand_side, tile + threadIdx.x, grid,
                                      base + threadIdx.x);
  }
  reduce_tile(tile, size);
  if (!threadIdx.x) terms[blockIdx.x] = tile[0];
}

__global__ void reduce_sum_pairs(const float* input, float* output, std::uint32_t count,
                                 const std::uint32_t* gate) {
  if (gate && *gate) return;
  __shared__ float terms[signal_tile];
  const auto base = blockIdx.x * signal_tile;
  const auto size = min(count - base, signal_tile);
  if (threadIdx.x < size) terms[threadIdx.x] = input[base + threadIdx.x];
  reduce_tile(terms, size);
  if (threadIdx.x == 0) output[blockIdx.x] = terms[0];
}

__device__ void finish_signal_sweep_check(const float* reduction, const std::uint32_t* error,
                                          SignalSweepStateGpu* state, float threshold,
                                          std::uint32_t level_count,
                                          std::uint32_t fluid_level_count) {
  if (blockIdx.x * blockDim.x + threadIdx.x != 0 || state->done != 0U) {
    return;
  }
  state->iterations += 1U;
  const auto sum = fluid_level_count == 0 ? 0.0F : reduction[0];
  const auto rms = sqrtf(sum / static_cast<float>(level_count));
  state->residual_rms = rms;
  if (*error != 0U) {
    state->invalid = 1U;
    state->done = 1U;
  } else if (!isfinite(rms) || rms <= threshold) {
    state->done = 1U;
  }
}

__global__ void signal_sweep_check(const float* reduction, unsigned partial_count,
                                   const std::uint32_t* error, SignalSweepStateGpu* state,
                                   std::uint32_t level_count, std::uint32_t fluid_level_count) {
  if (__syncthreads_or(state->done)) return;
  __shared__ float terms[signal_tile];
  if (threadIdx.x < partial_count) terms[threadIdx.x] = reduction[threadIdx.x];
  reduce_tile(terms, partial_count);
  finish_signal_sweep_check(terms, error, state, state->threshold, level_count, fluid_level_count);
}

__global__ void signal_grouped(const float* current, float* first, float* second,
                               const float* right_hand_side, SignalOperatorGpu grid,
                               std::uint32_t* error, SignalSweepStateGpu* state, float threshold,
                               std::uint32_t level_count, std::uint32_t sweeps) {
  extern __shared__ float terms[];
  const auto count = grid.level_count();
  for (unsigned sweep = 0; sweep < sweeps; ++sweep) {
    auto* output = sweep % 2 ? second : first;
    for (auto entry = threadIdx.x; entry < count; entry += blockDim.x) {
      signal_implicit_jacobi_at(current, output, right_hand_side, grid, error, entry);
    }
    __syncthreads();
    for (auto entry = threadIdx.x; entry < count; entry += blockDim.x) {
      signal_implicit_residual_terms_at(output, right_hand_side, terms + entry, grid, entry);
    }
    reduce_group(terms, count);
    finish_signal_sweep_check(terms, error, state, threshold, level_count, count);
    __syncthreads();
    if (state->done) return;
    current = output;
  }
}

constexpr std::uint32_t threads_per_block = signal_tile;

// How many blocks give every fluid level of every signal a thread.
std::uint32_t fluid_blocks(const SignalOperatorGpu& grid) {
  const auto entries = grid.level_count();
  return entries == 0 ? 0 : ((entries - 1) / threads_per_block) + 1;
}

}  // namespace

void launch_signal_square_terms(const float* input, float* terms, const SignalOperatorGpu& grid,
                                cudaStream_t stream) {
  const auto block_count = fluid_blocks(grid);
  if (block_count == 0) {
    return;
  }
  signal_square_terms<<<block_count, threads_per_block, 0, stream>>>(input, terms, grid);
}

void launch_begin_signal_change(float* change, const SignalOperatorGpu& grid, cudaStream_t stream) {
  const auto block_count = fluid_blocks(grid);
  if (block_count == 0) {
    return;
  }
  begin_signal_change<<<block_count, threads_per_block, 0, stream>>>(change, grid);
}

void launch_add_signal_change(const float* change, float* output, const SignalOperatorGpu& grid,
                              cudaStream_t stream) {
  const auto block_count = fluid_blocks(grid);
  if (block_count == 0) {
    return;
  }
  add_signal_change<<<block_count, threads_per_block, 0, stream>>>(change, output, grid);
}

void launch_signal_implicit_jacobi(const float* current, float* output,
                                   const float* right_hand_side, const SignalOperatorGpu& grid,
                                   std::uint32_t* error, cudaStream_t stream,
                                   const std::uint32_t* gate) {
  const auto block_count = fluid_blocks(grid);
  if (block_count == 0) {
    return;
  }
  signal_implicit_jacobi<<<block_count, threads_per_block, 0, stream>>>(
      current, output, right_hand_side, grid, error, gate);
}

void launch_signal_implicit_residual_terms(const float* current, const float* right_hand_side,
                                           float* terms, const SignalOperatorGpu& grid,
                                           cudaStream_t stream, const std::uint32_t* gate) {
  const auto block_count = fluid_blocks(grid);
  if (block_count == 0) {
    return;
  }
  signal_implicit_residual_terms<<<block_count, threads_per_block, 0, stream>>>(
      current, right_hand_side, terms, grid, gate);
}

void launch_signal_grouped(const float* current, float* first, float* second,
                           const float* right_hand_side, const SignalOperatorGpu& grid,
                           std::uint32_t* error, SignalSweepStateGpu* state, float threshold,
                           std::uint32_t level_count, std::uint32_t sweeps, cudaStream_t stream) {
  signal_grouped<<<1, threads_per_block, grid.level_count() * sizeof(float), stream>>>(
      current, first, second, right_hand_side, grid, error, state, threshold, level_count, sweeps);
}

void launch_reduce_sum_pairs(const float* input, float* output, std::uint32_t element_count,
                             cudaStream_t stream, const std::uint32_t* gate) {
  const auto block_count = signal_tiles(element_count);
  if (!block_count) return;
  reduce_sum_pairs<<<block_count, signal_tile, 0, stream>>>(input, output, element_count, gate);
}

void launch_signal_sweep_check(const float* reduction, unsigned partial_count,
                               const std::uint32_t* error, SignalSweepStateGpu* state,
                               std::uint32_t level_count, std::uint32_t fluid_level_count,
                               cudaStream_t stream) {
  signal_sweep_check<<<1, signal_tile, 0, stream>>>(reduction, partial_count, error, state,
                                                    level_count, fluid_level_count);
}

}  // namespace microsimulator::cuda

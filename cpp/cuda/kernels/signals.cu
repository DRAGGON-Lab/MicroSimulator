#include <cfloat>
#include <cmath>

#include "signals.cuh"

namespace microsimulator::cuda {
namespace {

struct TransportPoint {
  float rate;
  float diagonal;
};

__device__ TransportPoint transport_point(
    const float* levels, const float* diffusion, const float4* advection, const float* fixed_values,
    const float* reaction_source, const float* reaction_loss, const std::uint8_t* obstacles,
    const float* x_faces, const float* y_faces, const float* z_faces,
    std::uint32_t has_velocity_field, SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape,
    float4 spacing, std::uint32_t signal_count, std::uint32_t index) {
  const auto signal = signal_count == 1 ? 0U : index / shape.sites;
  const auto site = index - signal * shape.sites;
  const auto x = shape.y * shape.z == 1 ? site : site / (shape.y * shape.z);
  const auto yz = site - x * shape.y * shape.z;
  const auto y = shape.z == 1 ? yz : yz / shape.z;
  const auto z = yz - y * shape.z;
  if (obstacles[site] != 0) {
    return {.rate = 0.0F, .diagonal = 0.0F};
  }
  const auto current = levels[index];

  float lower[3];
  float upper[3];
  lower[0] = x == 0 ? exterior_value(boundaries.x_lower, fixed_values, 0, boundaries.offsets[0],
                                     y * shape.z + z, signal, signal_count, current,
                                     grid_level(levels, shape, signal, shape.x - 1, y, z))
                    : grid_level(levels, shape, signal, x - 1, y, z);
  upper[0] = x + 1 == shape.x
                 ? exterior_value(boundaries.x_upper, fixed_values, 1, boundaries.offsets[1],
                                  y * shape.z + z, signal, signal_count, current,
                                  grid_level(levels, shape, signal, 0, y, z))
                 : grid_level(levels, shape, signal, x + 1, y, z);
  if (shape.y > 1) {
    lower[1] = y == 0 ? exterior_value(boundaries.y_lower, fixed_values, 2, boundaries.offsets[2],
                                       x * shape.z + z, signal, signal_count, current,
                                       grid_level(levels, shape, signal, x, shape.y - 1, z))
                      : grid_level(levels, shape, signal, x, y - 1, z);
    upper[1] = y + 1 == shape.y
                   ? exterior_value(boundaries.y_upper, fixed_values, 3, boundaries.offsets[3],
                                    x * shape.z + z, signal, signal_count, current,
                                    grid_level(levels, shape, signal, x, 0, z))
                   : grid_level(levels, shape, signal, x, y + 1, z);
  }
  if (shape.z > 1) {
    lower[2] = z == 0 ? exterior_value(boundaries.z_lower, fixed_values, 4, boundaries.offsets[4],
                                       x * shape.y + y, signal, signal_count, current,
                                       grid_level(levels, shape, signal, x, y, shape.z - 1))
                      : grid_level(levels, shape, signal, x, y, z - 1);
    upper[2] = z + 1 == shape.z
                   ? exterior_value(boundaries.z_upper, fixed_values, 5, boundaries.offsets[5],
                                    x * shape.y + y, signal, signal_count, current,
                                    grid_level(levels, shape, signal, x, y, 0))
                   : grid_level(levels, shape, signal, x, y, z + 1);
  }
  const std::uint32_t dimensions[3]{shape.x, shape.y, shape.z};
  const auto faces = grid_face_state(shape, boundaries, obstacles, x_faces, y_faces, z_faces,
                                     has_velocity_field, advection[signal], x, y, z);
  const bool* closed_lower = faces.closed_lower;
  const bool* closed_upper = faces.closed_upper;
  const float* face_lower = faces.lower;
  const float* face_upper = faces.upper;
  const float grid_spacing[3]{spacing.x, spacing.y, spacing.z};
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
    const auto diffusion_scale = diffusion[signal] * inverse_spacing * inverse_spacing;
    rate += diffusion_scale * (lower[axis] - 2.0F * current + upper[axis]);
    diagonal -= 2.0F * diffusion_scale;
    if (closed_lower[axis]) {
      diagonal += diffusion_scale;
    }
    if (closed_upper[axis]) {
      diagonal += diffusion_scale;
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
    if (boundaries.advection_scheme == 1) {
      const std::uint32_t periodic_kinds[3]{boundaries.x_lower, boundaries.y_lower,
                                            boundaries.z_lower};
      rate -= van_leer_correction(levels, obstacles, shape, periodic_kinds[axis], signal, x, y, z,
                                  axis, current, lower[axis], upper[axis], closed_lower[axis],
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
  rate += reaction_source[index] - reaction_loss[index] * current;
  diagonal -= reaction_loss[index];
  return {.rate = rate, .diagonal = diagonal};
}

__global__ void advance_signal_grid(const float* levels, float* output, const float* diffusion,
                                    const float4* advection, const float* fixed_values,
                                    const float* reaction_source, const float* reaction_loss,
                                    const std::uint8_t* obstacles, const float* x_faces,
                                    const float* y_faces, const float* z_faces,
                                    std::uint32_t has_velocity_field, std::uint32_t* error,
                                    SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape,
                                    float4 spacing, float dt, std::uint32_t signal_count,
                                    SignalFluidGpu fluid, std::uint32_t crank_nicolson) {
  const auto entry = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (entry >= signal_count * fluid.count) {
    return;
  }
  const auto index = fluid_level(fluid, shape.sites, entry);

  const auto transport =
      transport_point(levels, diffusion, advection, fixed_values, reaction_source, reaction_loss,
                      obstacles, x_faces, y_faces, z_faces, has_velocity_field, boundaries, shape,
                      spacing, signal_count, index);
  const auto scale = crank_nicolson == 0 ? dt : (crank_nicolson == 1 ? 0.5F * dt : 0.0F);
  const auto candidate = levels[index] + scale * transport.rate;
  output[index] = candidate;
  // Under the van Leer scheme an explicit level may fall below zero by
  // rounding; the host judges those when it takes the step's levels.
  if (!isfinite(candidate) ||
      (!crank_nicolson && boundaries.advection_scheme == 0 && candidate < 0.0F)) {
    atomicOr(error, 1U);
  }
}

__global__ void signal_square_terms(const float* input, float* terms, std::uint32_t signal_count,
                                    std::uint32_t grid_sites, SignalFluidGpu fluid) {
  const auto entry = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (entry < signal_count * fluid.count) {
    const auto value = input[fluid_level(fluid, grid_sites, entry)];
    terms[entry] = value * value;
  }
}

__device__ void signal_crank_nicolson_jacobi_at(
    const float* current, float* output, const float* right_hand_side, const float* diffusion,
    const float4* advection, const float* fixed_values, const float* reaction_source,
    const float* reaction_loss, const std::uint8_t* obstacles, const float* x_faces,
    const float* y_faces, const float* z_faces, std::uint32_t has_velocity_field,
    std::uint32_t* error, SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape,
    float4 spacing, float half_dt, std::uint32_t signal_count, SignalFluidGpu fluid,
    std::uint32_t entry) {
  const auto index = fluid_level(fluid, shape.sites, entry);
  const auto transport =
      transport_point(current, diffusion, advection, fixed_values, reaction_source, reaction_loss,
                      obstacles, x_faces, y_faces, z_faces, has_velocity_field, boundaries, shape,
                      spacing, signal_count, index);
  const auto remainder = transport.rate - transport.diagonal * current[index];
  const auto update =
      (right_hand_side[index] + half_dt * remainder) / (1.0F - half_dt * transport.diagonal);
  const auto relaxation = boundaries.advection_scheme == 1 ? shared::van_leer_relaxation : 1.0F;
  const auto candidate = current[index] + relaxation * (update - current[index]);
  output[index] = candidate;
  if (!isfinite(candidate)) {
    atomicOr(error, 1U);
  }
}

__global__ void signal_crank_nicolson_jacobi(
    const float* current, float* output, const float* right_hand_side, const float* diffusion,
    const float4* advection, const float* fixed_values, const float* reaction_source,
    const float* reaction_loss, const std::uint8_t* obstacles, const float* x_faces,
    const float* y_faces, const float* z_faces, std::uint32_t has_velocity_field,
    std::uint32_t* error, SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape,
    float4 spacing, float half_dt, std::uint32_t signal_count, SignalFluidGpu fluid,
    const std::uint32_t* gate) {
  const auto entry = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (entry >= signal_count * fluid.count || (gate != nullptr && *gate != 0U)) {
    return;
  }
  signal_crank_nicolson_jacobi_at(current, output, right_hand_side, diffusion, advection,
                                  fixed_values, reaction_source, reaction_loss, obstacles, x_faces,
                                  y_faces, z_faces, has_velocity_field, error, boundaries, shape,
                                  spacing, half_dt, signal_count, fluid, entry);
}

__device__ void signal_crank_nicolson_residual_terms_at(
    const float* current, const float* right_hand_side, float* terms, const float* diffusion,
    const float4* advection, const float* fixed_values, const float* reaction_source,
    const float* reaction_loss, const std::uint8_t* obstacles, const float* x_faces,
    const float* y_faces, const float* z_faces, std::uint32_t has_velocity_field,
    SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape, float4 spacing, float half_dt,
    std::uint32_t signal_count, SignalFluidGpu fluid, std::uint32_t entry) {
  const auto index = fluid_level(fluid, shape.sites, entry);
  const auto transport =
      transport_point(current, diffusion, advection, fixed_values, reaction_source, reaction_loss,
                      obstacles, x_faces, y_faces, z_faces, has_velocity_field, boundaries, shape,
                      spacing, signal_count, index);
  const auto residual = right_hand_side[index] - current[index] + half_dt * transport.rate;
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

__global__ void signal_crank_nicolson_residual_terms(
    const float* current, const float* right_hand_side, float* terms, const float* diffusion,
    const float4* advection, const float* fixed_values, const float* reaction_source,
    const float* reaction_loss, const std::uint8_t* obstacles, const float* x_faces,
    const float* y_faces, const float* z_faces, std::uint32_t has_velocity_field,
    SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape, float4 spacing, float half_dt,
    std::uint32_t signal_count, SignalFluidGpu fluid, const std::uint32_t* gate) {
  if (gate && *gate) return;
  __shared__ float tile[signal_tile];
  const unsigned base = blockIdx.x * signal_tile;
  const unsigned size = min(signal_count * fluid.count - base, signal_tile);
  if (threadIdx.x < size) {
    signal_crank_nicolson_residual_terms_at(
        current, right_hand_side, tile + threadIdx.x, diffusion, advection, fixed_values,
        reaction_source, reaction_loss, obstacles, x_faces, y_faces, z_faces, has_velocity_field,
        boundaries, shape, spacing, half_dt, signal_count, fluid, base + threadIdx.x);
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

// Mirror solve_signal_jacobi, including the float rounding before the
// relative term is added. Gate every sweep when no iteration is required.
__global__ void signal_start(const float* sums, const std::uint32_t* error,
                             SignalSweepStateGpu* state, std::uint32_t levels, float operator_scale,
                             float absolute, float relative) {
  const auto initial = __fsqrt_rn(__fdiv_rn(sums[0], float(levels)));
  const auto rhs = __fsqrt_rn(__fdiv_rn(sums[1], float(levels)));
  const auto floor = __fmul_rn(__fmul_rn(FLT_EPSILON, rhs), operator_scale);
  const auto threshold =
      __fadd_rn(absolute < floor ? floor : absolute, __fmul_rn(relative, initial));
  *state = {};
  state->initial_error = *error;
  state->initial_rms = initial;
  state->rhs_rms = rhs;
  state->threshold = threshold;
  state->done = *error || !isfinite(initial) || !isfinite(threshold) || initial <= threshold;
}

__global__ void signal_grouped(const float* current, float* first, float* second,
                               const float* right_hand_side, const float* diffusion,
                               const float4* advection, const float* fixed_values,
                               const float* reaction_source, const float* reaction_loss,
                               const std::uint8_t* obstacles, const float* x_faces,
                               const float* y_faces, const float* z_faces,
                               std::uint32_t has_velocity_field, std::uint32_t* error,
                               SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape,
                               float4 spacing, float half_dt, std::uint32_t signal_count,
                               SignalFluidGpu fluid, SignalSweepStateGpu* state,
                               std::uint32_t level_count, std::uint32_t sweeps) {
  extern __shared__ float terms[];
  if (__syncthreads_or(state->done)) return;
  const auto count = signal_count * fluid.count;
  for (unsigned sweep = 0; sweep < sweeps; ++sweep) {
    auto* output = sweep % 2 ? second : first;
    for (auto entry = threadIdx.x; entry < count; entry += blockDim.x) {
      signal_crank_nicolson_jacobi_at(
          current, output, right_hand_side, diffusion, advection, fixed_values, reaction_source,
          reaction_loss, obstacles, x_faces, y_faces, z_faces, has_velocity_field, error,
          boundaries, shape, spacing, half_dt, signal_count, fluid, entry);
    }
    __syncthreads();
    for (auto entry = threadIdx.x; entry < count; entry += blockDim.x) {
      signal_crank_nicolson_residual_terms_at(
          output, right_hand_side, terms + entry, diffusion, advection, fixed_values,
          reaction_source, reaction_loss, obstacles, x_faces, y_faces, z_faces, has_velocity_field,
          boundaries, shape, spacing, half_dt, signal_count, fluid, entry);
    }
    reduce_group(terms, count);
    finish_signal_sweep_check(terms, error, state, state->threshold, level_count, count);
    __syncthreads();
    if (state->done) return;
    current = output;
  }
}

constexpr std::uint32_t threads_per_block = signal_tile;

// How many blocks give every fluid level of every signal a thread.
std::uint32_t fluid_blocks(std::uint32_t signal_count, SignalFluidGpu fluid) {
  const auto entries = signal_count * fluid.count;
  return entries == 0 ? 0 : ((entries - 1) / threads_per_block) + 1;
}

}  // namespace

void launch_advance_signal_grid(
    const float* levels, float* output, const float* diffusion, const float4* advection,
    const float* fixed_values, const float* reaction_source, const float* reaction_loss,
    const std::uint8_t* obstacles, const float* x_faces, const float* y_faces, const float* z_faces,
    std::uint32_t has_velocity_field, std::uint32_t* error, SignalGridBoundariesGpu boundaries,
    SignalGridShapeGpu shape, float4 spacing, float dt, std::uint32_t signal_count,
    SignalFluidGpu fluid, std::uint32_t crank_nicolson, cudaStream_t stream) {
  const auto block_count = fluid_blocks(signal_count, fluid);
  if (block_count == 0) {
    return;
  }
  advance_signal_grid<<<block_count, threads_per_block, 0, stream>>>(
      levels, output, diffusion, advection, fixed_values, reaction_source, reaction_loss, obstacles,
      x_faces, y_faces, z_faces, has_velocity_field, error, boundaries, shape, spacing, dt,
      signal_count, fluid, crank_nicolson);
}

void launch_signal_square_terms(const float* input, float* terms, std::uint32_t signal_count,
                                std::uint32_t grid_sites, SignalFluidGpu fluid,
                                cudaStream_t stream) {
  const auto block_count = fluid_blocks(signal_count, fluid);
  if (block_count == 0) {
    return;
  }
  signal_square_terms<<<block_count, threads_per_block, 0, stream>>>(input, terms, signal_count,
                                                                     grid_sites, fluid);
}

void launch_signal_crank_nicolson_jacobi(
    const float* current, float* output, const float* right_hand_side, const float* diffusion,
    const float4* advection, const float* fixed_values, const float* reaction_source,
    const float* reaction_loss, const std::uint8_t* obstacles, const float* x_faces,
    const float* y_faces, const float* z_faces, std::uint32_t has_velocity_field,
    std::uint32_t* error, SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape,
    float4 spacing, float half_dt, std::uint32_t signal_count, SignalFluidGpu fluid,
    cudaStream_t stream, const std::uint32_t* gate) {
  const auto block_count = fluid_blocks(signal_count, fluid);
  if (block_count == 0) {
    return;
  }
  signal_crank_nicolson_jacobi<<<block_count, threads_per_block, 0, stream>>>(
      current, output, right_hand_side, diffusion, advection, fixed_values, reaction_source,
      reaction_loss, obstacles, x_faces, y_faces, z_faces, has_velocity_field, error, boundaries,
      shape, spacing, half_dt, signal_count, fluid, gate);
}

void launch_signal_crank_nicolson_residual_terms(
    const float* current, const float* right_hand_side, float* terms, const float* diffusion,
    const float4* advection, const float* fixed_values, const float* reaction_source,
    const float* reaction_loss, const std::uint8_t* obstacles, const float* x_faces,
    const float* y_faces, const float* z_faces, std::uint32_t has_velocity_field,
    SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape, float4 spacing, float half_dt,
    std::uint32_t signal_count, SignalFluidGpu fluid, cudaStream_t stream,
    const std::uint32_t* gate) {
  const auto block_count = fluid_blocks(signal_count, fluid);
  if (block_count == 0) {
    return;
  }
  signal_crank_nicolson_residual_terms<<<block_count, threads_per_block, 0, stream>>>(
      current, right_hand_side, terms, diffusion, advection, fixed_values, reaction_source,
      reaction_loss, obstacles, x_faces, y_faces, z_faces, has_velocity_field, boundaries, shape,
      spacing, half_dt, signal_count, fluid, gate);
}

void launch_signal_start(const float* sums, const std::uint32_t* error, SignalSweepStateGpu* state,
                         std::uint32_t levels, float operator_scale, float absolute, float relative,
                         cudaStream_t stream) {
  signal_start<<<1, 1, 0, stream>>>(sums, error, state, levels, operator_scale, absolute, relative);
}

void launch_signal_grouped(const float* current, float* first, float* second,
                           const float* right_hand_side, const float* diffusion,
                           const float4* advection, const float* fixed_values,
                           const float* reaction_source, const float* reaction_loss,
                           const std::uint8_t* obstacles, const float* x_faces,
                           const float* y_faces, const float* z_faces,
                           std::uint32_t has_velocity_field, std::uint32_t* error,
                           SignalGridBoundariesGpu boundaries, SignalGridShapeGpu shape,
                           float4 spacing, float half_dt, std::uint32_t signal_count,
                           SignalFluidGpu fluid, SignalSweepStateGpu* state,
                           std::uint32_t level_count, std::uint32_t sweeps, cudaStream_t stream) {
  signal_grouped<<<1, threads_per_block, signal_count * fluid.count * sizeof(float), stream>>>(
      current, first, second, right_hand_side, diffusion, advection, fixed_values, reaction_source,
      reaction_loss, obstacles, x_faces, y_faces, z_faces, has_velocity_field, error, boundaries,
      shape, spacing, half_dt, signal_count, fluid, state, level_count, sweeps);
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

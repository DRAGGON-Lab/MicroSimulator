#pragma once

#include <cuda_runtime_api.h>

#include <cstdint>

#include "core/shared_constants.hpp"

namespace microsimulator::cuda {

struct SignalGridShapeGpu {
  std::uint32_t x;
  std::uint32_t y;
  std::uint32_t z;
  std::uint32_t sites;
};

struct SignalGridBoundariesGpu {
  std::uint32_t x_lower;
  std::uint32_t x_upper;
  std::uint32_t y_lower;
  std::uint32_t y_upper;
  std::uint32_t z_lower;
  std::uint32_t z_upper;
  // Where each face's own block of fixed values begins, in GridFace order;
  // zero for a face that carries the same values everywhere.
  std::uint32_t offsets[6];
  // The grid's advection scheme, as SignalAdvectionKind numbers it.
  std::uint32_t advection_scheme;
};

// Grid geometry and transport helpers shared by the signal and coupled-rate
// kernels. Whole-program compilation gives each translation unit its own copy,
// so a device-inline definition in this header needs no device linking.

__device__ inline std::uint32_t site_index(SignalGridShapeGpu shape, std::uint32_t x,
                                           std::uint32_t y, std::uint32_t z) {
  return x * shape.y * shape.z + y * shape.z + z;
}

// The fluid sites of a grid: the indices of the sites that are not obstacles,
// in ascending order. Transport threads number the fluid sites of each signal
// in turn, so obstacle sites cost nothing and keep the zero they hold.
struct SignalFluidGpu {
  const std::uint32_t* sites;
  std::uint32_t count;
};

// The implicit operator of a grid's step: everything transport reads besides
// the change of the levels that the step solves for.
struct SignalOperatorGpu {
  // The levels the step starts from.
  const float* levels;
  const float* diffusion;
  // The share of the diffusivity each site keeps, or null where all of it.
  const float* diffusion_share;
  const float* fixed_values;
  const float* reaction_source;
  const float* reaction_loss;
  const std::uint8_t* obstacles;
  const float* x_faces;
  const float* y_faces;
  const float* z_faces;
  SignalFluidGpu fluid;
  SignalGridBoundariesGpu boundaries;
  SignalGridShapeGpu shape;
  float4 spacing;
  float dt;
  std::uint32_t has_velocity_field;
  std::uint32_t signal_count;

  // The fluid levels of every signal.
  __host__ __device__ std::uint32_t level_count() const {
    return signal_count * fluid.count;
  }
};

// The level a transport thread works on.
__device__ inline std::uint32_t fluid_level(SignalFluidGpu fluid, std::uint32_t grid_sites,
                                            std::uint32_t entry) {
  const auto signal = entry / fluid.count;
  return signal * grid_sites + fluid.sites[entry - signal * fluid.count];
}

__device__ inline float grid_level(const float* levels, SignalGridShapeGpu shape,
                                   std::uint32_t signal, std::uint32_t x, std::uint32_t y,
                                   std::uint32_t z) {
  return levels[signal * shape.sites + site_index(shape, x, y, z)];
}

// The exterior stencil value beyond a boundary site: what the reservoir there
// holds or, unless `whole`, its change over a step, which is none. `plane`
// indexes the site on its face, with the first in-plane axis varying slowest.
__device__ inline float exterior_value(std::uint32_t kind, const float* fixed_values, bool whole,
                                       std::uint32_t face, std::uint32_t offset,
                                       std::uint32_t plane, std::uint32_t signal,
                                       std::uint32_t signal_count, float current) {
  if (kind == 0) {
    return current;
  }
  if (!whole) {
    return 0.0F;
  }
  if (offset == 0) {
    return fixed_values[face * signal_count + signal];
  }
  return fixed_values[offset + plane * signal_count + signal];
}

// What the van Leer scheme adds to the upwind site's concentration at a face:
// half the limited slope, 0.5 * psi(r) * ahead with r = behind / ahead and
// psi(r) = (r + |r|) / (1 + |r|), where `behind` is the upwind site's level
// less that of the site beyond it, and `ahead` the downwind site's less the
// upwind site's. It is zero at an extremum, where the two disagree in sign.
__device__ inline float van_leer_increment(float behind, float ahead) {
  return behind * ahead > 0.0F ? behind * ahead / (behind + ahead) : 0.0F;
}

// The difference of two levels once `change` is added to `levels`, from
// differences, so that its rounding does not grow with the levels.
__device__ inline float changed_difference(const float* levels, const float* change,
                                           std::uint32_t of, std::uint32_t from) {
  return (levels[of] - levels[from]) + (change[of] - change[from]);
}

// The limited corrections to the advective fluxes through a site's two faces
// on one axis, as the upper face's less the lower face's, once `change` is
// added to `levels`. A face takes a correction only when its upwind site, its
// downwind site and the site two upwind are all fluid sites of the grid joined
// by open faces; otherwise it keeps the upwind flux. `index` is the site's
// level and `site` its place in the grid, `along` its coordinate on the axis,
// which has `count` sites `stride` apart.
__device__ inline float van_leer_correction(const float* levels, const float* change,
                                            const std::uint8_t* obstacles, std::uint32_t index,
                                            std::uint32_t site, std::uint32_t along,
                                            std::uint32_t count, std::uint32_t stride,
                                            bool closed_lower, bool closed_upper,
                                            float lower_velocity, float upper_velocity) {
  const bool lower_site = !closed_lower && along > 0;
  const bool upper_site = !closed_upper && along + 1 < count;
  const auto below = lower_site ? changed_difference(levels, change, index, index - stride) : 0.0F;
  const auto above = upper_site ? changed_difference(levels, change, index + stride, index) : 0.0F;
  float lower_correction = 0.0F;
  float upper_correction = 0.0F;
  if (lower_site) {
    if (lower_velocity >= 0.0F) {
      if (along >= 2 && obstacles[site - 2 * stride] == 0) {
        const auto beyond = changed_difference(levels, change, index - stride, index - 2 * stride);
        lower_correction = lower_velocity * van_leer_increment(beyond, below);
      }
    } else if (upper_site) {
      lower_correction = lower_velocity * van_leer_increment(-above, -below);
    }
  }
  if (upper_site) {
    if (upper_velocity >= 0.0F) {
      if (lower_site) {
        upper_correction = upper_velocity * van_leer_increment(below, above);
      }
    } else if (along + 2 < count && obstacles[site + 2 * stride] == 0) {
      const auto beyond = changed_difference(levels, change, index + 2 * stride, index + stride);
      upper_correction = upper_velocity * van_leer_increment(-beyond, -above);
    }
  }
  return upper_correction - lower_correction;
}

// Whether each of a site's six faces is closed to transport, and the velocity
// it carries. A face is closed by a no-flux boundary or by a solid neighbour.
struct GridFaceState {
  bool closed_lower[3];
  bool closed_upper[3];
  float lower[3];
  float upper[3];
};

__device__ inline GridFaceState grid_face_state(SignalGridShapeGpu shape,
                                                SignalGridBoundariesGpu boundaries,
                                                const std::uint8_t* obstacles, const float* x_faces,
                                                const float* y_faces, const float* z_faces,
                                                std::uint32_t has_velocity_field, std::uint32_t x,
                                                std::uint32_t y, std::uint32_t z) {
  GridFaceState faces{};
  faces.closed_lower[0] =
      x == 0 ? boundaries.x_lower == 0 : obstacles[site_index(shape, x - 1, y, z)] != 0;
  faces.closed_upper[0] =
      x + 1 == shape.x ? boundaries.x_upper == 0 : obstacles[site_index(shape, x + 1, y, z)] != 0;
  faces.closed_lower[1] =
      y == 0 ? boundaries.y_lower == 0 : obstacles[site_index(shape, x, y - 1, z)] != 0;
  faces.closed_upper[1] =
      y + 1 == shape.y ? boundaries.y_upper == 0 : obstacles[site_index(shape, x, y + 1, z)] != 0;
  faces.closed_lower[2] =
      z == 0 ? boundaries.z_lower == 0 : obstacles[site_index(shape, x, y, z - 1)] != 0;
  faces.closed_upper[2] =
      z + 1 == shape.z ? boundaries.z_upper == 0 : obstacles[site_index(shape, x, y, z + 1)] != 0;
  if (has_velocity_field != 0) {
    faces.lower[0] = x_faces[x * shape.y * shape.z + y * shape.z + z];
    faces.upper[0] = x_faces[(x + 1) * shape.y * shape.z + y * shape.z + z];
    faces.lower[1] = y_faces[x * (shape.y + 1) * shape.z + y * shape.z + z];
    faces.upper[1] = y_faces[x * (shape.y + 1) * shape.z + (y + 1) * shape.z + z];
    faces.lower[2] = z_faces[x * shape.y * (shape.z + 1) + y * (shape.z + 1) + z];
    faces.upper[2] = z_faces[x * shape.y * (shape.z + 1) + y * (shape.z + 1) + z + 1];
  }
  return faces;
}

// Writes the squares of a field's fluid levels, one term per fluid level.
void launch_signal_square_terms(const float* input, float* terms, const SignalOperatorGpu& grid,
                                cudaStream_t stream);
// Adds to `change`, which holds what the cells add over the step, what upwind
// transport and the reaction do to the grid's levels over it. The sum is the
// right-hand side of the implicit step for the change of the levels.
void launch_begin_signal_change(float* change, const SignalOperatorGpu& grid, cudaStream_t stream);
// Writes the grid's levels with `change` added, at its fluid levels.
void launch_add_signal_change(const float* change, float* output, const SignalOperatorGpu& grid,
                              cudaStream_t stream);
void launch_signal_implicit_jacobi(const float* current, float* output,
                                   const float* right_hand_side, const SignalOperatorGpu& grid,
                                   std::uint32_t* error, cudaStream_t stream,
                                   const std::uint32_t* gate = nullptr);
// Writes one sum of squared residuals per tile of fluid levels.
void launch_signal_implicit_residual_terms(const float* current, const float* right_hand_side,
                                           float* terms, const SignalOperatorGpu& grid,
                                           cudaStream_t stream,
                                           const std::uint32_t* gate = nullptr);

inline constexpr std::uint32_t signal_tile = 256;
// With graph replay, multi-block sweeps won from 1,792 active levels.
inline constexpr std::uint32_t signal_group_limit = 7 * signal_tile - 1;
inline std::uint32_t signal_tiles(std::uint32_t count) {
  return count == 0 ? 0 : 1 + (count - 1) / signal_tile;
}
void launch_reduce_sum_pairs(const float* input, float* output, std::uint32_t element_count,
                             cudaStream_t stream, const std::uint32_t* gate = nullptr);

// Progress of a batch of implicit signal sweeps on the device. Sweeps after
// the one that finishes the solve do nothing.
struct SignalSweepStateGpu {
  std::uint32_t done;
  std::uint32_t iterations;
  float residual_rms;
  std::uint32_t invalid;
  float threshold;
};

void launch_signal_grouped(const float* current, float* first, float* second,
                           const float* right_hand_side, const SignalOperatorGpu& grid,
                           std::uint32_t* error, SignalSweepStateGpu* state, float threshold,
                           std::uint32_t level_count, std::uint32_t sweeps, cudaStream_t stream);

// Reduce up to signal_tile remaining partial sums and finish the
// batch when its residual RMS is within `threshold`, is not finite, or the
// sweep was invalid. A Jacobi kernel, residual kernel, or reduction given
// `&state->done` as its gate does nothing once the batch is finished.
void launch_signal_sweep_check(const float* reduction, unsigned partial_count,
                               const std::uint32_t* error, SignalSweepStateGpu* state,
                               std::uint32_t level_count, std::uint32_t fluid_level_count,
                               cudaStream_t stream);

}  // namespace microsimulator::cuda

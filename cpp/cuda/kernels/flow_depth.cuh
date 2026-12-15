#pragma once

#include <cuda_runtime_api.h>

#include <cstdint>

#include "flow.cuh"

namespace microsimulator::cuda {

// Block partials one thread adds when a dot product is folded.
inline constexpr std::uint32_t depth_fold_width = 64;

// Small systems can iterate in one block without launching the individual
// PCG stages. Larger systems distribute those stages over the device.
inline constexpr std::uint32_t depth_group_sites = 512;

// Above this limit the reference reduction adds an extra fold.
inline constexpr unsigned depth_cooperative_sites = 2 * depth_fold_width * flow_reduction_width;
inline constexpr unsigned depth_cooperative_threads = 128;
inline constexpr int depth_cooperative_blocks(unsigned count) {
  return static_cast<int>((count - 1) / (2 * depth_cooperative_threads) + 1);
}

// Where the depth-averaged kernels keep a solve's scalars and counters, so
// that a batch of iterations runs without the host.
enum DepthScalar : std::uint32_t {
  depth_rho = 0,
  depth_curvature = 1,
  depth_residual_squared = 2,
  depth_next_rho = 3,
  depth_alpha = 4,
  depth_beta = 5,
  depth_threshold = 6,
  depth_rhs_squared = 7,
  depth_scalar_count = 8,
};
enum DepthCounter : std::uint32_t {
  depth_iterations = 0,
  depth_stopped = 1,
  depth_converged = 2,
  depth_failure = 3,
  depth_validation = 4,
  depth_counter_count = 5,
};

// The inverse square spacing along each axis.
struct DepthFlowScales {
  double inverse_square[3];
};

// The operator over the active sites of a depth-averaged system. Each has six
// neighbors, lower then upper along x, y and z, named by their place among
// the active sites, with the conductance to each.
void launch_depth_flow_operator_double(const double* input, const std::uint32_t* neighbors,
                                       const float* conductance, const float* boundary_conductance,
                                       double* output, DepthFlowScales scales, std::uint32_t count,
                                       cudaStream_t stream);
// Writes the pressures of the active sites to their sites of the grid.
void launch_depth_flow_scatter(const double* active, const std::uint32_t* sites, double* pressure,
                               std::uint32_t count, cudaStream_t stream);
void launch_depth_flow_velocity_double(const double* pressure, const float* mobility,
                                       const float* face_conductance, const float* face_pressure,
                                       float* velocity, const FlowGridParameters& grid,
                                       cudaStream_t stream);
void launch_depth_flow_pcg_initialize(const double* right_hand_side, const float* diagonal,
                                      double* solution, double* residual, double* preconditioned,
                                      double* direction, std::uint32_t count,
                                      const unsigned* validation, unsigned* counters,
                                      cudaStream_t stream);
// Adds the block partials of a dot product, in groups and then together, and
// keeps the sum among the solve's scalars at `place`. `folded` holds one value
// for every `depth_fold_width` partials.
void launch_depth_flow_sum(const double* partials, double* folded, double* scalars,
                           std::uint32_t partial_count, std::uint32_t place, cudaStream_t stream);
void launch_depth_flow_dot_partial(const double* left, const double* right, double* partials,
                                   std::uint32_t count, cudaStream_t stream);

cudaError_t depth_cooperative_capacity(int& capacity);

cudaError_t launch_depth_cooperative(double* solution, double* residual, double* direction,
                                     const float* diagonal, const unsigned* neighbors,
                                     const float* conductance, const float* boundary,
                                     double* scalars, unsigned* counters, DepthFlowScales scales,
                                     unsigned count, unsigned iterations, double2* partials,
                                     float tolerance, cudaStream_t stream);

void launch_depth_flow_pcg_batch(double* solution, double* residual, double* preconditioned,
                                 double* direction, double* transformed, const float* diagonal,
                                 const std::uint32_t* neighbors, const float* conductance,
                                 const float* boundary_conductance, double* scalars,
                                 std::uint32_t* counters, DepthFlowScales scales,
                                 std::uint32_t count, std::uint32_t iterations, double2* partials,
                                 cudaStream_t stream);

// Iterates in one block from the state left by initialization or a previous
// batch. Uses the same ordered reductions and stop counters as the grid solve.
void launch_depth_flow_pcg_group(double* solution, double* residual, double* preconditioned,
                                 double* direction, double* transformed, const float* diagonal,
                                 const std::uint32_t* neighbors, const float* conductance,
                                 const float* boundary_conductance, double* scalars,
                                 std::uint32_t* counters, DepthFlowScales scales,
                                 std::uint32_t count, float tolerance, std::uint32_t iterations,
                                 cudaStream_t stream);

// Per-refresh arrays for an axis solve. The base conductance and active
// site indices describe the grid before cell drag is applied.
struct DepthAssembly {
  unsigned nx, ny, nz, bottom, axis, active;
  float dx, dy, viscosity;
  double force_scale;
  const float *channels, *base, *heights;
  const unsigned *layers, *sites;
  float4* loads;
  unsigned* masks;
  float2* force;
  float *mobility, *diagonal, *boundary, *weights, *face_conductance, *face_pressure, *flux;
  double *rhs, *correction;
  unsigned* invalid;
};

enum DepthValidation : unsigned { depth_invalid_operator = 1, depth_no_support = 2 };
void launch_depth_assembly(DepthAssembly data, const unsigned* status, std::size_t cells,
                           cudaStream_t stream);

struct DepthLift {
  unsigned nx, ny, nz, horizontal, total, bottom, axis;
  float dx, dy, dz, requested;
  const unsigned* layers;
  const float* heights;
  const float* mobility;
  double* pressure;
  const double* correction;
  const float4* loads{};
  const unsigned* masks{};
};

struct DepthForce {
  unsigned site;
  float drag;
  float source[3];
};

struct DepthScale {
  unsigned diagonal_bits, invalid;
  double received[3];
  unsigned count, peak_bits;
  float mean, factor;
};

void launch_depth_summary(DepthLift grid, const float* field, float diffusion,
                          const DepthForce* forces, unsigned count, float* boundaries,
                          DepthScale* result, cudaStream_t stream);

void launch_depth_lift(DepthLift grid, const float* pressure, const float* correction,
                       const float* body, float2* faces, DepthScale* scale, float* output,
                       cudaStream_t stream);

}  // namespace microsimulator::cuda

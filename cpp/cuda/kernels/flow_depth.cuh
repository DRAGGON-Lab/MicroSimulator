#pragma once

#include <cuda_runtime_api.h>

#include <cstdint>

#include "flow.cuh"

namespace microsimulator::cuda {

// Block partials one thread adds when a dot product is folded.
inline constexpr std::uint32_t depth_fold_width = 64;

// Where the depth-averaged kernels keep a solve's scalars and counters, so
// that a batch of iterations runs without the host.
enum DepthScalar : std::uint32_t {
  depth_rho = 0,
  depth_curvature = 1,
  depth_residual_squared = 2,
  depth_next_rho = 3,
  depth_alpha = 4,
  depth_beta = 5,
  depth_scalar_count = 6,
};
enum DepthCounter : std::uint32_t {
  depth_iterations = 0,
  depth_stopped = 1,
  depth_converged = 2,
  depth_failure = 3,
  depth_counter_count = 4,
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
                                      double* direction, std::uint32_t count, cudaStream_t stream);
// solution += alpha direction and residual -= alpha transformed, with alpha
// read from the solve's scalars.
void launch_depth_flow_pcg_update(double* solution, double* residual, const double* direction,
                                  const double* transformed, const double* scalars,
                                  std::uint32_t count, cudaStream_t stream);
void launch_depth_flow_pcg_precondition(const double* residual, const float* diagonal,
                                        double* preconditioned, std::uint32_t count,
                                        cudaStream_t stream);
// direction = preconditioned + beta direction, with beta read from the solve's
// scalars.
void launch_depth_flow_pcg_direction(const double* preconditioned, double* direction,
                                     const double* scalars, std::uint32_t count,
                                     cudaStream_t stream);
// Adds the block partials of a dot product, in groups and then together, and
// keeps the sum among the solve's scalars at `place`. `folded` holds one value
// for every `depth_fold_width` partials.
void launch_depth_flow_sum(const double* partials, double* folded, double* scalars,
                           std::uint32_t partial_count, std::uint32_t place, cudaStream_t stream);
// Begins an iteration: the step length from the curvature. A solve that has
// stopped takes a step of no length, which changes nothing.
void launch_depth_flow_step_length(double* scalars, std::uint32_t* counters, cudaStream_t stream);
// Ends an iteration: stops the solve if its residual meets the threshold, and
// otherwise leaves the weight of the next direction.
void launch_depth_flow_step_weight(double* scalars, std::uint32_t* counters, double threshold,
                                   cudaStream_t stream);
void launch_depth_flow_dot_partial(const double* left, const double* right, double* partials,
                                   std::uint32_t count, cudaStream_t stream);

}  // namespace microsimulator::cuda

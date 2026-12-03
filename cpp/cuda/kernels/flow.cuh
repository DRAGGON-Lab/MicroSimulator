#pragma once

#include <cuda_runtime_api.h>

#include <cstdint>

#include "core/shared_constants.hpp"

namespace microsimulator::cuda {

struct alignas(16) FlowGridParameters {
  std::uint32_t dimensions[4];
  float spacing[4];
  float inverse_spacing_squared[4];
  std::uint32_t face_offsets[4];
  std::uint32_t face_counts[4];
  std::uint32_t site_count;
  std::uint32_t total_face_count;
  std::uint32_t padding0;
  std::uint32_t padding1;
};

static_assert(sizeof(FlowGridParameters) == 96);

// One level of a hierarchy that preconditions a seven-point operator of a
// resolved block system: its lattice, which axes the next level halves and
// the shift of an index before it is halved, and that level's lattice.
struct alignas(16) PressureLevelParameters {
  std::uint32_t dimensions[4];
  std::uint32_t halved[4];
  std::uint32_t shift[4];
  std::uint32_t coarse_dimensions[4];
  std::uint32_t site_count;
  float weight;
  std::uint32_t padding0;
  std::uint32_t padding1;
};

static_assert(sizeof(PressureLevelParameters) == 80);

using shared::flow_reduction_width;

// Where a conjugate-gradient solve of a resolved block system keeps its
// scalars and counters, so that its iterations run without the host.
enum FlowScalar : std::uint32_t {
  flow_rho = 0,
  flow_curvature = 1,
  flow_residual_squared = 2,
  flow_next_rho = 3,
  flow_alpha = 4,
  flow_beta = 5,
  flow_threshold = 6,
  flow_scalar_count = 8,
};
enum FlowCounter : std::uint32_t {
  flow_iterations = 0,
  flow_stopped = 1,
  flow_converged = 2,
  flow_failure = 3,
  flow_counter_count = 4,
};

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
void launch_resolved_flow_momentum(const float* input, const std::uint8_t* active,
                                   const std::uint8_t* exists, const float* face_drag,
                                   float* output, const FlowGridParameters& grid,
                                   cudaStream_t stream);
void launch_resolved_flow_gradient(const float* pressure, const std::uint8_t* fluid,
                                   const std::uint8_t* active, float* gradient,
                                   const FlowGridParameters& grid, cudaStream_t stream);
// The divergence of what the faces carry: each face's velocity times its
// weight.
void launch_resolved_flow_divergence(const float* velocity, const float* weight,
                                     const std::uint8_t* fluid, float* divergence,
                                     const FlowGridParameters& grid, cudaStream_t stream);
// The divergence of the flux of momentum, div(u u), at every face that
// carries flow.
void launch_resolved_flow_convection(const float* velocity, const std::uint8_t* active,
                                     const std::uint8_t* exists, float* output,
                                     const FlowGridParameters& grid, cudaStream_t stream);
// Which axes are periodic, and so have no exterior walls, and the viscosity.
struct WallShearParameters {
  std::uint32_t periodic[3];
  float viscosity;
};
// The largest shear stress a wall exerts on the fluid of each site. A wall is
// a solid neighbor or an exterior face that carries no flow and is not
// periodic, and it stands half a spacing from the site's center. Where
// `reach` is positive it is the distance of a solid wall from the site's
// center, over which the whole velocity falls to zero.
void launch_resolved_flow_wall_shear(const float* velocity, const std::uint8_t* fluid,
                                     const float* reach, float* shear,
                                     const FlowGridParameters& grid,
                                     const WallShearParameters& parameters, cudaStream_t stream);
// The momentum operator, and with it the block partials of the dot of what
// it is given with what it makes.
void launch_resolved_flow_momentum_dot(const float* input, const std::uint8_t* active,
                                       const std::uint8_t* exists, const float* face_drag,
                                       float* output, float* partials,
                                       const FlowGridParameters& grid, cudaStream_t stream);
// The block operator on a vector that holds the faces and then the sites:
// the momentum operator and the pressure gradient at a face, and the scaled
// divergence at a site.
void launch_resolved_flow_block_operator(const float* input, const std::uint8_t* active,
                                         const std::uint8_t* exists, const float* face_drag,
                                         const float* weight, const std::uint8_t* fluid,
                                         float* output, float continuity_scale,
                                         const FlowGridParameters& grid, cudaStream_t stream);
// Starts a solve from a solution of zero, where the residual is the
// right-hand side, and leaves the block partials of that residual's dot with
// itself.
void launch_flow_pcg_initialize(const float* right_hand_side, float* solution, float* residual,
                                float* partials, std::uint32_t count, cudaStream_t stream);
// Begins a solve from the block partials of r . r and of r . z: the residual
// it is to reach, and a solve of a zero right-hand side stopped before it
// starts.
void launch_flow_pcg_begin(float* scalars, std::uint32_t* counters, float tolerance_squared,
                           const float* residual_partials, const float* weighed_partials,
                           std::uint32_t residual_blocks, std::uint32_t weighed_blocks,
                           cudaStream_t stream);
// Begins an iteration: the curvature from the block partials the operator
// left, and the step length from it. A solve that has stopped takes a step
// of no length, which changes nothing.
void launch_flow_pcg_step_length(float* scalars, std::uint32_t* counters, const float* partials,
                                 std::uint32_t partial_count, cudaStream_t stream);
// x += alpha p and r -= alpha A p, with the step length the solve holds, and
// with them the block partials of the residual's dot with itself.
void launch_flow_pcg_step(float* solution, float* residual, const float* direction,
                          const float* transformed, const float* scalars, float* partials,
                          std::uint32_t count, cudaStream_t stream);
// Ends an iteration from the block partials of r . r and of r . z: the solve
// stops if its residual has reached what it was to reach, and otherwise
// takes the weight of its next direction.
void launch_flow_pcg_step_weight(float* scalars, std::uint32_t* counters,
                                 const float* residual_partials, const float* weighed_partials,
                                 std::uint32_t residual_blocks, std::uint32_t weighed_blocks,
                                 cudaStream_t stream);
// p = z + beta p with the weight the solve holds, unless it has stopped. A
// weight of zero, as a solve begins with, takes z alone.
void launch_flow_pcg_turn(const float* preconditioned, float* direction, const float* scalars,
                          const std::uint32_t* counters, std::uint32_t count, cudaStream_t stream);
// Adds the block partials of a dot product and keeps the sum among a solve's
// scalars at `place`.
void launch_flow_partial_reduce(const float* partials, float* scalars, std::uint32_t partial_count,
                                std::uint32_t place, cudaStream_t stream);
// target -= scalars[place] * source, and with it the block partials of the
// dot of what that leaves with `next`, or with itself where `next` is null.
void launch_flow_vector_project_dot(const float* source, float* target, const float* next,
                                    const float* scalars, float* partials, std::uint32_t place,
                                    std::uint32_t count, cudaStream_t stream);
// scalars[to] = 1 / sqrt(scalars[from]), or zero where that square is too
// small to divide by.
void launch_flow_scalar_inverse_root(float* scalars, std::uint32_t from, std::uint32_t to,
                                     cudaStream_t stream);
// target = scalars[place] * source.
void launch_flow_vector_scale(const float* source, float* target, const float* scalars,
                              std::uint32_t place, std::uint32_t count, cudaStream_t stream);
void launch_flow_pcg_precondition(const float* residual, const float* diagonal,
                                  float* preconditioned, std::uint32_t count, cudaStream_t stream);
void launch_flow_vector_combine(const float* source, float* target, float alpha, float beta,
                                std::uint32_t count, cudaStream_t stream);
void launch_flow_vector_subtract(const float* left, const float* right, float* output,
                                 std::uint32_t count, cudaStream_t stream);
// Sets the coarsest level's correction to its inverse times its right-hand
// side: one thread for each row of the inverse.
void launch_pressure_dense_solve(const float* sought, const float* inverse, float* correction,
                                 std::uint32_t count, cudaStream_t stream);
// output = L input over a level, with L the level's seven-point operator,
// and with it the block partials of the dot of the two.
void launch_pressure_operator_dot(const float* input, float* output, const float* diagonal,
                                  const float* lower, const float* upper, float* partials,
                                  const PressureLevelParameters& level, cudaStream_t stream);
// Two sweeps of damped Jacobi on a level from a correction of zero, into
// `next`.
void launch_pressure_smooth_pair(const float* sought, float* next, const float* diagonal,
                                 const float* lower, const float* upper,
                                 const PressureLevelParameters& level, cudaStream_t stream);
// One sweep of damped Jacobi on a level, from `correction` into `next`.
void launch_pressure_smooth(const float* sought, const float* correction, float* next,
                            const float* diagonal, const float* lower, const float* upper,
                            const PressureLevelParameters& level, cudaStream_t stream);
// One sweep of damped Jacobi on a level, and with it the block partials of
// the dot of the right-hand side with what the sweep leaves.
void launch_pressure_smooth_dot(const float* sought, const float* correction, float* next,
                                const float* diagonal, const float* lower, const float* upper,
                                float* partials, const PressureLevelParameters& level,
                                cudaStream_t stream);
// Adds to a level's correction that of the next level, and takes one sweep
// of damped Jacobi from the sum into `next`.
void launch_pressure_prolong_smooth(const float* sought, const float* correction,
                                    const float* coarse, float* next, const float* diagonal,
                                    const float* lower, const float* upper,
                                    const PressureLevelParameters& level, cudaStream_t stream);
// Sets each site of the next level to the sum of this level's residual over
// the sites the coarse site joins.
void launch_pressure_restrict(const float* sought, const float* correction, const float* diagonal,
                              const float* lower, const float* upper, float* coarse,
                              const PressureLevelParameters& level, cudaStream_t stream);
void launch_flow_dot_partial(const float* left, const float* right, float* partials,
                             std::uint32_t count, cudaStream_t stream);

}  // namespace microsimulator::cuda

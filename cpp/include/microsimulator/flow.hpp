#pragma once

#include <array>
#include <cstdint>
#include <span>
#include <vector>

#include "microsimulator/signals.hpp"

namespace microsimulator {

enum class FlowAxis : std::uint8_t {
  x,
  y,
  z,
};

// What cells exert on the fluid around them, at every site of a grid, over
// the fluid's viscosity. The fluid's momentum balance gains `source` less
// `drag` times its own velocity. Either is empty where there is none.
struct FlowDrag {
  // The drag of the cells at a site on the fluid's velocity there, in
  // inverse length squared: an inverse permeability.
  std::vector<float> drag;
  // The force per volume the cells exert on the fluid besides that, in
  // velocity per length squared.
  std::vector<std::array<float, 3>> source;

  [[nodiscard]] bool empty() const noexcept {
    return drag.empty() && source.empty();
  }
};

struct DepthAveragedFlowParameters {
  float mean_inlet_speed{1.0F};
  FlowAxis axis{FlowAxis::y};
  // The fluid's dynamic viscosity, in pN·T/µm² for model time T. With lengths
  // in µm, the pressures of a solve are then in Pa.
  float viscosity{1.0F};
  float relative_tolerance{1.0e-6F};
  std::uint32_t max_iterations{50'000};
  // What the device's cells exert on its fluid.
  FlowDrag cells{};

  void validate() const;
};

struct DepthAveragedFlowReport {
  std::uint32_t iterations{0};
  float relative_residual{0.0F};
  float mean_inlet_speed{0.0F};
  float max_speed{0.0F};
};

struct DepthAveragedFlowResult {
  SignalGridVelocityField field;
  // The pressure at every site of the grid, in Pa, and zero in solid.
  std::vector<float> pressure;
  DepthAveragedFlowReport report;
};

struct ResolvedFlowParameters {
  float mean_inlet_speed{1.0F};
  FlowAxis axis{FlowAxis::y};
  // The fluid's dynamic viscosity, in pN·T/µm² for model time T. With lengths
  // in µm, the pressures of a solve are then in Pa.
  float viscosity{1.0F};
  float relative_tolerance{1.0e-6F};
  std::uint32_t max_outer_iterations{500};
  float inner_relative_tolerance{1.0e-2F};
  std::uint32_t max_inner_iterations{50'000};

  // What the device's cells exert on its fluid.
  FlowDrag cells{};

  void validate() const;
};

struct ResolvedFlowReport {
  std::uint32_t outer_iterations{0};
  std::uint64_t inner_iterations{0};
  float relative_residual{0.0F};
  float momentum_relative_residual{0.0F};
  float divergence_rms{0.0F};
  float mean_inlet_speed{0.0F};
  float max_speed{0.0F};
  std::uint32_t min_gap_voxels{0};
};

struct ResolvedFlowResult {
  SignalGridVelocityField field;
  // The pressure at every site of the grid, in Pa, and zero in solid.
  std::vector<float> pressure;
  ResolvedFlowReport report;
};

// How a port is driven. A speed port carries a stated mean speed; a pressure
// port is held at a stated pressure and carries whatever flow that draws.
enum class FlowPortKind : std::uint8_t {
  speed,
  pressure,
};

// An opening in one face of the grid through which fluid enters or leaves.
// `patch` is the rectangle of boundary sites the opening spans. For a speed
// port, `value` is the mean speed normal to the face over the port's open
// area, positive into the grid and negative out of it. For a pressure port it
// is the pressure held just outside the face, in Pa. Only differences between
// ports drive flow.
struct FlowPort {
  GridFace face{GridFace::y_lower};
  GridFacePatch patch;
  FlowPortKind kind{FlowPortKind::pressure};
  float value{0.0F};
};

// What a solved field carries through one port: the pressure held outside it
// in Pa, the volume entering the grid per unit time (negative when leaving),
// and that flux over the port's open area.
struct FlowPortState {
  float pressure{0.0F};
  float flux{0.0F};
  float mean_speed{0.0F};
};

// The flows of a set of ports that any values of them combine: for each port,
// the flow that holds it at unit pressure and every other at zero, and the
// flow the device's cells drive with every port at zero. A port flow is
// linear in the pressures its ports hold, so the flow for any speeds and
// pressures is a combination of these, found without solving again.
struct FlowPortBasis {
  // Per port, the velocity on every face of the grid, x faces then y then z.
  std::vector<std::vector<float>> velocities;
  // Per port, the pressure at every site, in the units of the solved system.
  std::vector<std::vector<double>> pressures;
  std::vector<float> driven_velocity;
  std::vector<double> driven_pressure;
  // Per port, the faces it carries flow through and the area of one of
  // them, negative on an upper face.
  std::vector<std::vector<std::size_t>> faces;
  std::vector<double> signed_areas;
  // What turns a pressure of the solved system into Pa.
  double pressure_scale{1.0};

  [[nodiscard]] bool empty() const noexcept {
    return velocities.empty();
  }
};

struct DepthAveragedPortFlowParameters {
  // The fluid's dynamic viscosity, in pN·T/µm² for model time T. With lengths
  // in µm, the pressures of a solve are then in Pa.
  float viscosity{1.0F};
  float relative_tolerance{1.0e-6F};
  std::uint32_t max_iterations{50'000};

  // What the device's cells exert on its fluid.
  FlowDrag cells{};

  // Keeps the basis of the solve, at the cost of one solve for every port.
  bool keep_basis{false};
  void validate() const;
};

// `iterations` sums, and `relative_residual` is the largest over, the
// `solves` pressure solves whose combination is the field.
struct DepthAveragedPortFlowReport {
  std::uint32_t solves{0};
  std::uint32_t iterations{0};
  float relative_residual{0.0F};
  float max_speed{0.0F};
};

struct DepthAveragedPortFlowResult {
  SignalGridVelocityField field;
  // The pressure at every site of the grid, in Pa, and zero in solid.
  std::vector<float> pressure;
  DepthAveragedPortFlowReport report;
  std::vector<FlowPortState> ports;
  // Empty unless the solve was asked to keep it.
  FlowPortBasis basis;
};

// A port solve has no linear profile to remove beforehand, as a single-axis
// solve does. It solves for the correction to the depth-averaged pressure
// where the geometry is one shallow flow describes, and for the whole
// pressure field otherwise, and a long channel takes more outer iterations
// than a single-axis solve of it.
struct ResolvedPortFlowParameters {
  // The fluid's dynamic viscosity, in pN·T/µm² for model time T. With lengths
  // in µm, the pressures of a solve are then in Pa.
  float viscosity{1.0F};
  float relative_tolerance{1.0e-6F};
  std::uint32_t max_outer_iterations{5000};
  float inner_relative_tolerance{1.0e-2F};
  std::uint32_t max_inner_iterations{50'000};

  // What the device's cells exert on its fluid.
  FlowDrag cells{};

  // Keeps the basis of the solve, at the cost of one solve for every port.
  bool keep_basis{false};
  void validate() const;
};

// Iteration counts sum, and residuals are the largest over, the `solves`
// block solves whose combination is the field. `divergence_rms` is that of
// the combined field.
struct ResolvedPortFlowReport {
  std::uint32_t solves{0};
  std::uint32_t outer_iterations{0};
  std::uint64_t inner_iterations{0};
  float relative_residual{0.0F};
  float momentum_relative_residual{0.0F};
  float divergence_rms{0.0F};
  float max_speed{0.0F};
  std::uint32_t min_gap_voxels{0};
};

struct ResolvedPortFlowResult {
  SignalGridVelocityField field;
  // The pressure at every site of the grid, in Pa, and zero in solid.
  std::vector<float> pressure;
  ResolvedPortFlowReport report;
  std::vector<FlowPortState> ports;
  // Empty unless the solve was asked to keep it.
  FlowPortBasis basis;
};

// The motion of a fluid that has inertia. A fluid at rest has no velocities.
struct FlowState {
  // The velocity on every face of the grid, x faces then y then z.
  std::vector<float> velocity;
  // The velocity one fluid step earlier, and that step. Empty and zero when
  // there is none, as after the first step from rest.
  std::vector<float> previous_velocity;
  float time_step{0.0F};
  // The time the fluid has been advanced through.
  double time{0.0};

  [[nodiscard]] bool operator==(const FlowState&) const = default;
};

// Advances a flow with inertia through ports. The fluid obeys the
// incompressible Navier-Stokes equations with the drag and force of the
// device's cells.
struct InertialFlowParameters {
  // The fluid's density, in pN·T²/µm⁴ for model time T. Zero gives the
  // Stokes flow of the ports in one step.
  float density{0.0F};
  // The fluid's dynamic viscosity, in pN·T/µm².
  float viscosity{1.0F};
  // The time to advance the fluid through.
  float duration{1.0F};
  // The fluid step. Zero takes the largest step that divides the duration by
  // a power of two and keeps the fastest fluid within `courant` spacings a
  // step.
  float time_step{0.0F};
  float courant{0.5F};
  // Stops when the velocity changes by less than this fraction of itself per
  // unit of time, and counts the rest of the duration as passed. Zero never
  // stops early.
  float steady_tolerance{0.0F};
  std::uint32_t max_steps{100'000};
  float relative_tolerance{1.0e-6F};
  std::uint32_t max_outer_iterations{5000};
  float inner_relative_tolerance{1.0e-2F};
  std::uint32_t max_inner_iterations{50'000};

  // What the device's cells exert on its fluid.
  FlowDrag cells{};

  void validate() const;
};

// Iteration counts sum, and residuals are the largest over, the `solves`
// block solves of the `steps` fluid steps. `divergence_rms` and `max_speed`
// are those of the last field, `time_step` is the last step taken, and
// `change` is the fraction by which it changed the velocity.
struct InertialFlowReport {
  std::uint32_t steps{0};
  std::uint32_t solves{0};
  std::uint32_t outer_iterations{0};
  std::uint64_t inner_iterations{0};
  float relative_residual{0.0F};
  float momentum_relative_residual{0.0F};
  float divergence_rms{0.0F};
  float max_speed{0.0F};
  float time_step{0.0F};
  float change{0.0F};
  bool steady{false};
};

struct InertialFlowResult {
  SignalGridVelocityField field;
  // The pressure at every site of the grid, in Pa, and zero in solid.
  std::vector<float> pressure;
  FlowState state;
  InertialFlowReport report;
  std::vector<FlowPortState> ports;
};

// The largest shear stress a wall exerts on the fluid of each site, in Pa,
// from the velocity field of `spec`. A wall stands half a spacing from the
// tangential velocities beside it. A site that touches no solid and no closed
// exterior face has none.
[[nodiscard]] std::vector<float> wall_shear_stress_cpu(const SignalGridSpec& spec, float viscosity);

void validate_flow_grid(const SignalGridSpec& spec, FlowAxis axis);
// Checks that a grid and its ports state a solvable flow: the port faces are
// fixed boundaries, no axis is periodic, the ports lie on their faces without
// overlapping, each opens onto fluid, at least one holds a pressure, and every
// speed port reaches a pressure port through fluid. Ports that state no speed
// and hold one pressure drive nothing, and are rejected unless `driven` says
// that something else moves the fluid: the force of cells, or motion it
// already has.
void validate_flow_ports(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                         bool driven = false);

[[nodiscard]] DepthAveragedFlowResult solve_depth_averaged_flow_cpu(
    const SignalGridSpec& spec, std::span<const float> mobility,
    const DepthAveragedFlowParameters& parameters = DepthAveragedFlowParameters{});

[[nodiscard]] DepthAveragedPortFlowResult solve_depth_averaged_port_flow_cpu(
    const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> mobility,
    const DepthAveragedPortFlowParameters& parameters = DepthAveragedPortFlowParameters{});
[[nodiscard]] ResolvedFlowResult solve_resolved_flow_cpu(
    const SignalGridSpec& spec, std::span<const float> drag,
    const ResolvedFlowParameters& parameters = ResolvedFlowParameters{});
[[nodiscard]] ResolvedPortFlowResult solve_resolved_port_flow_cpu(
    const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
    const ResolvedPortFlowParameters& parameters = ResolvedPortFlowParameters{});

[[nodiscard]] InertialFlowResult advance_inertial_flow_cpu(
    const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
    const FlowState& state, const InertialFlowParameters& parameters);

}  // namespace microsimulator

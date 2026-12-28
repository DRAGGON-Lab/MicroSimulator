#pragma once

#include <array>
#include <cstdint>
#include <span>
#include <vector>

#include "microsimulator/signals.hpp"

namespace microsimulator {

// What cells and porous regions exert on the fluid, at every site of a grid,
// over the fluid's viscosity. The fluid's momentum balance gains `source` less
// `drag` times its own velocity. Either is empty where there is none.
struct FlowDrag {
  // The drag at a site on the fluid's velocity there, in inverse length
  // squared: an inverse permeability.
  std::vector<float> drag;
  // The force per volume the cells exert on the fluid besides that, in
  // velocity per length squared.
  std::vector<std::array<float, 3>> source;

  [[nodiscard]] bool empty() const noexcept {
    return drag.empty() && source.empty();
  }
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

// The two solvers of one flow. Shallow flow solves for a pressure alone, with
// the mobility of flow between parallel plates as far apart as the fluid is
// deep, and needs fluid in contiguous columns above one floor. Its pressure
// varies with depth only where the fluid's depth does. Resolved flow solves the
// Stokes-Brinkman equations for the velocity on every face and the pressure at
// every site, in any geometry the grid resolves.
enum class FlowSolverKind : std::uint8_t {
  shallow,
  resolved,
};

struct FlowParameters {
  FlowSolverKind solver{FlowSolverKind::shallow};
  // The fluid's dynamic viscosity, in pN·T/µm² for model time T. With lengths
  // in µm, the pressures of a solve are then in Pa.
  float viscosity{1.0F};
  // The largest share of the driving pressure that a solve leaves out of
  // balance, and of the volume it moves that it loses.
  float relative_tolerance{1.0e-6F};
  // The most iterations of each solve: of conjugate gradient in shallow flow,
  // and of FGMRES in resolved flow, which allows no more than 500.
  std::uint32_t max_iterations{50'000};

  // What resists and drives the fluid besides its walls: the drag of the
  // device's cells and of any porous region, and the force the cells exert.
  FlowDrag forcing{};

  // Keeps the basis of the solve, at the cost of one solve for every port.
  bool keep_basis{false};
  void validate() const;
};

// `iterations` and `inner_iterations` sum, and `relative_residual`, the share
// that `relative_tolerance` bounds, is the largest over, the `solves` solves whose combination is
// the field. The inner iterations, `divergence_rms` of the combined field, and `min_gap_voxels`,
// the narrowest passage in voxels, are those of resolved flow, and zero in shallow flow.
struct FlowReport {
  std::uint32_t solves{0};
  std::uint32_t iterations{0};
  std::uint64_t inner_iterations{0};
  float relative_residual{0.0F};
  float divergence_rms{0.0F};
  float max_speed{0.0F};
  std::uint32_t min_gap_voxels{0};
};

struct FlowResult {
  SignalGridVelocityField field;
  // The pressure at every site of the grid, in Pa, and zero in solid.
  std::vector<float> pressure;
  FlowReport report;
  std::vector<FlowPortState> ports;
  // Empty unless the solve was asked to keep it.
  FlowPortBasis basis;
};

// The largest shear stress a wall exerts on the fluid of each site, in Pa,
// from the velocity field of `spec`, which a resolved solve gave. A wall is a
// solid site or a closed side of the grid, and it stands half a spacing from
// the velocities beside it, or where the grid states its walls. A site that
// touches no wall has none. A field from the shallow solver carries no
// profile across its gap, and this is not its wall shear.
[[nodiscard]] std::vector<float> wall_shear_stress(const SignalGridSpec& spec, float viscosity);

// Checks that a grid and its ports state a solvable flow: the port faces are
// fixed boundaries, the ports lie on their faces without
// overlapping, each opens onto fluid, at least one holds a pressure, and every
// speed port reaches a pressure port through fluid. Ports that state no speed
// and hold one pressure drive nothing, and are rejected.
void validate_flow_ports(const SignalGridSpec& spec, std::span<const FlowPort> ports);

// The flow driven through ports, by the solver the parameters name.
[[nodiscard]] FlowResult solve_flow_cpu(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                                        const FlowParameters& parameters = FlowParameters{});

}  // namespace microsimulator

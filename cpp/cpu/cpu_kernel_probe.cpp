#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "core/drift_probe.hpp"
#include "core/flow_depth_system.hpp"
#include "core/flow_grid.hpp"
#include "core/flow_resolved_system.hpp"
#include "core/flow_solve_probe.hpp"
#include "core/kernel_probe.hpp"
#include "cpu/cpu_flow_multigrid.hpp"
#include "cpu/cpu_resolved_solve.hpp"
#include "cpu/kernels/flow_drift.hpp"
#include "microsimulator/environment.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::detail {

namespace {

// The flow superpose_port_flows gives where every solve returns the sum of a
// basis's unit fields, each weighted by the pressure its port is held at.
PortFlowSolution superpose_unit_flows(const FlowPortBasis& basis, std::span<const FlowPort> ports) {
  std::vector<PortFaces> faces;
  for (std::size_t port = 0; port < ports.size(); ++port) {
    faces.push_back({.faces = basis.faces[port], .signed_area = basis.signed_areas[port]});
  }
  const auto solve = [&](std::span<const float> held) {
    std::vector<double> velocity(basis.velocities.front().size(), 0.0);
    std::vector<double> pressure(basis.pressures.front().size(), 0.0);
    for (std::size_t port = 0; port < held.size(); ++port) {
      for (std::size_t face = 0; face < velocity.size(); ++face) {
        velocity[face] += static_cast<double>(held[port]) * basis.velocities[port][face];
      }
      for (std::size_t site = 0; site < pressure.size(); ++site) {
        pressure[site] += static_cast<double>(held[port]) * basis.pressures[port][site];
      }
    }
    return PortFlowSolve{.velocity = std::vector<float>(velocity.begin(), velocity.end()),
                         .pressure = std::move(pressure)};
  };
  std::optional<PortFlowSolve> by_cells;
  if (!basis.driven_velocity.empty()) {
    by_cells = PortFlowSolve{.velocity = basis.driven_velocity, .pressure = basis.driven_pressure};
  }
  return superpose_port_flows(ports, faces, basis.pressure_scale, solve, std::move(by_cells));
}

}  // namespace

// Each flow kernel the CPU computes, by its name across the engine. A kernel
// joins this table with its contract in a Contract module under
// lean/MicroSimulator/Flow/Kernels/.
ProbeOutputs probe_cpu_flow_kernel(const KernelProbe& probe) {
  const FlowGridLayout layout(probe.spec);
  if (probe.kernel == "resolved_flow_momentum") {
    std::vector<double> output;
    apply_resolved_momentum(layout, probe.mask("active"), probe.mask("exists"),
                            probe.floats("face_drag"), probe.input("input"), output);
    return {{"output", output}};
  }
  if (probe.kernel == "resolved_flow_gradient") {
    return {{"gradient", resolved_gradient(layout, probe.mask("fluid"), probe.mask("active"),
                                           probe.input("pressure"))}};
  }
  if (probe.kernel == "resolved_flow_divergence") {
    std::vector<double> divergence;
    apply_resolved_divergence(layout, probe.mask("fluid"), probe.floats("weight"), true,
                              probe.input("velocity"), divergence);
    return {{"divergence", divergence}};
  }
  if (probe.kernel == "resolved_flow_convection") {
    std::vector<double> output;
    apply_resolved_convection(layout, probe.mask("active"), probe.mask("exists"),
                              widen(probe.floats("velocity")), output);
    return {{"output", output}};
  }
  if (probe.kernel == "resolved_flow_wall_shear") {
    // The solid sites and the periodic axes are read from the grid, as the
    // CPU's report reads them.
    auto spec = probe.spec;
    const auto fluid = probe.mask("fluid");
    spec.obstacles.assign(fluid.size(), 0);
    for (std::size_t site = 0; site < fluid.size(); ++site) {
      spec.obstacles[site] = fluid[site] == 0 ? 1 : 0;
    }
    const std::array<GridBoundary*, 3> lower{&spec.x_lower, &spec.y_lower, &spec.z_lower};
    const std::array<GridBoundary*, 3> upper{&spec.x_upper, &spec.y_upper, &spec.z_upper};
    const std::array<const char*, 3> periodic{"periodic_x", "periodic_y", "periodic_z"};
    for (std::size_t axis = 0; axis < 3; ++axis) {
      if (probe.scalar(periodic[axis]) != 0.0F) {
        lower[axis]->kind = GridBoundaryKind::periodic;
        upper[axis]->kind = GridBoundaryKind::periodic;
      }
    }
    const auto velocity = probe.floats("velocity");
    const auto reach = probe.floats("reach");
    const std::span<const float> faces(velocity);
    const auto offsets = layout.face_offsets();
    const auto counts = layout.face_counts();
    const std::array<std::span<const float>, 3> components{faces.subspan(offsets[0], counts[0]),
                                                           faces.subspan(offsets[1], counts[1]),
                                                           faces.subspan(offsets[2], counts[2])};
    std::vector<float> shear(layout.site_count(), 0.0F);
    for (std::size_t site = 0; site < shear.size(); ++site) {
      shear[site] =
          site_wall_shear(spec, layout, components, site, probe.scalar("viscosity"), reach[site]);
    }
    return {{"shear", widen(shear)}};
  }
  if (probe.kernel == "resolved_flow_block_operator") {
    std::vector<double> output;
    apply_resolved_block_operator(layout, probe.mask("active"), probe.mask("exists"),
                                  probe.floats("face_drag"), probe.mask("fluid"),
                                  probe.floats("weight"), probe.scalar("continuity_scale"),
                                  probe.input("input"), output);
    return {{"output", output}};
  }
  if (probe.kernel == "resolved_flow_force") {
    // Host code every backend shares: the forcing a block system is
    // assembled with. The force of the cells is handed one component a
    // buffer.
    const auto has_known = probe.scalar("has_known_pressure") != 0.0F;
    const auto known = has_known ? probe.input("known_pressure") : std::vector<double>{};
    std::vector<std::array<float, 3>> source;
    if (probe.scalar("has_cells") != 0.0F) {
      const std::array<std::vector<float>, 3> components{
          probe.floats("source_x"), probe.floats("source_y"), probe.floats("source_z")};
      source.resize(layout.site_count());
      for (std::size_t site = 0; site < source.size(); ++site) {
        source[site] = {components[0].at(site), components[1].at(site), components[2].at(site)};
      }
    }
    return {{"force", widen(resolved_force(layout, probe.mask("fluid"), probe.mask("active"),
                                           probe.floats("boundary_pressure"), known, source))}};
  }
  if (probe.kernel == "resolved_flow_solve") {
    return probe_resolved_solve(probe, solve_resolved_system);
  }
  if (probe.kernel == "pressure_operator_dot") {
    // The CPU reads the finest level's stencil in its multigrid, as the
    // residual b - L x, at the sites whose diagonal is positive, and adds a
    // solve's dot products with dot_product.
    PressureLevel level;
    level.dimensions = layout.dimensions();
    level.diagonal = probe.floats("diagonal");
    level.lower = probe.floats("lower");
    level.upper = probe.floats("upper");
    const auto& input = probe.input("input");
    const std::vector<double> zero(input.size(), 0.0);
    std::vector<double> output(input.size(), 0.0);
    for (std::uint32_t x = 0; x < level.dimensions[0]; ++x) {
      for (std::uint32_t y = 0; y < level.dimensions[1]; ++y) {
        for (std::uint32_t z = 0; z < level.dimensions[2]; ++z) {
          const auto site = level.site_index(x, y, z);
          if (level.diagonal[site] > 0.0F) {
            output[site] = -pressure_residual(level, zero, input, x, y, z);
          }
        }
      }
    }
    return {{"output", output}, {"dot", {dot_product(input, output)}}};
  }
  if (probe.kernel == "resolved_flow_assembly") {
    // Host code every backend shares: the masks, drag, and weights a resolved
    // flow system assembles from the grid, its walls, its drag, and the faces
    // a boundary opens.
    auto spec = probe.spec;
    spec.obstacles = probe.mask("obstacles");
    if (probe.scalar("stated") != 0.0F) {
      spec.wall_distance = probe.floats("wall_distance");
    }
    FlowBoundary boundary(layout.total_face_count());
    boundary.open = probe.mask("open");
    const ResolvedFlowSystem system(spec, probe.floats("drag"), boundary, {},
                                    FlowDrag{.drag = probe.floats("cell_drag"), .source = {}},
                                    probe.scalar("inertia"));
    return {{"fluid", widen(system.fluid())},
            {"exists", widen(system.exists())},
            {"active", widen(system.active())},
            {"face_drag", widen(system.face_drag())},
            {"flux_weight", widen(system.flux_weight())}};
  }
  if (probe.kernel == "inertial_step") {
    // Host code every backend shares: the step of an inertial advance.
    const auto speed = static_cast<double>(probe.scalar("speed"));
    const auto step = inertial_step_length(
        static_cast<double>(probe.scalar("density")), probe.scalar("time_step"),
        probe.scalar("courant"), static_cast<double>(probe.scalar("spacing")),
        [&] { return speed; }, static_cast<double>(probe.scalar("duration")),
        probe.input("remaining").at(0));
    return {{"step", {step}}};
  }
  if (probe.kernel == "inertial_two_step") {
    // Host code every backend shares: the time difference of a fluid step and
    // what the step inherits.
    const auto density = static_cast<double>(probe.scalar("density"));
    const auto viscosity = static_cast<double>(probe.scalar("viscosity"));
    const auto weight =
        inertial_weight(density, viscosity, probe.input("step").at(0),
                        probe.scalar("has_previous") != 0.0F, probe.input("previous_step").at(0));
    const auto moving = probe.floats("moving");
    const auto before = probe.floats("before");
    const auto carried = probe.floats("carried");
    const auto previous_carried = probe.floats("previous_carried");
    std::vector<double> inherited(layout.total_face_count(), 0.0);
    inertial_inherited(density, viscosity, weight, moving, before, carried, previous_carried,
                       inherited);
    return {{"second_order", {weight.second_order ? 1.0 : 0.0}},
            {"inertia", {weight.inertia}},
            {"inherited", inherited}};
  }
  if (probe.kernel == "port_schedule") {
    // A port's schedule is evaluated on the host for every backend, at each
    // of the times the probe lists.
    LayoutPort port;
    if (probe.scalar("has_speed") != 0.0F) {
      port.speed = probe.scalar("speed");
    }
    port.pressure = probe.scalar("pressure");
    port.schedule = {.times = probe.floats("times"),
                     .values = probe.floats("values"),
                     .ramp = probe.scalar("ramp") != 0.0F};
    std::vector<double> value;
    for (const auto time : probe.input("time")) {
      value.push_back(port_value(port, time));
    }
    return {{"value", value}};
  }
  if (probe.kernel == "port_flow_combination" || probe.kernel == "port_elimination" ||
      probe.kernel == "port_superposition") {
    // The basis is handed port by port: each port's unit fields and the mask
    // of the faces it carries flow through. The elimination of the speed
    // ports is held to its contract through the pressures of the ports. The
    // superposition solves for the fields it adds, and the probe's solver
    // returns the sum of the unit fields for the pressures it is handed.
    const auto faces = layout.total_face_count();
    const auto sites = layout.site_count();
    const auto values = probe.floats("value");
    const auto speed = probe.mask("speed");
    const auto& signed_areas = probe.input("signed_areas");
    const auto velocities = probe.floats("velocities");
    const auto& pressures = probe.input("pressures");
    const auto port_faces = probe.mask("port_faces");
    const auto& scale = probe.input("pressure_scale");
    const auto count = values.size();
    if (speed.size() != count || signed_areas.size() != count ||
        velocities.size() != count * faces || pressures.size() != count * sites ||
        port_faces.size() != count * faces || scale.size() != 1) {
      throw std::invalid_argument("port flow combination probe has inconsistent sizes");
    }
    FlowPortBasis basis;
    basis.pressure_scale = scale.front();
    std::vector<FlowPort> ports(count);
    for (std::size_t port = 0; port < count; ++port) {
      const auto face_begin = velocities.begin() + static_cast<std::ptrdiff_t>(port * faces);
      basis.velocities.emplace_back(face_begin, face_begin + static_cast<std::ptrdiff_t>(faces));
      const auto site_begin = pressures.begin() + static_cast<std::ptrdiff_t>(port * sites);
      basis.pressures.emplace_back(site_begin, site_begin + static_cast<std::ptrdiff_t>(sites));
      std::vector<std::size_t> open;
      for (std::size_t face = 0; face < faces; ++face) {
        if (port_faces[(port * faces) + face] != 0) {
          open.push_back(face);
        }
      }
      basis.faces.push_back(std::move(open));
      basis.signed_areas.push_back(signed_areas[port]);
      ports[port].kind = speed[port] != 0 ? FlowPortKind::speed : FlowPortKind::pressure;
      ports[port].value = values[port];
    }
    if (probe.scalar("cells") != 0.0F) {
      basis.driven_velocity = probe.floats("driven_velocity");
      basis.driven_pressure = probe.input("driven_pressure");
    }
    const auto solution = probe.kernel == "port_superposition" ? superpose_unit_flows(basis, ports)
                                                               : combine_port_flows(basis, ports);
    std::vector<double> port_pressure;
    std::vector<double> port_flux;
    std::vector<double> port_mean_speed;
    for (const auto& state : solution.ports) {
      port_pressure.push_back(state.pressure);
      port_flux.push_back(state.flux);
      port_mean_speed.push_back(state.mean_speed);
    }
    return {{"velocity", widen(solution.velocity)},
            {"pressure", widen(solution.pressure)},
            {"port_pressure", port_pressure},
            {"port_flux", port_flux},
            {"port_mean_speed", port_mean_speed}};
  }
  if (probe.kernel == "depth_flow_operator") {
    std::vector<double> output;
    apply_depth_operator(layout, probe.indices("neighbors"), probe.floats("conductance"),
                         probe.floats("boundary_conductance"), probe.input("input"), output);
    return {{"output", output}};
  }
  if (probe.kernel == "depth_flow_scatter") {
    return {{"pressure",
             scatter_depth_pressure(layout, probe.indices("sites"), probe.input("active"))}};
  }
  if (probe.kernel == "depth_flow_velocity") {
    return {{"velocity", widen(depth_velocity(
                             layout, probe.floats("mobility"), probe.floats("face_conductance"),
                             probe.floats("face_pressure"), probe.input("pressure")))}};
  }
  throw unknown_probe_kernel("CPU", probe.kernel);
}

// Each drift kernel the CPU computes, by the name the GPU backends give it,
// through the function of one cell its drift calls for every cell.
ProbeOutputs probe_cpu_drift_kernel(const KernelProbe& probe) {
  if (probe.kernel == "drift_rates") {
    SignalGridVelocityField field;
    const auto plan = drift_probe_plan(probe, field);
    const auto cells = static_cast<std::size_t>(plan.data.cell_count);
    DriftRatesProbe outputs;
    outputs.rates.assign(6 * cells, 0.0F);
    outputs.status.assign(cells, 0);
    for (std::size_t cell = 0; cell < cells; ++cell) {
      outputs.status[cell] = device::flow_drift_rates_cell(
          static_cast<std::uint32_t>(cell), plan.data, plan.centers.data(), plan.axes.data(),
          plan.fixed.data(), plan.solid.data(), field.x_faces.data(), field.y_faces.data(),
          field.z_faces.data(), outputs.rates.data());
    }
    return drift_rates_outputs(outputs);
  }
  if (probe.kernel == "drift_advance") {
    SignalGridVelocityField field;
    const auto plan = drift_advance_probe_plan(probe, field);
    const auto cells = static_cast<std::size_t>(plan.data.cell_count);
    DriftAdvanceProbe outputs;
    outputs.moved_centers.assign(cells, {});
    outputs.moved_axes.assign(cells, {});
    outputs.status.assign(cells, 0);
    for (std::size_t cell = 0; cell < cells; ++cell) {
      outputs.status[cell] = device::flow_drift_advance_cell(
          static_cast<std::uint32_t>(cell), plan.data, plan.centers.data(), plan.axes.data(),
          plan.fixed.data(), plan.solid.data(), field.x_faces.data(), field.y_faces.data(),
          field.z_faces.data(), outputs.moved_centers.data(), outputs.moved_axes.data());
    }
    return drift_advance_outputs(outputs);
  }
  throw unknown_probe_kernel("CPU", probe.kernel);
}

}  // namespace microsimulator::detail

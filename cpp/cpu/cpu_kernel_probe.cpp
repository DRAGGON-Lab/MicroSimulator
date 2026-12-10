#include <array>
#include <span>
#include <string>
#include <vector>

#include "core/flow_grid.hpp"
#include "core/flow_resolved_system.hpp"
#include "core/kernel_probe.hpp"

namespace microsimulator::detail {

// Each flow kernel the CPU computes, by the name the GPU backends give it. A
// kernel joins this table with its contract in lean/MicroSimulator/Contract/.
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
  throw unknown_probe_kernel("CPU", probe.kernel);
}

}  // namespace microsimulator::detail

#include <array>
#include <span>
#include <string>
#include <vector>

#include "core/flow_depth_system.hpp"
#include "core/flow_grid.hpp"
#include "core/flow_resolved_system.hpp"
#include "core/kernel_probe.hpp"

namespace microsimulator::detail {

// Each flow kernel the CPU computes, by its name across the engine. A kernel
// joins this table with its contract in lean/MicroSimulator/Contract/.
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

}  // namespace microsimulator::detail

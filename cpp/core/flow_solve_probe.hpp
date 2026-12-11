#pragma once

#include <cstddef>
#include <utility>

#include "core/flow_resolved_system.hpp"
#include "core/kernel_probe.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::detail {

// The resolved solve of flow along one axis, run as the conformance test
// holds it to its contract in lean/. The sites the probe's fluid mask leaves
// out are obstacles, the two ends of the axis are fixed, and `solve_refined`
// refines the backend's solves of the system, `solve_system(system,
// controls)`, to the relative tolerance the probe gives, with the other
// controls at their defaults. The outputs are what every face carries and the
// correction to the linear pressure profile at every site.
template <typename SolveSystem>
[[nodiscard]] ProbeOutputs probe_resolved_solve(const KernelProbe& probe,
                                                SolveSystem&& solve_system) {
  auto spec = probe.spec;
  const auto fluid = probe.mask("fluid");
  spec.obstacles.assign(fluid.size(), 0);
  for (std::size_t site = 0; site < fluid.size(); ++site) {
    spec.obstacles[site] = fluid[site] == 0 ? 1 : 0;
  }
  const auto axis = probe.indices("axis").at(0);
  for (const auto face : {2 * axis, (2 * axis) + 1}) {
    auto& boundary = spec.boundary(static_cast<GridFace>(face));
    boundary.kind = GridBoundaryKind::fixed;
    boundary.values.assign(spec.signal_count, 0.0F);
  }
  const ResolvedFlowSystem system(spec, probe.floats("drag"), static_cast<FlowAxis>(axis));
  ResolvedSolveControls controls;
  controls.relative_tolerance = probe.scalar("relative_tolerance");
  const auto solved = solve_refined(system, controls, std::forward<SolveSystem>(solve_system));
  return {{"velocity", widen(solved.velocity)}, {"pressure", widen(solved.pressure)}};
}

}  // namespace microsimulator::detail

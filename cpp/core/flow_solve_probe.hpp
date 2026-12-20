#pragma once

#include <cstddef>
#include <utility>
#include <vector>

#include "core/flow_resolved_system.hpp"
#include "core/kernel_probe.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::detail {

// Opens both ends of one axis: the lower at pressure one and the upper at zero.
[[nodiscard]] inline FlowBoundary axis_flow_boundary(const FlowGridLayout& layout,
                                                     std::size_t axis) {
  FlowBoundary boundary(layout.total_face_count());
  const auto begin = layout.face_offsets()[axis];
  for (std::size_t index = begin; index < begin + layout.face_count(axis); ++index) {
    const auto face = layout.face_coordinates(index).second;
    if (face[axis] == 0) {
      boundary.open[index] = 1;
      boundary.pressure[index] = 1.0F;
    } else if (face[axis] == layout.dimensions()[axis]) {
      boundary.open[index] = 1;
    }
  }
  return boundary;
}

// The resolved solve of flow along one axis, run on inputs the caller gives.
// The sites the probe's fluid mask leaves out are obstacles, and the two ends
// of the axis are open, at pressure one below and zero above. The system
// solves for the correction to the linear profile that falls from one, a
// spacing before the first site, to zero a spacing past the last, which leaves
// it pushed evenly along the axis. `solve_refined` refines the backend's
// solves of the system, `solve_system(system, controls)`, to the relative
// tolerance the probe gives, with the other controls at their defaults. The
// outputs are what every face carries and the correction at every site.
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
  const FlowGridLayout layout(spec);
  const auto count = static_cast<double>(layout.dimensions()[axis]);
  std::vector<double> profile(layout.site_count());
  for (std::size_t site = 0; site < profile.size(); ++site) {
    profile[site] =
        1.0 - ((static_cast<double>(layout.site_coordinates(site)[axis]) + 1.0) / (count + 1.0));
  }
  const ResolvedFlowSystem system(spec, axis_flow_boundary(layout, axis), profile,
                                  FlowDrag{.drag = probe.floats("drag"), .source = {}});
  ResolvedSolveControls controls;
  controls.relative_tolerance = probe.scalar("relative_tolerance");
  const auto solved = solve_refined(system, controls, std::forward<SolveSystem>(solve_system));
  return {{"velocity", widen(solved.velocity)}, {"pressure", widen(solved.pressure)}};
}

}  // namespace microsimulator::detail

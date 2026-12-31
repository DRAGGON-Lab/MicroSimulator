#pragma once

#include <algorithm>
#include <span>
#include <utility>

#include "core/flow_depth_system.hpp"
#include "core/flow_grid.hpp"
#include "core/flow_resolved_system.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::detail {

// The flow driven through ports, by the solver the parameters name. A backend
// gives the one system solve of each solver:
// `solve_depth(system, tolerance, max_iterations)` solves a shallow pressure
// system, and `solve_resolved(system, controls)` a resolved block system.
template <typename SolveDepth, typename SolveResolved>
[[nodiscard]] FlowResult solve_flow(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                                    const FlowParameters& parameters, SolveDepth&& solve_depth,
                                    SolveResolved&& solve_resolved) {
  parameters.validate();
  if (parameters.solver == FlowSolverKind::resolved) {
    return solve_resolved_port_flow(spec, ports, parameters,
                                    std::forward<SolveResolved>(solve_resolved));
  }
  const ShallowPortFlow flow(spec, ports, parameters.forcing);
  FlowReport report;
  auto solution = flow.solve(
      parameters.viscosity, static_cast<double>(parameters.relative_tolerance),
      [&](const DepthAveragedFlowSystem& system, double tolerance, double pressure_size) {
        DepthSystemSolve solved = solve_depth_refined(system, tolerance, pressure_size,
                                                      parameters.max_iterations, solve_depth);
        report.iterations += solved.iterations;
        report.relative_residual = std::max(report.relative_residual, solved.relative_residual);
        return solved;
      },
      parameters.keep_basis);
  report.solves = solution.solves;
  report.max_speed = solution.max_speed;
  return {
      .field = make_velocity_field(spec, flow.reduction().original_layout(), solution.velocity),
      .pressure = std::move(solution.pressure),
      .report = report,
      .ports = std::move(solution.ports),
      .basis = std::move(solution.basis),
  };
}

}  // namespace microsimulator::detail

#pragma once

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <functional>
#include <limits>

#include "microsimulator/signals.hpp"

namespace microsimulator::detail {

// Where a run of sweeps ended.
struct SignalSweepBatch {
  // Sweeps taken in this run.
  std::uint32_t iterations{0};
  // Largest residual of the last iterate the run produced.
  float residual{0.0F};
  // False when a sweep computed an invalid value.
  bool valid{true};
};

// The operations of the Jacobi iteration behind an implicit signal step. A
// backend supplies them over its own storage for the iterate; the stopping
// rule is the same for every backend.
struct SignalJacobiOperations {
  // Largest residual of the starting iterate, and largest right-hand side.
  std::function<float()> initial_residual;
  std::function<float()> right_hand_side_size;
  // Largest level the step starts from. Called only when a solve stalls.
  std::function<float()> level_size;
  // Largest diagonal entry of the implicit operator, from
  // SignalGridLayout::implicit_operator_scale.
  float operator_scale{1.0F};
  // Called once, before the first sweep, when the starting iterate is not
  // already converged.
  std::function<void()> begin_sweeps;
  // Takes up to the given number of sweeps without returning to the host,
  // stopping after the first whose largest residual is within the given
  // threshold, is not finite, or whose sweep is invalid.
  std::function<SignalSweepBatch(std::uint32_t, float)> sweep_batch;
  // Sweeps requested per call of `sweep_batch`.
  std::uint32_t batch{1};
};

// When a solve that rounding holds above its threshold has converged.
inline constexpr float signal_stall_floors = 4.0F;
inline constexpr std::uint32_t signal_stall_sweeps = 64;

// Sweeps until the largest residual of any site falls to the threshold or the
// iteration limit is reached.
//
// The tolerance counts per unit of time, so what the steps of a run leave adds
// up to at most the tolerance times the length of the run, however short the
// steps are. It holds at every site, so it means the same on every grid.
//
// A residual cannot fall below what float32 can represent. The iterate is the
// change of the field over the step, and the residual is the difference
// between the right-hand side and the implicit operator applied to that
// change. Its rounding error therefore scales with the size of the change,
// which the right-hand side carries, times the operator's largest diagonal
// entry: a fine lattice or a strong loss makes that entry large and the
// reachable residual correspondingly coarser. A tolerance asking for less
// than this floor is raised to it rather than making the solve unreachable.
//
// Rounding in the sweeps can hold the residual a small multiple above the
// floor, at a level that depends on the field and on whether the processor
// fuses its multiplications. Near a steady state the slopes of the van Leer
// scheme can hold it higher, since they stay while the change goes to zero. A
// solve has therefore converged once its residual has reached no new minimum
// for `signal_stall_sweeps` sweeps and is within `signal_stall_floors` floors,
// or as many units of the rounding of the largest level. An error of that size
// is no more than a few steps leave as they add their changes to the levels.
[[nodiscard]] inline SignalSolveReport solve_signal_jacobi(const SignalJacobiOperations& operations,
                                                           const SignalSolveParameters& parameters,
                                                           float dt) {
  SignalSolveReport report;
  report.residual = operations.initial_residual();
  constexpr auto epsilon = std::numeric_limits<float>::epsilon();
  const auto floor = epsilon * operations.right_hand_side_size() * operations.operator_scale;
  const auto threshold = std::max(parameters.tolerance * dt, floor);
  if (std::isfinite(report.residual) && report.residual <= threshold) {
    report.converged = true;
    return report;
  }
  report.converged = false;
  if (!std::isfinite(report.residual) || !std::isfinite(threshold)) {
    return report;
  }

  operations.begin_sweeps();
  const auto batch = std::max<std::uint32_t>(1, operations.batch);
  auto least = report.residual;
  std::uint32_t least_at = 0;
  while (report.iterations < parameters.max_iterations) {
    const auto requested = std::min(batch, parameters.max_iterations - report.iterations);
    const auto result = operations.sweep_batch(requested, threshold);
    report.iterations += result.iterations;
    report.residual = result.residual;
    if (!result.valid || !std::isfinite(report.residual)) {
      return report;
    }
    if (report.residual < least) {
      least = report.residual;
      least_at = report.iterations;
    }
    const auto stalled =
        report.iterations - least_at >= signal_stall_sweeps &&
        report.residual <= signal_stall_floors * std::max(floor, epsilon * operations.level_size());
    if (report.residual <= threshold || stalled) {
      report.converged = true;
      return report;
    }
    if (result.iterations == 0) {
      return report;
    }
  }
  return report;
}

}  // namespace microsimulator::detail

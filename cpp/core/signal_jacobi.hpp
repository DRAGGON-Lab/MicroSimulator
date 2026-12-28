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
  // Residual RMS of the last iterate the run produced.
  float residual_rms{0.0F};
  // False when a sweep computed an invalid value.
  bool valid{true};
};

// The operations of the Jacobi iteration behind an implicit signal step. A
// backend supplies them over its own storage for the iterate; the stopping
// rule is the same for every backend.
struct SignalJacobiOperations {
  // Residual RMS of the starting iterate.
  std::function<float()> initial_residual_rms;
  std::function<float()> right_hand_side_rms;
  // Largest diagonal entry of the implicit operator, from
  // SignalGridLayout::implicit_operator_scale.
  float operator_scale{1.0F};
  // Called once, before the first sweep, when the starting iterate is not
  // already converged.
  std::function<void()> begin_sweeps;
  // Takes up to the given number of sweeps without returning to the host,
  // stopping after the first whose residual RMS is within the given
  // threshold, is not finite, or whose sweep is invalid.
  std::function<SignalSweepBatch(std::uint32_t, float)> sweep_batch;
  // Sweeps requested per call of `sweep_batch`.
  std::uint32_t batch{1};
};

// When a solve that rounding holds above its threshold has converged.
inline constexpr float signal_stall_floors = 4.0F;
inline constexpr std::uint32_t signal_stall_sweeps = 64;

// Sweeps until the residual RMS falls to the threshold or the iteration limit
// is reached.
//
// The relative term scales the residual the step starts with, not the field it
// starts from. A field's own magnitude says nothing about how much of it this
// step has to change, so scaling by the field lets a small source fall under
// the threshold and be discarded; scaling by the initial residual asks for a
// fixed reduction of whatever this step actually has to resolve.
//
// A residual cannot fall below what float32 can represent. The iterate is the
// change of the field over the step, and the residual is the difference
// between the right-hand side and the implicit operator applied to that
// change. Its rounding error therefore scales with the size of the change,
// which the right-hand side carries, times the operator's largest diagonal
// entry: a fine lattice or a strong loss makes that entry large and the
// reachable residual correspondingly coarser. An absolute tolerance asking for less
// than this floor is raised to it rather than making the solve unreachable.
//
// Rounding in the sweeps can hold the residual a small multiple above the
// floor, at a level that depends on the field and on whether the processor
// fuses its multiplications. A residual within `signal_stall_floors` floors
// that has reached no new minimum for `signal_stall_sweeps` sweeps is as small
// as binary32 makes it, and the solve has converged.
[[nodiscard]] inline SignalSolveReport solve_signal_jacobi(
    const SignalJacobiOperations& operations, const SignalSolveParameters& parameters) {
  SignalSolveReport report;
  report.residual_rms = operations.initial_residual_rms();
  const auto floor = std::numeric_limits<float>::epsilon() * operations.right_hand_side_rms() *
                     operations.operator_scale;
  const auto threshold = std::max(parameters.absolute_tolerance, floor) +
                         (parameters.relative_tolerance * report.residual_rms);
  if (std::isfinite(report.residual_rms) && report.residual_rms <= threshold) {
    report.converged = true;
    return report;
  }
  report.converged = false;
  if (!std::isfinite(report.residual_rms) || !std::isfinite(threshold)) {
    return report;
  }

  operations.begin_sweeps();
  const auto batch = std::max<std::uint32_t>(1, operations.batch);
  auto least = report.residual_rms;
  std::uint32_t least_at = 0;
  while (report.iterations < parameters.max_iterations) {
    const auto requested = std::min(batch, parameters.max_iterations - report.iterations);
    const auto result = operations.sweep_batch(requested, threshold);
    report.iterations += result.iterations;
    report.residual_rms = result.residual_rms;
    if (!result.valid || !std::isfinite(report.residual_rms)) {
      return report;
    }
    if (report.residual_rms < least) {
      least = report.residual_rms;
      least_at = report.iterations;
    }
    const auto stalled = report.iterations - least_at >= signal_stall_sweeps &&
                         report.residual_rms <= signal_stall_floors * floor;
    if (report.residual_rms <= threshold || stalled) {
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

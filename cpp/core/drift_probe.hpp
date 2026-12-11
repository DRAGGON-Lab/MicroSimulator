#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "core/flow_drift_plan.hpp"
#include "core/flow_grid.hpp"
#include "core/kernel_probe.hpp"

// The drift kernels' inputs from a kernel probe, laid out as plan_flow_drift
// lays them out, so that every backend's drift probe runs its kernels on the
// same plan.
namespace microsimulator::detail {

// The rates kernel's outputs: six floats then one status per cell.
struct DriftRatesProbe {
  std::vector<float> rates;
  std::vector<std::uint32_t> status;
};

// The advance kernel's outputs: the new center and length, and the new axis
// and radius, of each cell, then one status per cell.
struct DriftAdvanceProbe {
  std::vector<device::float4> moved_centers;
  std::vector<device::float4> moved_axes;
  std::vector<std::uint32_t> status;
};

// A drift plan from the probe's inputs: the cells' centers and axes, four
// floats each, which cells are fixed, which sites are solid, the velocity of
// every face in the layout of FlowGridLayout, whether the grid has obstacles,
// its origin, and the step. The velocity field is split into `field`, which
// the plan points to. The plan's largest turn and furthest move of one
// substep are those plan_flow_drift gives a rates drift.
[[nodiscard]] inline FlowDriftPlan drift_probe_plan(const KernelProbe& probe,
                                                    SignalGridVelocityField& field) {
  const auto fixed = probe.mask("fixed_cells");
  const auto centers = probe.floats("centers");
  const auto axes = probe.floats("axes");
  const auto cells = fixed.size();
  if (centers.size() != 4 * cells || axes.size() != 4 * cells) {
    throw std::invalid_argument("a drift probe needs four center and four axis values a cell");
  }
  const auto& spec = probe.spec;
  const FlowGridLayout layout(spec);
  const auto faces = probe.floats("faces");
  if (faces.size() != layout.total_face_count()) {
    throw std::invalid_argument("a drift probe needs one velocity a face");
  }
  const auto offsets = layout.face_offsets();
  const auto counts = layout.face_counts();
  const auto part = [&](std::size_t component) {
    const auto begin = faces.begin() + static_cast<std::ptrdiff_t>(offsets[component]);
    return std::vector<float>(begin, begin + static_cast<std::ptrdiff_t>(counts[component]));
  };
  field.x_faces = part(0);
  field.y_faces = part(1);
  field.z_faces = part(2);
  FlowDriftPlan plan;
  const auto spatial_step = 0.25F * std::min({spec.spacing.x, spec.spacing.y, spec.spacing.z});
  plan.data.shape = {spec.shape.x, spec.shape.y, spec.shape.z,
                     probe.scalar("obstacles") != 0.0F ? 1U : 0U};
  plan.data.origin = {probe.scalar("origin_x"), probe.scalar("origin_y"), probe.scalar("origin_z"),
                      0.0F};
  plan.data.spacing = {spec.spacing.x, spec.spacing.y, spec.spacing.z, spatial_step};
  plan.data.cell_count = static_cast<std::uint32_t>(cells);
  plan.data.dt = probe.scalar("dt");
  const auto stored = std::max<std::size_t>(cells, 1);
  plan.centers.assign(stored, {});
  plan.axes.assign(stored, {});
  plan.fixed.assign(stored, 1);
  for (std::size_t cell = 0; cell < cells; ++cell) {
    plan.centers[cell] = {centers[4 * cell], centers[4 * cell + 1], centers[4 * cell + 2],
                          centers[4 * cell + 3]};
    plan.axes[cell] = {axes[4 * cell], axes[4 * cell + 1], axes[4 * cell + 2], axes[4 * cell + 3]};
    plan.fixed[cell] = fixed[cell];
  }
  plan.solid = probe.mask("solid");
  plan.field = &field;
  return plan;
}

// A drift plan for the advance kernel: that of drift_probe_plan, with the
// largest turn of one substep from the probe's input "max_rotation", as
// plan_flow_drift takes it from the drift's parameters.
[[nodiscard]] inline FlowDriftPlan drift_advance_probe_plan(const KernelProbe& probe,
                                                            SignalGridVelocityField& field) {
  auto plan = drift_probe_plan(probe, field);
  plan.data.origin.w = probe.scalar("max_rotation");
  return plan;
}

// The rates kernel's outputs as the probe's outputs, by the names of the
// kernel's arguments.
[[nodiscard]] inline ProbeOutputs drift_rates_outputs(const DriftRatesProbe& outputs) {
  return {{"rates", widen(outputs.rates)}, {"status", widen(outputs.status)}};
}

// The advance kernel's outputs as the probe's outputs, by the names of the
// kernel's arguments, four values a cell for the centers and the axes.
[[nodiscard]] inline ProbeOutputs drift_advance_outputs(const DriftAdvanceProbe& outputs) {
  const auto flatten = [](const std::vector<device::float4>& values) {
    std::vector<double> flat;
    flat.reserve(4 * values.size());
    for (const auto& value : values) {
      flat.insert(flat.end(), {value.x, value.y, value.z, value.w});
    }
    return flat;
  };
  return {{"moved_centers", flatten(outputs.moved_centers)},
          {"moved_axes", flatten(outputs.moved_axes)},
          {"status", widen(outputs.status)}};
}

}  // namespace microsimulator::detail

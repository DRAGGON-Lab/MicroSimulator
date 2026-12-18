#pragma once

#include <array>
#include <cstdint>
#include <span>
#include <vector>

#include "core/device_types.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

// What every backend's flow drift kernels read, in the layout of
// shared/device_types.h. Each array holds at least one
// element. The velocity field stays with the grid; `revision` names it, so a
// device backend uploads a field once for every step that uses it.
struct FlowDriftPlan {
  device::FlowDriftData data{};
  std::vector<device::float4> centers;
  std::vector<device::float4> axes;
  std::vector<std::uint8_t> fixed;
  std::vector<std::uint8_t> solid;
  const SignalGridVelocityField* field{nullptr};
  std::uint64_t revision{0};
};

// Lays out a drift of the state's cells over `dt` in the grid's velocity
// field.
[[nodiscard]] FlowDriftPlan plan_flow_drift(const WorldState& state, const SignalGrid& grid,
                                            float dt);

// Throws the error a cell's drift status names, if any does.
void check_flow_drift_status(std::span<const std::uint32_t> status);

}  // namespace microsimulator::detail

#pragma once

#include <cstdint>
#include <span>
#include <vector>

#include "core/cell_weights.hpp"
#include "core/device_types.hpp"
#include "microsimulator/cell_rules.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

// What a device needs to evaluate a cell rule plan: the validated inputs laid
// out as its kernel reads them. The spans view the state, grid, and plan the
// launch was planned from.
struct CellRuleLaunch {
  device::CellRuleData data{};
  // The tents through which the cells read signals, laid out only when the
  // plan samples one.
  CellWeightPlan exchange;
  // Each cell's position, and its length and radius in x and y.
  std::vector<device::float4> centers;
  std::vector<device::float4> geometry;
  std::span<const float> growth_rates;
  std::span<const std::int32_t> cell_types;
  std::span<const float> species;
  std::span<const float> properties;
  // The grid's levels and one obstacle flag per site, both empty when the
  // plan samples no signal.
  std::span<const float> levels;
  std::vector<std::uint8_t> solid;
  std::vector<device::RateInstruction> instructions;
  std::span<const std::uint32_t> outputs;

  [[nodiscard]] std::size_t result_count() const noexcept {
    return static_cast<std::size_t>(data.cell_count) * data.output_count;
  }
  [[nodiscard]] std::size_t workspace_count() const noexcept {
    return static_cast<std::size_t>(data.cell_count) * data.instruction_count;
  }
  [[nodiscard]] std::size_t sample_count() const noexcept {
    return static_cast<std::size_t>(data.cell_count) * data.signal_count;
  }
};

// Validates a plan against the state and lays out its launch. Throws what
// the CPU evaluation throws for the same inputs.
[[nodiscard]] CellRuleLaunch plan_cell_rules(const WorldState& state, const SignalGrid* grid,
                                             std::span<const FluidContact> contacts,
                                             const CellRulePlan& plan);

// Throws when a device reports that an output was not finite.
void check_cell_rule_status(std::uint32_t status);

}  // namespace microsimulator::detail

#include "core/rate_launch.hpp"

#include <algorithm>
#include <limits>
#include <stdexcept>

namespace microsimulator::detail {

RateLaunch plan_rates(const WorldState& state, const SignalGrid* grid,
                      std::span<const FluidContact> contacts, const RatePlan& plan,
                      std::span<const float> previous_lengths, std::span<const float> increments,
                      float dt) {
  validate_rate_step(state, grid, contacts, plan, previous_lengths, increments, dt);
  RateLaunch launch;
  if (grid != nullptr) {
    launch.level_count = static_cast<std::uint32_t>(grid->spec().level_count());
  }
  if (state.empty() || (state.species_count() == 0 && plan.signal_count() == 0)) {
    return launch;
  }
  // Every per-cell table a kernel indexes is addressed in 32 bits.
  const auto widest = std::max({state.species_count(), state.property_count(), plan.signal_count(),
                                plan.instructions().size(), std::size_t{1}});
  if (state.size() > std::numeric_limits<std::uint32_t>::max() / widest) {
    throw std::overflow_error("rate launch exceeds the uint32 index space");
  }
  launch.cell_count = static_cast<std::uint32_t>(state.size());
  launch.species_count = static_cast<std::uint32_t>(state.species_count());
  launch.property_count = static_cast<std::uint32_t>(state.property_count());
  launch.signal_count = static_cast<std::uint32_t>(plan.signal_count());
  launch.instruction_count = static_cast<std::uint32_t>(plan.instructions().size());
  const auto geometry = state.geometry_state();
  if (launch.exchanges()) {
    launch.exchange = plan_exchange(grid->spec(), contacts, geometry.radii);
  }
  launch.centers.reserve(state.size());
  launch.geometry.reserve(state.size());
  for (std::size_t cell = 0; cell < state.size(); ++cell) {
    const auto balance =
        material_balance(previous_lengths[cell], increments[cell], geometry.radii[cell]);
    launch.centers.push_back({geometry.position_x[cell], geometry.position_y[cell],
                              geometry.position_z[cell], balance.dilution});
    launch.geometry.push_back(
        {geometry.lengths[cell], geometry.radii[cell], balance.volume, balance.added});
  }
  const auto attributes = state.cell_attributes();
  launch.growth_rates = attributes.growth_rates;
  launch.cell_types = attributes.cell_types;
  launch.properties = state.property_state().values;
  launch.instructions = device_instructions(plan.instructions());
  launch.species_outputs = plan.species_outputs();
  launch.signal_outputs = plan.signal_outputs();
  return launch;
}

std::vector<device::RateInstruction> device_instructions(
    std::span<const RateInstruction> instructions) {
  std::vector<device::RateInstruction> result;
  result.reserve(instructions.size());
  for (const auto& instruction : instructions) {
    result.push_back({
        .operation = static_cast<std::uint32_t>(instruction.operation),
        .first = instruction.first,
        .second = instruction.second,
        .third = instruction.third,
        .value = instruction.value,
    });
  }
  return result;
}

}  // namespace microsimulator::detail

#include "core/cell_rule_launch.hpp"

#include <algorithm>
#include <limits>
#include <stdexcept>

#include "microsimulator/rate_plan.hpp"

namespace microsimulator::detail {

CellRuleLaunch plan_cell_rules(const WorldState& state, const SignalGrid* grid,
                               const CellRulePlan& plan) {
  validate_cell_rules(state, grid, plan);
  const auto samples = plan.reads_signals();
  if (samples) {
    validate_cell_rule_samples(state, *grid);
  }
  constexpr auto limit = std::size_t{std::numeric_limits<std::uint32_t>::max()};
  const auto cell_count = state.size();
  // Every per-cell table a kernel indexes is addressed in 32 bits.
  const auto widest =
      std::max({plan.instructions().size(), plan.outputs().size(), plan.signal_count(),
                plan.species_count(), plan.property_count(), std::size_t{1}});
  if (cell_count > limit / widest) {
    throw std::overflow_error("cell rule launch exceeds the uint32 index space");
  }

  CellRuleLaunch launch;
  launch.data.cell_count = static_cast<std::uint32_t>(cell_count);
  launch.data.species_count = static_cast<std::uint32_t>(plan.species_count());
  launch.data.signal_count = samples ? static_cast<std::uint32_t>(plan.signal_count()) : 0;
  launch.data.property_count = static_cast<std::uint32_t>(plan.property_count());
  launch.data.instruction_count = static_cast<std::uint32_t>(plan.instructions().size());
  launch.data.output_count = static_cast<std::uint32_t>(plan.outputs().size());
  launch.data.shape = {.x = 1, .y = 1, .z = 1, .sites = 1};
  launch.data.spacing = {1.0F, 1.0F, 1.0F, 0.0F};
  if (samples) {
    const auto& spec = grid->spec();
    launch.data.shape = {
        .x = spec.shape.x,
        .y = spec.shape.y,
        .z = spec.shape.z,
        .sites = static_cast<std::uint32_t>(spec.site_count()),
    };
    launch.data.origin = {spec.origin.x, spec.origin.y, spec.origin.z, 0.0F};
    launch.data.spacing = {spec.spacing.x, spec.spacing.y, spec.spacing.z, 0.0F};
    launch.levels = grid->levels();
    launch.solid.assign(spec.site_count(), 0);
    if (spec.has_obstacles()) {
      launch.solid = spec.obstacles;
    }
  }

  const auto geometry = state.geometry_state();
  const auto attributes = state.cell_attributes();
  launch.centers.reserve(cell_count);
  launch.geometry.reserve(cell_count);
  for (std::size_t cell = 0; cell < cell_count; ++cell) {
    launch.centers.push_back(
        {geometry.position_x[cell], geometry.position_y[cell], geometry.position_z[cell], 0.0F});
    launch.geometry.push_back(
        {geometry.lengths[cell], geometry.radii[cell],
         effective_cell_volume(geometry.lengths[cell] + state.compressions()[cell],
                               geometry.radii[cell]),
         0.0F});
  }
  launch.growth_rates = attributes.growth_rates;
  launch.cell_types = attributes.cell_types;
  launch.species = state.species_state().levels;
  launch.properties = state.property_state().values;
  launch.instructions.reserve(plan.instructions().size());
  for (const auto& instruction : plan.instructions()) {
    launch.instructions.push_back({
        .operation = static_cast<std::uint32_t>(instruction.operation),
        .first = instruction.first,
        .second = instruction.second,
        .third = instruction.third,
        .value = instruction.value,
    });
  }
  launch.outputs = plan.outputs();
  return launch;
}

void check_cell_rule_status(std::uint32_t status) {
  if (status != 0) {
    throw std::domain_error("a cell rule output is not finite");
  }
}

}  // namespace microsimulator::detail

#include <cmath>
#include <cstddef>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include "core/cell_weights.hpp"
#include "core/parallel.hpp"
#include "cpu/cpu_cell_weights.hpp"
#include "cpu/rate_interpreter.hpp"
#include "microsimulator/cell_rules.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {
namespace {

// Cells handed to one thread at a time.
constexpr std::size_t cell_grain = 256;

}  // namespace

std::vector<float> evaluate_cell_rules_cpu(const WorldState& state, const SignalGrid* grid,
                                           std::span<const FluidContact> contacts,
                                           const CellRulePlan& plan) {
  validate_cell_rules(state, grid, contacts, plan);
  const auto output_count = plan.outputs().size();
  std::vector<float> result(state.size() * output_count);
  if (result.empty()) {
    return result;
  }

  const auto geometry = state.geometry_state();
  const auto attributes = state.cell_attributes();
  const auto species = state.species_state();
  const auto properties = state.property_state();
  const auto instructions = plan.instructions();
  const auto outputs = plan.outputs();
  // A plan that samples no signal runs wherever its cells are, with or
  // without a grid around them.
  const auto signal_count = plan.reads_signals() ? plan.signal_count() : 0;
  std::optional<detail::CellWeights> weights;
  if (signal_count != 0) {
    weights.emplace(detail::plan_exchange(grid->spec(), contacts, geometry.radii),
                    grid->spec().obstacles);
  }
  detail::parallel_for(state.size(), cell_grain, [&](std::size_t begin, std::size_t end) {
    std::vector<float> sampled(signal_count);
    std::vector<float> workspace(instructions.size());
    for (std::size_t cell = begin; cell < end; ++cell) {
      if (signal_count != 0) {
        weights->read_signals(cell, grid->levels(), sampled);
      }
      const detail::RateInputs inputs{
          .species = species.levels.subspan(cell * species.species_count, species.species_count),
          .signals = sampled,
          .properties = properties.values.subspan(cell * properties.property_count,
                                                  properties.property_count),
          .geometry = geometry,
          .attributes = attributes,
          .cell = cell,
          .volume = effective_cell_volume(geometry.lengths[cell] + state.compressions()[cell],
                                          geometry.radii[cell]),
          .volume_change_rate = 0.0F,
      };
      for (std::size_t index = 0; index < instructions.size(); ++index) {
        workspace[index] =
            detail::evaluate_rate_instruction(instructions[index], workspace, inputs);
      }
      for (std::size_t output = 0; output < output_count; ++output) {
        const auto value = workspace[outputs[output]];
        if (!std::isfinite(value)) {
          throw std::domain_error("cell rule output " + std::to_string(output) + " is not finite");
        }
        result[(cell * output_count) + output] = value;
      }
    }
  });
  return result;
}

}  // namespace microsimulator

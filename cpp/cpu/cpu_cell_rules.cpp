#include <cmath>
#include <cstddef>
#include <stdexcept>
#include <string>
#include <vector>

#include "core/parallel.hpp"
#include "cpu/rate_interpreter.hpp"
#include "microsimulator/cell_rules.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {
namespace {

// Cells handed to one thread at a time.
constexpr std::size_t cell_grain = 256;

}  // namespace

void validate_cell_rule_samples(const WorldState& state, const SignalGrid& grid) {
  const auto geometry = state.geometry_state();
  const auto& spec = grid.spec();
  detail::parallel_for(state.size(), cell_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t cell = begin; cell < end; ++cell) {
      const auto stencil = signal_grid_stencil(
          spec, {geometry.position_x[cell], geometry.position_y[cell], geometry.position_z[cell]});
      if (stencil.entirely_solid) {
        throw std::invalid_argument("signal sample position is inside a grid obstacle");
      }
    }
  });
}

std::vector<float> evaluate_cell_rules_cpu(const WorldState& state, const SignalGrid* grid,
                                           const CellRulePlan& plan) {
  validate_cell_rules(state, grid, plan);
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
  detail::parallel_for(state.size(), cell_grain, [&](std::size_t begin, std::size_t end) {
    std::vector<float> sampled(signal_count);
    std::vector<float> workspace(instructions.size());
    for (std::size_t cell = begin; cell < end; ++cell) {
      if (signal_count != 0) {
        const auto& spec = grid->spec();
        const auto levels = grid->levels();
        const auto site_count = spec.site_count();
        const auto stencil = signal_grid_stencil(
            spec,
            {geometry.position_x[cell], geometry.position_y[cell], geometry.position_z[cell]});
        if (stencil.entirely_solid) {
          throw std::invalid_argument("signal sample position is inside a grid obstacle");
        }
        for (std::size_t signal = 0; signal < signal_count; ++signal) {
          float value = 0.0F;
          for (std::size_t entry = 0; entry < stencil.count; ++entry) {
            value += stencil.weights[entry] * levels[(signal * site_count) + stencil.sites[entry]];
          }
          sampled[signal] = value;
        }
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

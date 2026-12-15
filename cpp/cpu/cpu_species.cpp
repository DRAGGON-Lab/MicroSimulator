#include <algorithm>
#include <cmath>
#include <cstddef>
#include <stdexcept>
#include <string>
#include <vector>

#include "core/parallel.hpp"
#include "cpu/rate_interpreter.hpp"
#include "microsimulator/species.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {
namespace {

// Cells handed to one thread at a time.
constexpr std::size_t cell_grain = 256;

}  // namespace

void advance_species_cpu(WorldState& state, const SpeciesRatePlan& plan,
                         std::span<const float> previous_lengths, std::span<const float> increments,
                         float dt) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("species time step must be finite and non-negative");
  }
  state.validate();
  plan.validate();
  if (plan.species_count() != state.species_count()) {
    throw std::invalid_argument("species rate plan and world state species counts disagree");
  }
  if (previous_lengths.size() != state.size() || increments.size() != state.size()) {
    throw std::invalid_argument("previous cell lengths and world state cell counts disagree");
  }
  if (state.empty() || state.species_count() == 0) {
    return;
  }
  if (!std::ranges::all_of(previous_lengths,
                           [](float value) { return std::isfinite(value) && value >= 0.0F; })) {
    throw std::invalid_argument("previous cell lengths must be finite and non-negative");
  }

  const auto geometry = state.geometry_state();
  const auto attributes = state.cell_attributes();
  auto species_state = state.species_state();
  const auto species_count = state.species_count();
  const auto instructions = plan.instructions();
  std::vector<float> next_levels(species_state.levels.begin(), species_state.levels.end());
  detail::parallel_for(state.size(), cell_grain, [&](std::size_t begin, std::size_t end) {
    std::vector<float> workspace(instructions.size());
    for (std::size_t cell = begin; cell < end; ++cell) {
      const auto radius = geometry.radii[cell];
      const auto previous_volume = effective_cell_volume(previous_lengths[cell], radius);
      const auto balance =
          material_balance(previous_lengths[cell], increments[cell], geometry.radii[cell]);
      const auto dilution = previous_volume / balance.volume;
      const auto cell_species = std::span(next_levels).subspan(cell * species_count, species_count);
      for (auto& level : cell_species) {
        level *= dilution;
      }

      const detail::RateInputs inputs{
          .species = cell_species,
          .signals = {},
          .properties = {},
          .geometry = geometry,
          .attributes = attributes,
          .cell = cell,
          .volume = balance.volume,
          .volume_change_rate = dt == 0.0F ? 0.0F : balance.added / dt,
      };
      for (std::size_t index = 0; index < instructions.size(); ++index) {
        workspace[index] =
            detail::evaluate_rate_instruction(instructions[index], workspace, inputs);
        if (!std::isfinite(workspace[index])) {
          throw std::domain_error("species rate instruction " + std::to_string(index) +
                                  " produced a non-finite value");
        }
      }
      for (std::size_t species = 0; species < species_count; ++species) {
        cell_species[species] += dt * workspace[plan.outputs()[species]];
        if (!std::isfinite(cell_species[species])) {
          throw std::domain_error("species Euler update produced a non-finite level");
        }
      }
    }
  });
  std::ranges::copy(next_levels, species_state.levels.begin());
}

}  // namespace microsimulator

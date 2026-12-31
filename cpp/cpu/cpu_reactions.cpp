#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <stdexcept>
#include <vector>

#include "core/cell_weights.hpp"
#include "core/parallel.hpp"
#include "core/random.hpp"
#include "core/reaction_launch.hpp"
#include "core/shared_constants.hpp"
#include "cpu/cpu_cell_weights.hpp"
#include "cpu/rate_interpreter.hpp"
#include "microsimulator/reactions.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {
namespace {

// Cells handed to one thread at a time.
constexpr std::size_t cell_grain = 64;

// A word of 32 random bits: the upper half of a number of SplitMix64's
// sequence, whose place in it is `index`.
[[nodiscard]] std::uint32_t reaction_word(std::uint64_t stream, std::uint32_t index) {
  return static_cast<std::uint32_t>(
      detail::mix(stream + (std::uint64_t{index} * 0x9E3779B97F4A7C15ULL)) >> 32U);
}

// A draw from the exponential distribution of rate one, by von Neumann's
// comparison of uniform draws. `words` moves past the words it uses.
[[nodiscard]] float reaction_wait(std::uint64_t stream, std::uint32_t& words) {
  for (float whole = 0.0F;; whole += 1.0F) {
    const auto first = reaction_word(stream, words++);
    auto last = first;
    bool odd = true;
    for (;;) {
      const auto next = reaction_word(stream, words++);
      if (next >= last) {
        break;
      }
      last = next;
      odd = !odd;
    }
    if (odd) {
      return whole + ((static_cast<float>(first) + 0.5F) * 0x1p-32F);
    }
  }
}

}  // namespace

void advance_reactions_cpu(WorldState& state, const SignalGrid* grid,
                           std::span<const FluidContact> contacts, const ReactionPlan& plan,
                           std::span<const std::uint64_t> streams, float dt) {
  validate_reactions(state, grid, contacts, plan, streams, dt);
  const auto& propensities = plan.propensities();
  const auto geometry = state.geometry_state();
  const auto attributes = state.cell_attributes();
  const auto species = state.species_state();
  auto properties = state.property_state();
  const auto instructions = propensities.instructions();
  const auto outputs = propensities.outputs();
  const auto changes = plan.changes();
  const auto ends = plan.change_ends();
  const auto signal_count = propensities.reads_signals() ? propensities.signal_count() : 0;
  std::optional<detail::CellWeights> weights;
  if (signal_count != 0) {
    weights.emplace(detail::plan_exchange(grid->spec(), contacts, geometry.radii),
                    grid->spec().obstacles);
  }
  std::vector<float> next(properties.values.begin(), properties.values.end());
  detail::parallel_for(state.size(), cell_grain, [&](std::size_t begin, std::size_t end) {
    std::vector<float> sampled(signal_count);
    std::vector<float> workspace(instructions.size());
    std::vector<float> rates(plan.size());
    for (std::size_t cell = begin; cell < end; ++cell) {
      if (signal_count != 0) {
        weights->read_signals(cell, grid->levels(), sampled);
      }
      const auto counts =
          std::span(next).subspan(cell * properties.property_count, properties.property_count);
      const detail::RateInputs inputs{
          .species = species.levels.subspan(cell * species.species_count, species.species_count),
          .signals = sampled,
          .properties = counts,
          .geometry = geometry,
          .attributes = attributes,
          .cell = cell,
          .volume = effective_cell_volume(geometry.lengths[cell] + state.compressions()[cell],
                                          geometry.radii[cell]),
          .volume_change_rate = 0.0F,
      };
      const auto changes_of = [&](std::size_t reaction) {
        const auto first = reaction == 0 ? 0 : ends[reaction - 1];
        return changes.subspan(first, ends[reaction] - first);
      };

      std::uint32_t words = 0;
      float left = dt;
      for (std::size_t start = 0; left > 0.0F; start = plan.first_changing()) {
        for (auto index = start; index < instructions.size(); ++index) {
          workspace[index] =
              detail::evaluate_rate_instruction(instructions[index], workspace, inputs);
        }
        float total = 0.0F;
        for (std::size_t reaction = 0; reaction < rates.size(); ++reaction) {
          const auto allowed =
              std::ranges::all_of(changes_of(reaction), [&](const CountChange& change) {
                return counts[change.property] + change.amount >= 0.0F;
              });
          const auto stated = workspace[outputs[reaction]];
          if (!std::isfinite(stated)) {
            static_cast<void>(detail::reactions_unfinished(MS_REACTION_NOT_FINITE));
          }
          rates[reaction] = allowed && stated > 0.0F ? stated : 0.0F;
          total += rates[reaction];
        }
        if (!(total > 0.0F)) {
          break;
        }
        if (!(total * dt <= shared::reactions_per_step)) {
          static_cast<void>(detail::reactions_unfinished(MS_REACTION_TOO_MANY));
        }
        left -= reaction_wait(streams[cell], words) / total;
        if (!(left > 0.0F)) {
          break;
        }
        const auto drawn =
            static_cast<float>(reaction_word(streams[cell], words++)) * 0x1p-32F * total;
        std::size_t chosen = 0;
        float sum = 0.0F;
        for (std::size_t reaction = 0; reaction < rates.size(); ++reaction) {
          if (rates[reaction] > 0.0F) {
            chosen = reaction;
            sum += rates[reaction];
            if (drawn < sum) {
              break;
            }
          }
        }
        for (const auto& change : changes_of(chosen)) {
          counts[change.property] += change.amount;
          if (counts[change.property] >= shared::largest_molecule_count) {
            static_cast<void>(detail::reactions_unfinished(MS_REACTION_TOO_LARGE));
          }
        }
      }
    }
  });
  std::ranges::copy(next, properties.values.begin());
}

}  // namespace microsimulator

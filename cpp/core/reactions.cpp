#include "microsimulator/reactions.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <utility>

#include "microsimulator/world_state.hpp"

namespace microsimulator {

ReactionPlan::ReactionPlan(const CellRulePlan& propensities,
                           const std::vector<std::vector<CountChange>>& changes) {
  if (changes.size() != propensities.outputs().size()) {
    throw std::invalid_argument("a reaction plan needs one set of changes per propensity");
  }
  std::vector<bool> counted(propensities.property_count(), false);
  for (const auto& reaction : changes) {
    for (const auto& change : reaction) {
      if (change.property >= counted.size()) {
        throw std::invalid_argument("a reaction changes an unknown property");
      }
      if (!std::isfinite(change.amount) || change.amount != std::round(change.amount)) {
        throw std::invalid_argument("a reaction changes a count by a whole number");
      }
      counted[change.property] = true;
      changes_.push_back(change);
    }
    if (changes_.size() > std::numeric_limits<std::uint32_t>::max()) {
      throw std::overflow_error("reaction changes exceed the uint32 index space");
    }
    change_ends_.push_back(static_cast<std::uint32_t>(changes_.size()));
  }

  const auto given = propensities.instructions();
  std::vector<bool> changing(given.size(), false);
  for (std::size_t index = 0; index < given.size(); ++index) {
    const auto& instruction = given[index];
    const auto operands = rate_operand_count(instruction.operation);
    changing[index] = (instruction.operation == RateOp::property && counted[instruction.first]) ||
                      (operands > 0 && changing[instruction.first]) ||
                      (operands > 1 && changing[instruction.second]) ||
                      (operands > 2 && changing[instruction.third]);
  }
  std::vector<std::uint32_t> places(given.size());
  std::vector<RateInstruction> ordered;
  ordered.reserve(given.size());
  for (const bool last : {false, true}) {
    if (last) {
      first_changing_ = ordered.size();
    }
    for (std::size_t index = 0; index < given.size(); ++index) {
      if (changing[index] != last) {
        continue;
      }
      auto instruction = given[index];
      const auto operands = rate_operand_count(instruction.operation);
      if (operands > 0) {
        instruction.first = places[instruction.first];
      }
      if (operands > 1) {
        instruction.second = places[instruction.second];
      }
      if (operands > 2) {
        instruction.third = places[instruction.third];
      }
      places[index] = static_cast<std::uint32_t>(ordered.size());
      ordered.push_back(instruction);
    }
  }
  std::vector<std::uint32_t> outputs;
  for (const auto output : propensities.outputs()) {
    outputs.push_back(places[output]);
  }
  propensities_ =
      CellRulePlan(propensities.species_count(), propensities.signal_count(),
                   propensities.property_count(), std::move(ordered), std::move(outputs));
}

void validate_reactions(const WorldState& state, const SignalGrid* grid,
                        std::span<const FluidContact> contacts, const ReactionPlan& plan,
                        std::span<const std::uint64_t> streams, float dt) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("reaction step must be finite and non-negative");
  }
  if (streams.size() != state.size()) {
    throw std::invalid_argument("reactions need one random stream per cell");
  }
  validate_cell_rules(state, grid, contacts, plan.propensities());
}

}  // namespace microsimulator

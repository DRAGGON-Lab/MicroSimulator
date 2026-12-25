#pragma once

#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "microsimulator/cell_rules.hpp"

namespace microsimulator {

class SignalGrid;
class WorldState;

// What one occurrence of a reaction adds to a property that counts molecules.
struct CountChange {
  std::uint32_t property{0};
  float amount{0.0F};
};

// Reactions among molecules that a cell holds in whole numbers, one property
// for each kind. Output `k` of `propensities` is the probability per unit time
// that reaction `k` happens next, and `changes[k]` is what it does. A reaction
// that would take a count below zero does not happen, and neither does one of
// a negative propensity.
class ReactionPlan {
 public:
  ReactionPlan() = default;
  ReactionPlan(const CellRulePlan& propensities,
               const std::vector<std::vector<CountChange>>& changes);

  // The propensities, with the instructions that no reaction changes the
  // value of before those that one may.
  [[nodiscard]] const CellRulePlan& propensities() const noexcept {
    return propensities_;
  }
  // The first instruction whose value a reaction may change.
  [[nodiscard]] std::size_t first_changing() const noexcept {
    return first_changing_;
  }
  // The changes of all reactions in order, and where those of each end.
  [[nodiscard]] std::span<const CountChange> changes() const noexcept {
    return changes_;
  }
  [[nodiscard]] std::span<const std::uint32_t> change_ends() const noexcept {
    return change_ends_;
  }
  [[nodiscard]] std::size_t size() const noexcept {
    return change_ends_.size();
  }

 private:
  CellRulePlan propensities_;
  std::size_t first_changing_{0};
  std::vector<CountChange> changes_;
  std::vector<std::uint32_t> change_ends_;
};

// Checks a step of reactions: the plan fits the state and the grid, there is
// one stream per cell, and the step is finite and not negative.
void validate_reactions(const WorldState& state, const SignalGrid* grid,
                        std::span<const FluidContact> contacts, const ReactionPlan& plan,
                        std::span<const std::uint64_t> streams, float dt);

// Plays every cell's reactions out over `dt`, one at a time, while all but the
// counts holds still. Each cell draws its random numbers from its own stream.
// A step that throws changes nothing.
void advance_reactions_cpu(WorldState& state, const SignalGrid* grid,
                           std::span<const FluidContact> contacts, const ReactionPlan& plan,
                           std::span<const std::uint64_t> streams, float dt);

}  // namespace microsimulator

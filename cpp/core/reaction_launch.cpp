#include "core/reaction_launch.hpp"

#include <stdexcept>

namespace microsimulator::detail {

ReactionLaunch plan_reactions(const WorldState& state, const SignalGrid* grid,
                              std::span<const FluidContact> contacts, const ReactionPlan& plan,
                              std::span<const std::uint64_t> streams, float dt) {
  validate_reactions(state, grid, contacts, plan, streams, dt);
  ReactionLaunch launch;
  launch.rules = plan_cell_rules(state, grid, contacts, plan.propensities());
  launch.data = {
      .dt = dt,
      .first_changing = static_cast<std::uint32_t>(plan.first_changing()),
      .padding0 = 0,
      .padding1 = 0,
  };
  launch.change_ends = plan.change_ends();
  for (const auto& change : plan.changes()) {
    launch.changes.push_back({.property = change.property, .amount = change.amount});
  }
  launch.streams = streams;
  launch.progress.assign(state.size(), {.left = dt, .words = 0});
  return launch;
}

bool reactions_unfinished(std::uint32_t status) {
  if ((status & MS_REACTION_NOT_FINITE) != 0) {
    throw std::domain_error("the propensity of a reaction is not finite");
  }
  if ((status & MS_REACTION_TOO_MANY) != 0) {
    throw std::domain_error("a cell has too many reactions to play out in one step");
  }
  if ((status & MS_REACTION_TOO_LARGE) != 0) {
    throw std::domain_error("a count of molecules is too large to count by ones");
  }
  return (status & MS_REACTION_UNFINISHED) != 0;
}

}  // namespace microsimulator::detail

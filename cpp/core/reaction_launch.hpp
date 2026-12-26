#pragma once

#include <cstdint>
#include <span>
#include <vector>

#include "core/cell_rule_launch.hpp"
#include "core/device_types.hpp"
#include "microsimulator/reactions.hpp"

namespace microsimulator::detail {

// What a device needs to play reactions out: the propensities' launch, what
// each reaction changes, and where each cell stands in its step.
struct ReactionLaunch {
  CellRuleLaunch rules;
  device::ReactionData data{};
  std::span<const std::uint32_t> change_ends;
  std::vector<device::CountChange> changes;
  std::span<const std::uint64_t> streams;
  std::vector<device::ReactionProgress> progress;
};

// Validates a step of reactions and lays out its launch. Throws what the CPU
// step throws for the same inputs.
[[nodiscard]] ReactionLaunch plan_reactions(const WorldState& state, const SignalGrid* grid,
                                            std::span<const FluidContact> contacts,
                                            const ReactionPlan& plan,
                                            std::span<const std::uint64_t> streams, float dt);

// Whether a device has to launch its kernel again to finish the step. Throws
// when the device reports a step that cannot be played out.
[[nodiscard]] bool reactions_unfinished(std::uint32_t status);

}  // namespace microsimulator::detail

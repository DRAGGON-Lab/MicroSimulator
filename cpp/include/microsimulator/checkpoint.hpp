#pragma once

#include <cstdint>
#include <optional>

#include "microsimulator/constraints.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {

inline constexpr std::uint32_t checkpoint_schema_version = 8;

struct SimulationCheckpoint {
  std::uint32_t schema_version{checkpoint_schema_version};
  double time{0.0};
  WorldStateCheckpoint world;
  ConstraintSetCheckpoint constraints;
  std::optional<SignalGridCheckpoint> signal_grid;

  void validate() const;
};

}  // namespace microsimulator

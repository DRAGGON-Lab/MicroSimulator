#pragma once

#include <optional>

#include "microsimulator/constraints.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {

struct SimulationCheckpoint {
  double time{0.0};
  WorldStateCheckpoint world;
  ConstraintSetCheckpoint constraints;
  std::optional<SignalGridCheckpoint> signal_grid;

  void validate() const;
};

}  // namespace microsimulator

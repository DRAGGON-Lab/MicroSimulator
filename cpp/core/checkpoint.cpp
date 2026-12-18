#include "microsimulator/checkpoint.hpp"

#include <cmath>
#include <stdexcept>

namespace microsimulator {

void SimulationCheckpoint::validate() const {
  if (schema_version != checkpoint_schema_version) {
    throw std::invalid_argument("unsupported MicroSimulator checkpoint schema version");
  }
  if (!std::isfinite(time) || time < 0.0) {
    throw std::invalid_argument("checkpoint time must be finite and non-negative");
  }
  world.validate();
  constraints.validate();
  if (signal_grid.has_value()) {
    signal_grid->validate();
  }
}

}  // namespace microsimulator

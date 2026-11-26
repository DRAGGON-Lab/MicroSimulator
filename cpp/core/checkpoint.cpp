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
  if (growth_law != GrowthLaw::centerline && growth_law != GrowthLaw::biomass)
    throw std::invalid_argument("invalid checkpoint growth law");
  if (nutrient_growth) {
    nutrient_growth->validate();
    if (growth_law != GrowthLaw::biomass || coupled_rate_plan || !signal_grid ||
        nutrient_growth->signal >= signal_grid->spec.signal_count ||
        (signal_grid->spec.integration != SignalIntegrationKind::backward_euler ||
         signal_grid->spec.advection_scheme != SignalAdvectionKind::upwind))
      throw std::invalid_argument("incompatible checkpoint nutrient growth configuration");
  }
  world.validate();
  constraints.validate();
  species_rate_plan.validate();
  if (species_rate_plan.species_count() != world.species_count) {
    throw std::invalid_argument("checkpoint rate plan and world species counts disagree");
  }
  if (signal_grid.has_value()) {
    signal_grid->validate();
  }
  if (coupled_rate_plan.has_value()) {
    coupled_rate_plan->validate();
    if (!signal_grid.has_value()) {
      throw std::invalid_argument("checkpoint coupled rate plan requires a signal grid");
    }
    if (coupled_rate_plan->species_count() != world.species_count ||
        coupled_rate_plan->signal_count() != signal_grid->spec.signal_count) {
      throw std::invalid_argument("checkpoint coupled rate plan counts disagree with state");
    }
  }
}

}  // namespace microsimulator

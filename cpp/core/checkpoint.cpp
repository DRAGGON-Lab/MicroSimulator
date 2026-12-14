#include "microsimulator/checkpoint.hpp"

#include <algorithm>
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
  for (const auto& link : world.links) {
    if (link.surface == 0) continue;
    const auto holds = [&](const auto& surfaces, ExternalConstraintKind kind) {
      auto it = std::ranges::lower_bound(surfaces, link.surface, {},
                                         [](const auto& surface) { return surface.id; });
      if (it == surfaces.end() || it->id != link.surface) return false;
      auto region = ConstraintRegion::outside;
      if constexpr (requires { it->allowed_region; }) region = it->allowed_region;
      if (link.face >= adhesion_face_count(kind, region))
        throw std::invalid_argument("checkpoint link names an invalid surface face");
      return true;
    };
    if (!holds(constraints.planes, ExternalConstraintKind::plane) &&
        !holds(constraints.spheres, ExternalConstraintKind::sphere) &&
        !holds(constraints.boxes, ExternalConstraintKind::box) &&
        !holds(constraints.cylinders, ExternalConstraintKind::cylinder))
      throw std::invalid_argument("checkpoint link names a missing surface");
  }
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

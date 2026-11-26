#pragma once

#include "microsimulator/backend.hpp"

namespace microsimulator::detail {

struct NutrientReservation {
  FootprintMatrix cells, sites;
  std::vector<float> capacity, activity, reserved, allowed_gain;
  std::size_t offset{};
  std::string transport_solver;
  SignalSolveReport report;
};

// Step the field on a temporary grid so a failed transport or contact solve
// leaves the original model, time and reservoir configuration intact.
NutrientReservation reserve_nutrient(const WorldState& world, SignalGrid& field,
                                     ComputeBackend& backend, const NutrientGrowth& model,
                                     std::span<const float> previous, std::span<float> targets,
                                     float dt);
NutrientReport settle_nutrient(const NutrientReservation& reservation, SignalGrid& field,
                               ComputeBackend& backend, std::span<const float> previous,
                               std::span<float> lengths, float dt);

}  // namespace microsimulator::detail

#pragma once

#include <cstdint>
#include <string>
#include <vector>

#include "microsimulator/signals.hpp"

namespace microsimulator {

enum class GrowthLaw : std::uint8_t { centerline, biomass };

// Concentration is in the grid's units. Yield is biochemical cell volume
// per unit of substrate amount (one concentration unit times one grid volume).
struct NutrientGrowth {
  std::uint32_t signal{0};
  float half_saturation{1.0F};
  float yield_volume{1.0F};
  void validate() const;
};

struct NutrientReport {
  std::string transport_solver;
  SignalSolveReport correction_solve;
  std::vector<float> transport_nutrient_levels;
  double reserved_amount{}, consumed_amount{}, refunded_amount{};
};

// Sparse footprint operator, stored in both directions so each worker owns
// an output and competing rods share a site independently of execution order.
struct FootprintMatrix {
  std::vector<std::uint32_t> offsets{0};
  std::vector<std::uint32_t> columns;
  std::vector<float> weights;
};

}  // namespace microsimulator

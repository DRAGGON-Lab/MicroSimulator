#pragma once

#include <array>
#include <cmath>
#include <cstdint>

#include "microsimulator/strain.hpp"
#include "microsimulator/types.hpp"

namespace microsimulator::detail {

// The axis of a daughter whose parent points along `parent`, from a vector
// `draw` that points every way alike. It is zero where `draw` gives none.
[[nodiscard]] inline Vec3 daughter_axis(DivisionAxis axis, Vec3 parent,
                                        std::array<double, 3> draw) noexcept {
  if (axis == DivisionAxis::same) {
    return parent;
  }
  if (axis == DivisionAxis::across) {
    const auto along = (draw[0] * parent.x) + (draw[1] * parent.y) + (draw[2] * parent.z);
    draw[0] -= along * parent.x;
    draw[1] -= along * parent.y;
    draw[2] -= along * parent.z;
  }
  const auto length = std::hypot(draw[0], draw[1], draw[2]);
  if (!(length > 0.0)) {
    return {0.0F, 0.0F, 0.0F};
  }
  return {static_cast<float>(draw[0] / length), static_cast<float>(draw[1] / length),
          static_cast<float>(draw[2] / length)};
}

// How many of `held` molecules go to a daughter whose share of the biomass is
// `share`, from a number that `draw` gives evenly in [0, 1) for each.
template <typename Draw>
[[nodiscard]] std::uint64_t dealt(std::uint64_t held, double share, Draw&& draw) {
  std::uint64_t taken = 0;
  for (std::uint64_t molecule = 0; molecule < held; ++molecule) {
    taken += draw() < share ? 1 : 0;
  }
  return taken;
}

}  // namespace microsimulator::detail

#pragma once

#include <array>
#include <cmath>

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

}  // namespace microsimulator::detail

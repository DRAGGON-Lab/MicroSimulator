#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>

#include "microsimulator/rate_plan.hpp"
#include "microsimulator/types.hpp"

namespace microsimulator::detail {

// How many particles a cell owes over a step in which it sheds `share` of its
// biomass, by the biomass of one.
[[nodiscard]] inline double particles_owed(double share, float length, float radius,
                                           float particle_radius) noexcept {
  return share * static_cast<double>(effective_cell_volume(length, radius)) /
         static_cast<double>(effective_cell_volume(0.0F, particle_radius));
}

// One of the two whole numbers about `owed`, and `owed` on average, from a
// number drawn evenly from [0, 1).
[[nodiscard]] inline std::uint64_t particles_shed(double owed, double draw) noexcept {
  return static_cast<std::uint64_t>(std::floor(owed + draw));
}

// Where a particle starts, touching the cell that sheds it. The height along
// the cell's axis comes from a number drawn evenly from [0, 1), and the way
// out from the axis from a vector `way` that points every way alike. Every
// part of the cell's surface is then as likely as its area.
[[nodiscard]] inline Vec3 shed_place(Vec3 center, Vec3 axis, float length, float radius,
                                     float particle_radius, double height_draw,
                                     std::array<double, 3> way) noexcept {
  const std::array<double, 3> along{axis.x, axis.y, axis.z};
  const auto reach = static_cast<double>(radius) + particle_radius;
  const auto half = 0.5 * static_cast<double>(length);
  const auto height = ((2.0 * height_draw) - 1.0) * (half + reach);
  const auto beyond = std::max(std::abs(height) - half, 0.0);
  const auto width = std::sqrt(std::max((reach * reach) - (beyond * beyond), 0.0));
  const auto shared = (way[0] * along[0]) + (way[1] * along[1]) + (way[2] * along[2]);
  for (std::size_t component = 0; component < 3; ++component) {
    way[component] -= shared * along[component];
  }
  const auto across = std::hypot(way[0], way[1], way[2]);
  const auto out = across > 0.0 ? width / across : 0.0;
  return {static_cast<float>(center.x + (height * along[0]) + (out * way[0])),
          static_cast<float>(center.y + (height * along[1]) + (out * way[1])),
          static_cast<float>(center.z + (height * along[2]) + (out * way[2]))};
}

}  // namespace microsimulator::detail

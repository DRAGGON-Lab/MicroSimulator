#pragma once

#include <algorithm>

namespace microsimulator::detail {

// How much a particle hinders a solute that diffuses inside it `inside` times
// as fast as in the medium.
[[nodiscard]] constexpr double hindrance(double inside) noexcept {
  return (1.0 - inside) / (2.0 + inside);
}

// The share of the diffusivity that a site keeps, after Maxwell. `hindered` is
// the sum of the hindrances of the cells in it times their volume fractions,
// and `fraction` the sum of those fractions. Cells that overfill a site fill it
// in proportion to their volumes.
[[nodiscard]] inline float crowded_diffusivity(double hindered, double fraction) noexcept {
  const auto sum = hindered / std::max(fraction, 1.0);
  return static_cast<float>(std::clamp((1.0 - (2.0 * sum)) / (1.0 + sum), 0.0, 1.0));
}

}  // namespace microsimulator::detail

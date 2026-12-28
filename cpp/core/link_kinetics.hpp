#pragma once

#include <cmath>

#include "core/random.hpp"

namespace microsimulator::detail {

// The contact solve resolves a force at its bound to within rounding.
[[nodiscard]] inline bool ruptured(float tension, float strength) {
  return tension >= 0.999F * strength;
}

// Bell release rate at the load borne by one link.
[[nodiscard]] inline float release_rate(float unloaded, float force, float scale) {
  return unloaded > 0 && scale > 0 ? unloaded * std::exp(force / scale) : unloaded;
}

[[nodiscard]] inline float chance(float rate, float dt) {
  return rate > 0.0F ? -std::expm1(-rate * dt) : 0.0F;
}

// How many of `trials` independent events of probability `probability`
// happen, from the draws of `key` on.
[[nodiscard]] inline std::uint32_t happen(std::uint32_t trials, float probability, DrawKey key) {
  std::uint32_t count = 0;
  for (std::uint32_t trial = 0; trial < trials; ++trial, ++key.index) {
    count += draw_unit(key) < static_cast<double>(probability) ? 1U : 0U;
  }
  return count;
}

}  // namespace microsimulator::detail

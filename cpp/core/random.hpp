#pragma once

#include <array>
#include <cmath>
#include <cstdint>
#include <numbers>

#include "microsimulator/strain.hpp"

// The random draws of a model. A draw is a pure function of the model's seed
// and of what it is for: the cell it concerns, the step it happens in, its
// purpose, and its position among the draws of that purpose. No state is
// carried from one draw to the next, so a draw is the same whatever order the
// cells are visited in, however many threads run, and on every backend, and
// a model resumes on the same stream from its seed alone.
namespace microsimulator::detail {

enum class DrawPurpose : std::uint32_t {
  division_length = 1,
  jitter = 2,
  inheritance = 3,
  partition = 4,
  transition = 5,
  founder = 6,
  link_release = 7,
  link_binding = 8,
  division_fraction = 9,
  division_axis = 10,
  tumble = 11,
  reaction = 12,
  share = 13,
  shedding = 14,
  anchor = 15,
  cell_release = 16,
  cell_binding = 17,
  eps_fragment = 18,
};

struct DrawKey {
  std::uint64_t seed{0};
  std::uint64_t cell{0};
  std::uint64_t step{0};
  DrawPurpose purpose{DrawPurpose::founder};
  std::uint32_t index{0};
};

// The finalizer of SplitMix64, a bijection on 64-bit words that changes
// about half of its output bits for any one input bit.
[[nodiscard]] constexpr std::uint64_t mix(std::uint64_t value) noexcept {
  value += 0x9E3779B97F4A7C15ULL;
  value = (value ^ (value >> 30U)) * 0xBF58476D1CE4E5B9ULL;
  value = (value ^ (value >> 27U)) * 0x94D049BB133111EBULL;
  return value ^ (value >> 31U);
}

[[nodiscard]] constexpr std::uint64_t draw_bits(const DrawKey& key) noexcept {
  auto state = mix(key.seed);
  state = mix(state ^ key.cell);
  state = mix(state ^ key.step);
  state = mix(state ^ ((static_cast<std::uint64_t>(key.purpose) << 32U) | key.index));
  return state;
}

// Evenly in [0, 1).
[[nodiscard]] constexpr double draw_unit(const DrawKey& key) noexcept {
  return static_cast<double>(draw_bits(key) >> 11U) * 0x1.0p-53;
}

// From the standard normal distribution. It uses the draw at `key.index` and
// the one after it.
[[nodiscard]] inline double draw_normal(DrawKey key) noexcept {
  // One minus a value in [0, 1) is in (0, 1], whose logarithm is finite.
  const auto radius = std::sqrt(-2.0 * std::log(1.0 - draw_unit(key)));
  ++key.index;
  return radius * std::cos(2.0 * std::numbers::pi * draw_unit(key));
}

// A vector of length one that points every way alike, or every way in the x/y
// plane. It uses the draw at `key.index` and the one after it.
[[nodiscard]] inline std::array<double, 3> draw_direction(DrawKey key, bool planar) noexcept {
  const auto angle = 2.0 * std::numbers::pi * draw_unit(key);
  if (planar) {
    return {std::cos(angle), std::sin(angle), 0.0};
  }
  ++key.index;
  const auto height = (2.0 * draw_unit(key)) - 1.0;
  const auto width = std::sqrt(1.0 - (height * height));
  return {width * std::cos(angle), width * std::sin(angle), height};
}

// A draw from a distribution. It uses up to two consecutive indices.
[[nodiscard]] inline float draw(const Distribution& distribution, const DrawKey& key) noexcept {
  double value = static_cast<double>(distribution.first);
  if (distribution.kind == Distribution::Kind::uniform) {
    value += (static_cast<double>(distribution.second) - value) * draw_unit(key);
  } else if (distribution.kind == Distribution::Kind::normal) {
    value += static_cast<double>(distribution.second) * draw_normal(key);
  }
  const auto bounded = std::fmin(std::fmax(value, static_cast<double>(distribution.minimum)),
                                 static_cast<double>(distribution.maximum));
  return static_cast<float>(bounded);
}

}  // namespace microsimulator::detail

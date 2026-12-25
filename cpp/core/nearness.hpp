#pragma once

#include <algorithm>

namespace microsimulator::detail {

// How much of its full rate something that happens on touch has across a gap:
// all of it where the two touch or overlap, falling in a line to none at
// `reach`. With no reach it happens on touch alone.
[[nodiscard]] inline double nearness(float gap, float reach) noexcept {
  if (gap <= 0.0F) {
    return 1.0;
  }
  return reach > 0.0F ? std::max(1.0 - (static_cast<double>(gap) / reach), 0.0) : 0.0;
}

}  // namespace microsimulator::detail

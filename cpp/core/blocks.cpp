#include "core/blocks.hpp"

#include <algorithm>
#include <utility>

namespace microsimulator::detail {

Blocks::Blocks(std::vector<Block> rooms, std::vector<Block> solids) : rooms_(std::move(rooms)) {
  // The region takes a byte for each cell.
  constexpr std::size_t max_cells = std::size_t{1} << 28U;
  std::size_t cells = 1;
  for (std::size_t axis = 0; axis < 3; ++axis) {
    auto& cuts = cuts_[axis];
    for (const auto* blocks : {&rooms_, &solids}) {
      for (const auto& block : *blocks) {
        for (const auto* bound : {&block.low[axis], &block.high[axis]}) {
          if (bound->has_value()) {
            cuts.push_back(**bound);
          }
        }
      }
    }
    std::ranges::sort(cuts);
    const auto repeats = std::ranges::unique(cuts);
    cuts.erase(repeats.begin(), repeats.end());
    size_[axis] = 2 * cuts.size() + 1;
    if (size_[axis] > max_cells / cells) {
      throw CheckLimitError("the device has too many walls to check");
    }
    cells *= size_[axis];
  }
  region_.assign(cells, 0);
  for (const auto& room : rooms_) {
    fill(room, false, 1);
  }
  for (const auto& solid : solids) {
    fill(solid, true, 0);
  }
}

void Blocks::fill(const Block& block, bool sides, std::uint8_t value) {
  Cell first{};
  Cell last{};
  for (int axis = 0; axis < 3; ++axis) {
    const auto side = static_cast<std::size_t>(axis);
    const std::size_t inset = sides ? 0 : 1;
    first[side] = block.low[side].has_value() ? cell(axis, *block.low[side]) + inset : 0;
    last[side] =
        block.high[side].has_value() ? cell(axis, *block.high[side]) + 1 - inset : size_[side];
    if (first[side] >= last[side]) {
      return;
    }
  }
  for (auto z = first[2]; z < last[2]; ++z) {
    for (auto y = first[1]; y < last[1]; ++y) {
      std::fill_n(region_.begin() + static_cast<std::ptrdiff_t>(index({first[0], y, z})),
                  last[0] - first[0], value);
    }
  }
}

std::span<const Rational> Blocks::cuts_within(int axis, const Rational& low,
                                              const Rational& high) const {
  const auto& all = cuts(axis);
  const auto first = std::ranges::lower_bound(all, low);
  return {first, std::ranges::upper_bound(first, all.end(), high)};
}

std::size_t Blocks::cell(int axis, const Rational& coordinate) const {
  const auto& all = cuts(axis);
  const auto next = std::ranges::lower_bound(all, coordinate);
  const auto below = 2 * static_cast<std::size_t>(next - all.begin());
  return next != all.end() && *next == coordinate ? below + 1 : below;
}

bool Blocks::keeps(const Cell& at, int axis, bool up) const {
  const auto along = static_cast<std::size_t>(axis);
  if (at[along] % 2 == 0) {
    return true;
  }
  // Across the axis, a cell of a bound has one on each side of it.
  const auto across = (along + 1) % 3;
  const auto other = (along + 2) % 3;
  const auto reach = [&](std::size_t side) { return at[side] % 2; };
  for (auto one = at[across] - reach(across); one <= at[across] + reach(across); ++one) {
    for (auto two = at[other] - reach(other); two <= at[other] + reach(other); ++two) {
      Cell near{};
      near[across] = one;
      near[other] = two;
      const auto inside = [&](std::size_t place) {
        near[along] = place;
        return region_[index(near)] != 0;
      };
      const bool below = inside(at[along] - 1);
      const bool on = inside(at[along]);
      const bool above = inside(at[along] + 1);
      if (up ? (above && !on) || ((above || on) && !below)
             : (below && !on) || ((below || on) && !above)) {
        return false;
      }
    }
  }
  return true;
}

}  // namespace microsimulator::detail

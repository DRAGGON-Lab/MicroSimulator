#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <vector>

#include "core/rational.hpp"

// Regions made of boxes along the axes, in exact numbers. The Lean library
// defines the same in lean/MicroSimulator/Flow/Stokes/Blocks.lean. The two have
// to agree.
namespace microsimulator::detail {

// A box that may have no end on some sides.
struct Block {
  std::array<std::optional<Rational>, 3> low;
  std::array<std::optional<Rational>, 3> high;
};

// Open boxes, from which closed ones are taken. The bounds of all boxes cut
// space into cells: along each axis cell `2k + 1` is the bound `k`, and cell
// `2k` lies between the bounds `k - 1` and `k`.
class Blocks {
 public:
  using Cell = std::array<std::size_t, 3>;

  Blocks(std::vector<Block> rooms, std::vector<Block> solids);

  // The bounds along an axis, from the least to the greatest.
  [[nodiscard]] const std::vector<Rational>& cuts(int axis) const {
    return cuts_[static_cast<std::size_t>(axis)];
  }
  // Those from `low` to `high`.
  [[nodiscard]] std::span<const Rational> cuts_within(int axis, const Rational& low,
                                                      const Rational& high) const;
  // The cell of a coordinate along an axis.
  [[nodiscard]] std::size_t cell(int axis, const Rational& coordinate) const;
  // Moving up an axis, or down it, does not lead into the region near a cell.
  [[nodiscard]] bool keeps(const Cell& at, int axis, bool up) const;
  [[nodiscard]] const std::vector<Block>& rooms() const noexcept {
    return rooms_;
  }

 private:
  [[nodiscard]] std::size_t index(const Cell& at) const noexcept {
    return (at[2] * size_[1] + at[1]) * size_[0] + at[0];
  }
  // The cells of a box, with or without those of its sides.
  void fill(const Block& block, bool sides, std::uint8_t value);

  std::vector<Block> rooms_;
  std::array<std::vector<Rational>, 3> cuts_;
  Cell size_{};
  // Whether each cell is in the region.
  std::vector<std::uint8_t> region_;
};

}  // namespace microsimulator::detail

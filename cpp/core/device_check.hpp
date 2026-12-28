#pragma once

#include <array>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

#include "core/blocks.hpp"
#include "core/rational.hpp"
#include "microsimulator/environment.hpp"

// A device in exact numbers, for the check of a model: whether its ports are
// apart, whether its fluid has one depth over each place, whether its walls face
// one way, and whether there is a way through them from one port to another. The
// Lean library defines the same in Passage.lean and Facing.lean of
// lean/MicroSimulator/Document/Check, and in
// lean/MicroSimulator/Document/Format/Layout.lean. The two have to agree.
namespace microsimulator::detail {

using Span = std::pair<Rational, Rational>;

struct ExactVec {
  Rational x;
  Rational y;
  Rational z;

  [[nodiscard]] const Rational& operator[](int axis) const {
    return axis == 0 ? x : axis == 1 ? y : z;
  }
};
[[nodiscard]] ExactVec exact(const Vec3& vector);

// A quantity that changes in time: its first value, and the values it lists
// with their times.
struct ExactSchedule {
  std::vector<Rational> times;
  // The first value and those listed.
  std::vector<Rational> values;
  bool ramp{false};

  [[nodiscard]] bool operator==(const ExactSchedule&) const = default;
  [[nodiscard]] bool is_ordered() const;
};
[[nodiscard]] ExactSchedule exact_schedule(float initial, const std::vector<float>& times,
                                           const std::vector<float>& values, bool ramp);

struct ExactPort {
  int axis{1};
  bool upper{false};
  bool states_speed{false};
  ExactSchedule value;
  // What it opens along each axis.
  std::array<Span, 3> opening;
  const Port* stated{nullptr};
};

// A box or a cylinder about the z axis that keeps out the fluid, or that holds
// it.
struct ExactWall {
  ExactVec low;
  ExactVec high;
  // The radius of a cylinder.
  std::optional<Rational> radius;
  bool holds{false};
};

// The fluid of a chamber with a lattice, or of the chamber that a layout draws.
class FluidRegion {
 public:
  // Nothing for a device without a lattice, and for a layout that cannot be
  // built.
  [[nodiscard]] static std::optional<FluidRegion> of(const Device& device);

  [[nodiscard]] const std::vector<ExactPort>& ports() const noexcept {
    return ports_;
  }
  [[nodiscard]] Rational size(int axis) const {
    return top(axis) - bottom_[static_cast<std::size_t>(axis)];
  }
  // The height between the floor and the ceiling, or one if there is none.
  [[nodiscard]] Rational depth() const;
  // The most area that a port opens to the fluid.
  [[nodiscard]] Rational open_area(const ExactPort& port) const;
  // No two ports touch.
  [[nodiscard]] bool ports_are_apart() const;
  // The walls in the way of the fluid of a device with ports hang from its
  // ceiling.
  [[nodiscard]] bool has_depth() const;
  // No walls touch each other or a port without overlapping.
  [[nodiscard]] bool faces_one_way() const;
  // There is a way from each port that states a speed to one that holds a
  // pressure.
  [[nodiscard]] bool has_ways() const;

 private:
  using Columns = std::array<std::uint32_t, 2>;

  [[nodiscard]] static std::optional<FluidRegion> of_layout(const Layout& layout);
  [[nodiscard]] Rational top(int axis) const;
  [[nodiscard]] Span gap() const;
  // The least depth of the fluid anywhere.
  [[nodiscard]] Rational lowest() const;
  // What a port opens within the box of the lattice.
  [[nodiscard]] Span clip(const ExactPort& port, int axis) const;
  // The fluid without the cylinders. It goes on behind its ports.
  [[nodiscard]] Blocks blocks(std::vector<Block>& solids) const;
  // The fluid goes straight through a port.
  [[nodiscard]] bool is_straight(const Blocks& blocks, const ExactPort& port) const;
  // A port ends in the wall that it stands in, or at a side of the channel.
  [[nodiscard]] bool has_frame(const std::vector<Block>& solids, const ExactPort& port) const;
  // For each column of the lattice, whether it touches no wall.
  [[nodiscard]] std::vector<std::uint8_t> free_columns() const;
  // The columns that have the whole of a face in a port, first to last along
  // its side, or nothing.
  [[nodiscard]] std::optional<Columns> columns_at(const ExactPort& port) const;

  std::array<Rational, 3> bottom_;
  std::array<std::uint32_t, 3> shape_{1, 1, 1};
  std::array<Rational, 3> spacing_;
  std::vector<ExactWall> walls_;
  std::vector<ExactPort> ports_;
};

}  // namespace microsimulator::detail

#include "core/device_check.hpp"

#include <algorithm>
#include <functional>
#include <iterator>
#include <numeric>
#include <span>
#include <tuple>
#include <utility>

namespace microsimulator::detail {

namespace {

// The columns of a layout along an axis are at most this many.
constexpr std::uint32_t max_layout_columns = 200;

[[nodiscard]] Rational half_of(const Rational& value) {
  return value / Rational(2);
}

[[nodiscard]] Rational squared(const Rational& value) {
  return value * value;
}

[[nodiscard]] Rational size_of(const Rational& value) {
  return value.sign() < 0 ? -value : value;
}

[[nodiscard]] ExactPort exact_port(const Port& port) {
  const auto face = static_cast<int>(port.side);
  return {.axis = face / 2,
          .upper = face % 2 == 1,
          .states_speed = port.speed.has_value(),
          .value = exact_schedule(port.speed.value_or(port.pressure), port.schedule.times,
                                  port.schedule.values, port.schedule.ramp),
          .opening = {},
          .stated = &port};
}

// A whole number held between zero and `limit`.
[[nodiscard]] std::uint32_t clamped(const Rational& value, std::uint32_t limit) {
  if (value.sign() <= 0) {
    return 0;
  }
  const auto small = value.numerator().small();
  return small.has_value() && *small < limit ? static_cast<std::uint32_t>(*small) : limit;
}

// A cylinder about the third axis. A pillar takes from the fluid what is within
// it, and one that holds the fluid what is beyond its side.
struct Round {
  ExactVec center;
  Rational radius;
  Rational half;
  bool holds{false};

  // The height at which it ends, above or below.
  [[nodiscard]] Rational tip(bool up) const {
    return up ? center.z + half : center.z - half;
  }
  [[nodiscard]] Rational low(int axis) const {
    return center[axis] - (axis == 2 ? half : radius);
  }
  [[nodiscard]] Rational high(int axis) const {
    return center[axis] + (axis == 2 ? half : radius);
  }
  [[nodiscard]] bool operator==(const Round& other) const {
    return center.x == other.center.x && center.y == other.center.y && center.z == other.center.z &&
           radius == other.radius && half == other.half && holds == other.holds;
  }
};

// The square of the distance between two axes.
[[nodiscard]] Rational gap_between(const Round& one, const Round& two) {
  return squared(one.center.x - two.center.x) + squared(one.center.y - two.center.y);
}

// The side of a cylinder has a way into its body that leads into no fluid, at
// each corner of the blocks that is on the side.
[[nodiscard]] bool grips(const Round& round, const Blocks& blocks) {
  const auto cuts = [&](int axis) {
    const auto within = axis == 2 ? std::span(blocks.cuts(2))
                                  : blocks.cuts_within(axis, round.low(axis), round.high(axis));
    std::vector<Rational> all(within.begin(), within.end());
    all.push_back(round.center[axis]);
    return all;
  };
  const auto heights = cuts(2);
  const auto along = cuts(1);
  for (const auto& x : cuts(0)) {
    const auto left = squared(round.radius) - squared(x - round.center.x);
    for (const auto& y : along) {
      if (squared(y - round.center.y) != left) {
        continue;
      }
      for (const auto& z : heights) {
        const Blocks::Cell at{blocks.cell(0, x), blocks.cell(1, y), blocks.cell(2, z)};
        const auto leads_in = [&](int axis, const Rational& value) {
          return value != round.center[axis] &&
                 blocks.keeps(at, axis, (value < round.center[axis]) != round.holds);
        };
        if (!leads_in(0, x) && !leads_in(1, y)) {
          return false;
        }
      }
    }
  }
  return true;
}

// An end of a pillar is past the fluid, or has a way into the pillar that leads
// into no fluid.
[[nodiscard]] bool ends(const Round& round, const Blocks& blocks, bool up) {
  const auto tip = round.tip(up);
  if (std::ranges::all_of(blocks.rooms(), [&](const Block& room) {
        const auto& bound = up ? room.high[2] : room.low[2];
        return bound.has_value() && (up ? *bound <= tip : tip <= *bound);
      })) {
    return true;
  }
  const auto level = blocks.cell(2, tip);
  for (std::size_t y = 1; y <= 2 * blocks.cuts(1).size(); y += 2) {
    for (std::size_t x = 1; x <= 2 * blocks.cuts(0).size(); x += 2) {
      if (!blocks.keeps({x, y, level}, 2, !up)) {
        return false;
      }
    }
  }
  return true;
}

// The bodies of two cylinders do not touch.
[[nodiscard]] bool are_apart(const Round& one, const Round& two) {
  if (one.holds && two.holds) {
    return false;
  }
  const auto gap = gap_between(one, two);
  if (one.holds || two.holds) {
    const auto room = one.holds ? one.radius - two.radius : two.radius - one.radius;
    return room.sign() > 0 && gap < squared(room);
  }
  return squared(one.radius + two.radius) < gap ||
         one.half + two.half < size_of(one.center.z - two.center.z);
}

// The sides of two cylinders meet at an angle and away from the sides of the
// blocks, and neither ends where the other begins.
[[nodiscard]] bool cross(const Round& one, const Round& two, const Blocks& blocks) {
  for (int axis = 0; axis < 2; ++axis) {
    const auto other = 1 - axis;
    const auto between = two.center[other] - one.center[other];
    for (const auto& cut : blocks.cuts_within(axis, one.low(axis), one.high(axis))) {
      const auto left = squared(one.radius) - squared(cut - one.center[axis]);
      const auto rest = squared(two.radius) - squared(cut - two.center[axis]);
      // The other coordinate of the places that both circles have at the cut.
      const bool meet =
          between.sign() == 0
              ? left == rest
              : squared((left - rest - squared(one.center[other]) + squared(two.center[other])) /
                            (Rational(2) * between) -
                        one.center[other]) == left;
      if (meet) {
        return false;
      }
    }
  }
  const auto touching = one.holds == two.holds ? one.radius + two.radius : one.radius - two.radius;
  return gap_between(one, two) != squared(touching) && one.tip(true) != two.tip(false) &&
         one.tip(false) != two.tip(true);
}

// Each cylinder stands among the blocks with a way into it everywhere, and any
// two are apart or cross each other, but no three together.
[[nodiscard]] bool stand_well(std::vector<Round> rounds, const Blocks& blocks) {
  for (const auto& round : rounds) {
    if (!grips(round, blocks) ||
        (!round.holds && (!ends(round, blocks, true) || !ends(round, blocks, false)))) {
      return false;
    }
  }
  // Those that hold the fluid come first, and pillars from left to right.
  std::ranges::sort(rounds, [](const Round& one, const Round& two) {
    return one.holds != two.holds ? one.holds : one.low(0) < two.low(0);
  });
  std::vector<std::vector<std::size_t>> crossed(rounds.size());
  for (std::size_t first = 0; first < rounds.size(); ++first) {
    const auto& one = rounds[first];
    for (auto second = first + 1; second < rounds.size(); ++second) {
      const auto& two = rounds[second];
      if (!one.holds && one.high(0) < two.low(0)) {
        break;
      }
      if (one == two || are_apart(one, two)) {
        continue;
      }
      if (!cross(one, two, blocks)) {
        return false;
      }
      const auto meets_both = [&](std::size_t third) {
        return rounds[third] != one && rounds[third] != two &&
               std::ranges::contains(crossed[second], third);
      };
      if (std::ranges::any_of(crossed[first], meets_both)) {
        return false;
      }
      crossed[first].push_back(second);
      crossed[second].push_back(first);
    }
  }
  return true;
}

// The body of a cylinder does not reach a box.
[[nodiscard]] bool misses(const Round& round, const std::array<Span, 3>& box) {
  if (round.holds) {
    const auto farthest = [&](int axis) {
      const auto& [low, high] = box[static_cast<std::size_t>(axis)];
      return std::max(squared(low - round.center[axis]), squared(high - round.center[axis]));
    };
    return farthest(0) + farthest(1) < squared(round.radius);
  }
  for (int axis = 0; axis < 3; ++axis) {
    const auto& [low, high] = box[static_cast<std::size_t>(axis)];
    if (high < round.low(axis) || round.high(axis) < low) {
      return true;
    }
  }
  return false;
}

// The columns `first <= column < last` of one axis.
struct Range {
  std::uint32_t first{0};
  std::uint32_t last{0};
};

}  // namespace

ExactVec exact(const Vec3& vector) {
  return {.x = Rational::decimal(vector.x),
          .y = Rational::decimal(vector.y),
          .z = Rational::decimal(vector.z)};
}

ExactSchedule exact_schedule(float initial, const std::vector<float>& times,
                             const std::vector<float>& values, bool ramp) {
  ExactSchedule schedule{.times = {}, .values = {Rational::decimal(initial)}, .ramp = ramp};
  std::ranges::transform(times, std::back_inserter(schedule.times), Rational::decimal);
  std::ranges::transform(values, std::back_inserter(schedule.values), Rational::decimal);
  return schedule;
}

bool ExactSchedule::is_ordered() const {
  return std::ranges::adjacent_find(times, std::greater_equal<>{}) == times.end();
}

std::optional<FluidRegion> FluidRegion::of(const Device& device) {
  if (const auto* layout = std::get_if<Layout>(&device)) {
    return of_layout(*layout);
  }
  const auto* chamber = std::get_if<Chamber>(&device);
  if (chamber == nullptr || !chamber->lattice.has_value()) {
    return std::nullopt;
  }
  FluidRegion region;
  const auto& lattice = *chamber->lattice;
  const auto origin = exact(lattice.origin);
  const auto spacing = exact(lattice.spacing);
  region.shape_ = {lattice.shape.x, lattice.shape.y, lattice.shape.z};
  for (int axis = 0; axis < 3; ++axis) {
    const auto index = static_cast<std::size_t>(axis);
    region.spacing_[index] = spacing[axis];
    region.bottom_[index] = origin[axis] - half_of(spacing[axis]);
  }
  if (chamber->walls_block_signals) {
    const auto wall = [&](const Vec3& center, const ExactVec& reach, std::optional<Rational> radius,
                          ConstraintRegion allowed) {
      const auto middle = exact(center);
      region.walls_.push_back({.low = {middle.x - reach.x, middle.y - reach.y, middle.z - reach.z},
                               .high = {middle.x + reach.x, middle.y + reach.y, middle.z + reach.z},
                               .radius = std::move(radius),
                               .holds = allowed == ConstraintRegion::inside});
    };
    for (const auto& box : chamber->boxes) {
      wall(box.center, exact(box.half_extents), std::nullopt, box.allowed_region);
    }
    for (const auto& cylinder : chamber->cylinders) {
      const auto radius = Rational::decimal(cylinder.radius);
      wall(cylinder.center, {radius, radius, Rational::decimal(cylinder.half_height)}, radius,
           cylinder.allowed_region);
    }
  }
  for (const auto& stated : chamber->ports) {
    auto port = exact_port(stated);
    for (int axis = 0; axis < 3; ++axis) {
      const auto index = static_cast<std::size_t>(axis);
      port.opening[index] = {region.bottom_[index], region.top(axis)};
    }
    region.ports_.push_back(std::move(port));
  }
  for (auto& port : region.ports_) {
    auto& [low, high] = port.opening[static_cast<std::size_t>(port.axis)];
    (port.upper ? low : high) = port.upper ? high : low;
  }
  return region;
}

// The fluid of a layout stands on a common floor. Everything else in its window
// hangs from a ceiling at the height of the tallest box, down to the fluid.
std::optional<FluidRegion> FluidRegion::of_layout(const Layout& layout) {
  const std::array<Rational, 2> size{Rational::decimal(layout.size[0]),
                                     Rational::decimal(layout.size[1])};
  const Rational zero;
  std::vector<std::pair<ExactVec, ExactVec>> boxes;
  Rational tallest;
  for (const auto& [low, high] : layout.boxes) {
    boxes.emplace_back(exact(low), exact(high));
    const auto& [bottom, top] = boxes.back();
    if (bottom.z != zero || bottom.z >= top.z || bottom.x >= top.x || bottom.y >= top.y ||
        bottom.x < zero || bottom.y < zero || top.x > size[0] || top.y > size[1]) {
      return std::nullopt;
    }
    tallest = std::max(tallest, top.z);
  }
  if (boxes.empty() || !(layout.wall_thickness > 0.0F)) {
    return std::nullopt;
  }

  FluidRegion region;
  for (const auto& stated : layout.ports) {
    auto port = exact_port(stated);
    if (port.axis == 2) {
      return std::nullopt;
    }
    const auto across = static_cast<std::size_t>(port.axis);
    const auto along = 1 - across;
    const Span span = stated.low.has_value() && stated.high.has_value()
                          ? Span{Rational::decimal(*stated.low), Rational::decimal(*stated.high)}
                          : Span{zero, size[along]};
    if (span.first < zero || span.first >= span.second || span.second > size[along]) {
      return std::nullopt;
    }
    // It opens the fluid that lies against its side, from the first of it to
    // the last.
    std::optional<Span> open;
    for (const auto& [low, high] : boxes) {
      const auto side = static_cast<int>(across);
      const auto other = static_cast<int>(along);
      if ((port.upper ? high[side] == size[across] : low[side] == zero) &&
          low[other] < span.second && span.first < high[other]) {
        const Span part{std::max(span.first, low[other]), std::min(span.second, high[other])};
        open = open.has_value()
                   ? Span{std::min(open->first, part.first), std::max(open->second, part.second)}
                   : part;
      }
    }
    if (!open.has_value()) {
      return std::nullopt;
    }
    port.opening[across] = port.upper ? Span{size[across], size[across]} : Span{zero, zero};
    port.opening[along] = *open;
    port.opening[2] = {zero, tallest};
    region.ports_.push_back(std::move(port));
  }

  std::array<std::vector<Rational>, 2> edges;
  for (std::size_t axis = 0; axis < 2; ++axis) {
    auto& held = edges[axis];
    held = {zero, size[axis]};
    for (const auto& [low, high] : boxes) {
      held.push_back(low[static_cast<int>(axis)]);
      held.push_back(high[static_cast<int>(axis)]);
    }
    std::ranges::sort(held);
    const auto repeats = std::ranges::unique(held);
    held.erase(repeats.begin(), repeats.end());

    // As many columns as put every edge and the ends of every port between two
    // of them, unless that takes too many.
    Rational step;
    for (const auto& edge : held) {
      step = common_step(step, edge);
    }
    for (const auto& port : layout.ports) {
      if (static_cast<std::size_t>(port.side) / 2 != axis && port.low.has_value() &&
          port.high.has_value()) {
        step = common_step(step, Rational::decimal(*port.low));
        step = common_step(step, Rational::decimal(*port.high));
      }
    }
    const Rational count((size[axis] / step).numerator(), 1);
    region.shape_[axis] = std::max(clamped(count, max_layout_columns), 1U);
    region.spacing_[axis] = size[axis] / Rational(static_cast<int>(region.shape_[axis]));
  }
  region.spacing_[2] = tallest;

  const auto columns = edges[0].size() - 1;
  std::vector<Rational> heights(columns * (edges[1].size() - 1));
  for (const auto& [low, high] : boxes) {
    const auto place = [&](std::size_t axis, const Rational& edge) {
      return static_cast<std::size_t>(std::ranges::lower_bound(edges[axis], edge) -
                                      edges[axis].begin());
    };
    for (auto y = place(1, low.y); y < place(1, high.y); ++y) {
      for (auto x = place(0, low.x); x < place(0, high.x); ++x) {
        auto& height = heights[y * columns + x];
        height = std::max(height, high.z);
      }
    }
  }
  const auto thickness = Rational::decimal(layout.wall_thickness);
  for (std::size_t index = 0; index < heights.size(); ++index) {
    if (heights[index] != tallest) {
      const auto x = index % columns;
      const auto y = index / columns;
      region.walls_.push_back({.low = {edges[0][x], edges[1][y],
                                       heights[index].sign() == 0 ? -thickness : heights[index]},
                               .high = {edges[0][x + 1], edges[1][y + 1], tallest + thickness},
                               .radius = std::nullopt,
                               .holds = false});
    }
  }
  return region;
}

Rational FluidRegion::top(int axis) const {
  const auto index = static_cast<std::size_t>(axis);
  return bottom_[index] + Rational(Natural(shape_[index]), 1) * spacing_[index];
}

Span FluidRegion::gap() const {
  Span left{bottom_[2], top(2)};
  for (const auto& wall : walls_) {
    if (wall.holds) {
      left = {std::max(left.first, wall.low.z), std::min(left.second, wall.high.z)};
    }
  }
  return left;
}

Rational FluidRegion::depth() const {
  const auto [floor, ceiling] = gap();
  return floor < ceiling ? ceiling - floor : Rational(1);
}

Rational FluidRegion::lowest() const {
  const auto floor = gap().first;
  auto least = depth();
  for (const auto& wall : walls_) {
    if (!wall.holds && floor < wall.low.z) {
      least = std::min(least, wall.low.z - floor);
    }
  }
  return least;
}

Rational FluidRegion::open_area(const ExactPort& port) const {
  const Rational zero;
  const auto& [low, high] = port.opening[port.axis == 0 ? 1 : 0];
  const auto [floor, ceiling] = gap();
  return std::max(zero, high - low) * std::max(zero, ceiling - floor);
}

bool FluidRegion::ports_are_apart() const {
  for (std::size_t first = 0; first < ports_.size(); ++first) {
    for (std::size_t second = 0; second < first; ++second) {
      bool apart = false;
      for (std::size_t axis = 0; axis < 3; ++axis) {
        const auto& one = ports_[first].opening[axis];
        const auto& other = ports_[second].opening[axis];
        apart = apart || one.second < other.first || other.second < one.first;
      }
      if (!apart) {
        return false;
      }
    }
  }
  return true;
}

bool FluidRegion::has_depth() const {
  const auto [floor, ceiling] = gap();
  return ports_.empty() ||
         (floor < ceiling &&
          std::ranges::all_of(
              walls_, [&](const auto& wall) { return wall.holds || ceiling <= wall.high.z; }));
}

Span FluidRegion::clip(const ExactPort& port, int axis) const {
  const auto index = static_cast<std::size_t>(axis);
  const auto& [low, high] = port.opening[index];
  return {std::max(bottom_[index], low), std::min(top(axis), high)};
}

Blocks FluidRegion::blocks(std::vector<Block>& solids) const {
  Block window;
  for (int axis = 0; axis < 3; ++axis) {
    const auto index = static_cast<std::size_t>(axis);
    window.low[index] = bottom_[index];
    window.high[index] = top(axis);
  }
  std::vector<Block> rooms{window};
  for (const auto& port : ports_) {
    auto& door = rooms.emplace_back(window);
    for (int axis = 0; axis < 3; ++axis) {
      const auto index = static_cast<std::size_t>(axis);
      if (axis == port.axis) {
        (port.upper ? door.high : door.low)[index] = std::nullopt;
      } else {
        std::tie(door.low[index], door.high[index]) = clip(port, axis);
      }
    }
  }
  // A solid that touches the box of the lattice goes on behind the sides that it
  // reaches.
  const auto take = [&](Block solid) {
    for (std::size_t axis = 0; axis < 3; ++axis) {
      auto& low = solid.low[axis];
      auto& high = solid.high[axis];
      if ((low.has_value() && *low >= *window.high[axis]) ||
          (high.has_value() && *high <= *window.low[axis])) {
        return;
      }
      if (low.has_value() && *low <= *window.low[axis]) {
        low.reset();
      }
      if (high.has_value() && *high >= *window.high[axis]) {
        high.reset();
      }
    }
    solids.push_back(std::move(solid));
  };
  for (const auto& wall : walls_) {
    if (!wall.holds && !wall.radius.has_value()) {
      take({.low = {wall.low.x, wall.low.y, wall.low.z},
            .high = {wall.high.x, wall.high.y, wall.high.z}});
    }
    if (wall.holds) {
      for (int axis = wall.radius.has_value() ? 2 : 0; axis < 3; ++axis) {
        const auto index = static_cast<std::size_t>(axis);
        Block before;
        before.high[index] = wall.low[axis];
        take(std::move(before));
        Block after;
        after.low[index] = wall.high[axis];
        take(std::move(after));
      }
    }
  }
  return {std::move(rooms), solids};
}

bool FluidRegion::is_straight(const Blocks& blocks, const ExactPort& port) const {
  const auto cuts = [&](int axis) {
    const auto [low, high] = clip(port, axis);
    return blocks.cuts_within(axis, low, high);
  };
  for (const auto& z : cuts(2)) {
    for (const auto& y : cuts(1)) {
      for (const auto& x : cuts(0)) {
        const Blocks::Cell at{blocks.cell(0, x), blocks.cell(1, y), blocks.cell(2, z)};
        if (!blocks.keeps(at, port.axis, true) || !blocks.keeps(at, port.axis, false)) {
          return false;
        }
      }
    }
  }
  return true;
}

bool FluidRegion::has_frame(const std::vector<Block>& solids, const ExactPort& port) const {
  const auto along = static_cast<std::size_t>(port.axis);
  const auto level = port.upper ? top(port.axis) : bottom_[along];
  // The fluid right before the port, seen along its axis. An empty room marks
  // the port.
  Block side;
  Block opening;
  for (int axis = 0; axis < 3; ++axis) {
    const auto index = static_cast<std::size_t>(axis);
    const auto [low, high] = clip(port, axis);
    opening.low[index] = low;
    opening.high[index] = high;
    if (axis != port.axis) {
      if (low >= high) {
        return false;
      }
      side.low[index] = bottom_[index];
      side.high[index] = top(axis);
    }
  }
  std::vector<Block> beside;
  for (auto solid : solids) {
    auto& low = solid.low[along];
    auto& high = solid.high[along];
    if ((!low.has_value() || *low <= level) && (!high.has_value() || level <= *high)) {
      low.reset();
      high.reset();
      beside.push_back(std::move(solid));
    }
  }
  // What the port opens is empty along its axis, so it adds no fluid.
  const Blocks across({side, opening}, std::move(beside));
  const auto cuts = [&](int axis) {
    const auto [low, high] = clip(port, axis);
    return across.cuts_within(axis, low, high);
  };
  for (const auto& z : cuts(2)) {
    for (const auto& y : cuts(1)) {
      for (const auto& x : cuts(0)) {
        const ExactVec corner{.x = x, .y = y, .z = z};
        const Blocks::Cell at{across.cell(0, x), across.cell(1, y), across.cell(2, z)};
        for (int axis = 0; axis < 3; ++axis) {
          if (axis == port.axis) {
            continue;
          }
          const auto [low, high] = clip(port, axis);
          const bool up = across.keeps(at, axis, true);
          const bool down = across.keeps(at, axis, false);
          if ((!up && !down) || (corner[axis] == high && !up) || (corner[axis] == low && !down)) {
            return false;
          }
        }
      }
    }
  }
  return true;
}

bool FluidRegion::faces_one_way() const {
  std::vector<Block> solids;
  const auto fluid = blocks(solids);
  const auto last = [&](int axis) { return 2 * fluid.cuts(axis).size(); };
  for (std::size_t z = 1; z < last(2); z += 2) {
    for (std::size_t y = 1; y < last(1); y += 2) {
      for (std::size_t x = 1; x < last(0); x += 2) {
        for (int axis = 0; axis < 3; ++axis) {
          if (!fluid.keeps({x, y, z}, axis, true) && !fluid.keeps({x, y, z}, axis, false)) {
            return false;
          }
        }
      }
    }
  }
  std::vector<Round> rounds;
  for (const auto& wall : walls_) {
    if (wall.radius.has_value()) {
      rounds.push_back({.center = {.x = half_of(wall.low.x + wall.high.x),
                                   .y = half_of(wall.low.y + wall.high.y),
                                   .z = half_of(wall.low.z + wall.high.z)},
                        .radius = *wall.radius,
                        .half = half_of(wall.high.z - wall.low.z),
                        .holds = wall.holds});
    }
  }
  return stand_well(rounds, fluid) && std::ranges::all_of(ports_, [&](const ExactPort& port) {
           const std::array<Span, 3> opened{clip(port, 0), clip(port, 1), clip(port, 2)};
           return std::ranges::all_of(rounds,
                                      [&](const Round& round) { return misses(round, opened); }) &&
                  (is_straight(fluid, port) || has_frame(solids, port));
         });
}

std::vector<std::uint8_t> FluidRegion::free_columns() const {
  const std::size_t width = shape_[0];
  std::vector<std::uint8_t> free(width * shape_[1], 1);
  const auto block = [&](const Range& x, std::uint32_t y) {
    if (x.first < x.last) {
      std::fill_n(free.begin() + static_cast<std::ptrdiff_t>(y * width + x.first), x.last - x.first,
                  std::uint8_t{0});
    }
  };
  const auto floor = gap().first;
  const auto ceiling = floor + lowest();
  // Where a coordinate lies, counted in columns.
  const auto place = [&](std::size_t axis, const Rational& coordinate) {
    return (coordinate - bottom_[axis]) / spacing_[axis];
  };
  const auto edge = [&](std::size_t axis, std::uint32_t column) {
    return bottom_[axis] + Rational(Natural(column), 1) * spacing_[axis];
  };
  for (const auto& wall : walls_) {
    if (wall.holds ? false : ceiling <= wall.low.z || wall.high.z <= floor) {
      continue;
    }
    if (wall.holds && (floor < wall.low.z || wall.high.z < ceiling)) {
      std::ranges::fill(free, std::uint8_t{0});
      return free;
    }
    // The columns that a body reaches into, or those that lie whole in what
    // holds the fluid.
    std::array<Range, 2> within;
    for (std::size_t axis = 0; axis < 2; ++axis) {
      const auto low = place(axis, wall.low[static_cast<int>(axis)]);
      const auto high = place(axis, wall.high[static_cast<int>(axis)]);
      if (wall.holds) {
        within[axis] = {clamped(low.ceil(), shape_[axis]), clamped(high.floor(), shape_[axis])};
      } else if (wall.radius.has_value()) {
        // A column whose edge a cylinder touches is not free.
        within[axis] = {clamped(low.ceil() - 1, shape_[axis]),
                        clamped(high.floor() + 1, shape_[axis])};
      } else {
        within[axis] = {clamped(low.floor(), shape_[axis]), clamped(high.ceil(), shape_[axis])};
      }
    }
    // Whether a column touches a cylinder, or does not lie whole in one that
    // holds the fluid, by the farthest or the nearest point of the column.
    const auto reaches = [&](std::uint32_t x, std::uint32_t y) {
      const Rational zero;
      Rational square;
      for (std::size_t axis = 0; axis < 2; ++axis) {
        const auto index = static_cast<int>(axis);
        const auto center = half_of(wall.low[index] + wall.high[index]);
        const auto low = edge(axis, axis == 0 ? x : y) - center;
        const auto high = edge(axis, (axis == 0 ? x : y) + 1) - center;
        square = square + squared(wall.holds ? std::max(size_of(low), size_of(high))
                                             : std::max({zero, low, -high}));
      }
      return wall.holds ? square < squared(*wall.radius) : square <= squared(*wall.radius);
    };
    // A row meets a cylinder in one run of columns about its axis.
    const auto run = [&](std::uint32_t y) -> Range {
      auto [first, last] = within[0];
      if (!wall.radius.has_value() || first >= last) {
        return {first, last};
      }
      const auto middle = std::clamp(
          clamped(place(0, half_of(wall.low.x + wall.high.x)).floor(), shape_[0]), first, last - 1);
      std::uint32_t inside = middle;
      if (!reaches(middle, y)) {
        // The axis may stand on the edge of a column.
        if (middle == first || !reaches(middle - 1, y)) {
          return {};
        }
        inside = middle - 1;
      }
      std::uint32_t out = inside + 1;
      while (first < inside) {
        const auto next = std::midpoint(first, inside);
        if (reaches(next, y)) {
          inside = next;
        } else {
          first = next + 1;
        }
      }
      while (out < last) {
        const auto next = std::midpoint(out, last);
        if (reaches(next, y)) {
          out = next + 1;
        } else {
          last = next;
        }
      }
      return {first, last};
    };
    if (wall.holds) {
      for (std::uint32_t y = 0; y < shape_[1]; ++y) {
        const auto held = y >= within[1].first && y < within[1].last ? run(y) : Range{};
        block({0, held.first}, y);
        block({std::max(held.first, held.last), shape_[0]}, y);
      }
    } else {
      for (auto y = within[1].first; y < within[1].last; ++y) {
        block(run(y), y);
      }
    }
  }
  return free;
}

std::optional<FluidRegion::Columns> FluidRegion::columns_at(const ExactPort& port) const {
  if (port.axis == 2) {
    return std::nullopt;
  }
  const std::size_t along = port.axis == 0 ? 1 : 0;
  const auto& [low, high] = port.opening[along];
  const auto first = clamped(((low - bottom_[along]) / spacing_[along]).ceil(), shape_[along]);
  const auto last = clamped(((high - bottom_[along]) / spacing_[along]).floor(), shape_[along]);
  return first < last ? std::optional(Columns{first, last}) : std::nullopt;
}

bool FluidRegion::has_ways() const {
  if (std::ranges::none_of(ports_, &ExactPort::states_speed)) {
    return true;
  }
  const auto [floor, ceiling] = gap();
  if (floor >= ceiling) {
    return false;
  }
  // The columns that have a way to some port that holds a pressure.
  auto free = free_columns();
  const std::size_t width = shape_[0];
  const auto column = [&](const ExactPort& port, std::uint32_t along) {
    const auto across = port.upper ? shape_[static_cast<std::size_t>(port.axis)] - 1 : 0;
    return port.axis == 0 ? along * width + across : across * width + along;
  };
  constexpr std::uint8_t reached = 2;
  std::vector<std::size_t> next;
  const auto visit = [&](std::size_t index) {
    if (free[index] == 1) {
      free[index] = reached;
      next.push_back(index);
    }
  };
  for (const auto& port : ports_) {
    if (const auto columns = columns_at(port); !port.states_speed && columns.has_value()) {
      for (auto along = (*columns)[0]; along < (*columns)[1]; ++along) {
        visit(column(port, along));
      }
    }
  }
  while (!next.empty()) {
    const auto index = next.back();
    next.pop_back();
    if (index % width != 0) {
      visit(index - 1);
    }
    if (index % width + 1 != width) {
      visit(index + 1);
    }
    if (index >= width) {
      visit(index - width);
    }
    if (index + width < free.size()) {
      visit(index + width);
    }
  }
  return std::ranges::all_of(ports_, [&](const ExactPort& port) {
    if (!port.states_speed) {
      return true;
    }
    const auto columns = columns_at(port);
    if (!columns.has_value()) {
      return false;
    }
    for (auto along = (*columns)[0]; along < (*columns)[1]; ++along) {
      if (free[column(port, along)] == reached) {
        return true;
      }
    }
    return false;
  });
}

}  // namespace microsimulator::detail

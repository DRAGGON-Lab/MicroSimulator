#include "core/fluid_contact.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>

#include "core/cell_weights.hpp"
#include "core/parallel.hpp"

namespace microsimulator::detail {
namespace {

// Cells handed to one thread at a time.
constexpr std::size_t cell_grain = 256;

// How far a point lies past each pair of a wall's faces: negative between them,
// and positive beyond.
[[nodiscard]] std::array<float, 3> past_faces(const BoxConstraint& box, Vec3 point) noexcept {
  return {std::abs(point.x - box.center.x) - box.half_extents.x,
          std::abs(point.y - box.center.y) - box.half_extents.y,
          std::abs(point.z - box.center.z) - box.half_extents.z};
}

[[nodiscard]] std::array<float, 2> past_faces(const CylinderConstraint& cylinder,
                                              Vec3 point) noexcept {
  const auto across = std::hypot(point.x - cylinder.center.x, point.y - cylinder.center.y);
  return {across - cylinder.radius, std::abs(point.z - cylinder.center.z) - cylinder.half_height};
}

// How far a point on the cells' side of a wall lies from its surface, and zero
// for a point past it, given how far it lies past each pair of the wall's faces.
template <std::size_t Axes>
[[nodiscard]] float clearance(const std::array<float, Axes>& past,
                              ConstraintRegion allowed) noexcept {
  if (allowed == ConstraintRegion::inside) {
    return std::max(0.0F, -std::ranges::max(past));
  }
  float squared = 0.0F;
  for (const auto distance : past) {
    const auto beyond = std::max(0.0F, distance);
    squared += beyond * beyond;
  }
  return std::sqrt(squared);
}

// Walls closer together than this have no fluid between them. Two walls that
// share a face are then one body, however their corners round.
constexpr double sliver = 1.0e-3;

using Point = std::array<double, 3>;

// A wall that blocks signals: an upright box or cylinder that is solid inside,
// or solid outside where it holds the cells.
struct BlockingWall {
  Point center{};
  // The half extents of a box. A cylinder has its radius for the first two.
  Point half{};
  bool round{false};
  bool holds_cells{false};

  // How much farther out the wall's faces stand once it has grown by a sliver.
  [[nodiscard]] double growth() const noexcept {
    return holds_cells ? -sliver : sliver;
  }
  // How deep a point lies in the wall once it has grown, negative outside.
  [[nodiscard]] double depth(const Point& point) const noexcept {
    const auto x = point[0] - center[0];
    const auto y = point[1] - center[1];
    const auto across =
        round ? std::hypot(x, y) - half[0] : std::max(std::abs(x) - half[0], std::abs(y) - half[1]);
    const auto past = std::max(across, std::abs(point[2] - center[2]) - half[2]) - growth();
    return holds_cells ? past : -past;
  }
};

[[nodiscard]] Point wide(Vec3 value) noexcept {
  return {value.x, value.y, value.z};
}

// The walls that block signals and come within `limit` of a point, with the
// box that the lattice fills, past which there is no fluid either.
[[nodiscard]] std::vector<BlockingWall> blocking_walls(const SignalGridSpec& spec,
                                                       const ConstraintSet& constraints,
                                                       const Point& point, double limit) {
  std::vector<BlockingWall> walls;
  const auto add = [&](const BlockingWall& wall) {
    if (wall.depth(point) > -(limit + sliver)) {
      walls.push_back(wall);
    }
  };
  for (const auto& box : constraints.boxes()) {
    add({.center = wide(box.center),
         .half = wide(box.half_extents),
         .holds_cells = box.allowed_region == ConstraintRegion::inside});
  }
  for (const auto& cylinder : constraints.cylinders()) {
    add({.center = wide(cylinder.center),
         .half = {cylinder.radius, cylinder.radius, cylinder.half_height},
         .round = true,
         .holds_cells = cylinder.allowed_region == ConstraintRegion::inside});
  }
  const auto origin = wide(spec.origin);
  const auto spacing = wide(spec.spacing);
  const std::array sites{spec.shape.x, spec.shape.y, spec.shape.z};
  BlockingWall lattice{.holds_cells = true};
  for (std::size_t axis = 0; axis < 3; ++axis) {
    lattice.half[axis] = 0.5 * spacing[axis] * sites[axis];
    lattice.center[axis] = origin[axis] + lattice.half[axis] - (0.5 * spacing[axis]);
  }
  add(lattice);
  return walls;
}

[[nodiscard]] bool is_solid(const std::vector<BlockingWall>& walls, const Point& point) noexcept {
  return std::ranges::any_of(
      walls, [&](const BlockingWall& wall) { return wall.depth(point) > 0.9 * sliver; });
}

// Where fluid may begin: on the faces that the walls state, and on those of the
// walls once grown, which tell whether there is fluid.
struct Place {
  std::array<double, 2> stated{};
  std::array<double, 2> grown{};
};
struct Height {
  double stated{0.0};
  double grown{0.0};
};

// The outline of a wall seen from above, in pieces: a line across one axis, or
// a circle.
struct Outline {
  bool round{false};
  std::size_t axis{0};
  double at{0.0};
  std::array<double, 2> center{};
  double radius{0.0};
};

[[nodiscard]] std::vector<Outline> outlines(const std::vector<BlockingWall>& walls, bool grown) {
  std::vector<Outline> pieces;
  for (const auto& wall : walls) {
    const auto growth = grown ? wall.growth() : 0.0;
    if (wall.round) {
      pieces.push_back({.round = true,
                        .center = {wall.center[0], wall.center[1]},
                        .radius = wall.half[0] + growth});
      continue;
    }
    for (const std::size_t axis : {0U, 1U}) {
      for (const auto side : {-1.0, 1.0}) {
        pieces.push_back(
            {.axis = axis, .at = wall.center[axis] + (side * (wall.half[axis] + growth))});
      }
    }
  }
  return pieces;
}

// The point of a piece nearest to another point.
[[nodiscard]] std::array<double, 2> nearest_on(const Outline& piece,
                                               std::array<double, 2> point) noexcept {
  if (!piece.round) {
    point[piece.axis] = piece.at;
    return point;
  }
  const auto x = point[0] - piece.center[0];
  const auto y = point[1] - piece.center[1];
  const auto length = std::hypot(x, y);
  if (length == 0.0) {
    return {piece.center[0] + piece.radius, piece.center[1]};
  }
  return {piece.center[0] + (piece.radius * x / length),
          piece.center[1] + (piece.radius * y / length)};
}

// The point where two pieces meet, on one side or the other if they meet twice.
[[nodiscard]] std::optional<std::array<double, 2>> meeting(const Outline& first,
                                                           const Outline& second,
                                                           double side) noexcept {
  if (!first.round && !second.round) {
    if (first.axis == second.axis) {
      return std::nullopt;
    }
    std::array<double, 2> point{};
    point[first.axis] = first.at;
    point[second.axis] = second.at;
    return point;
  }
  if (!first.round) {
    return meeting(second, first, side);
  }
  if (!second.round) {
    const auto along = second.at - first.center[second.axis];
    const auto squared = (first.radius * first.radius) - (along * along);
    if (squared < 0.0) {
      return std::nullopt;
    }
    auto point = first.center;
    point[second.axis] = second.at;
    point[1 - second.axis] += side * std::sqrt(squared);
    return point;
  }
  const auto x = second.center[0] - first.center[0];
  const auto y = second.center[1] - first.center[1];
  const auto apart = std::hypot(x, y);
  if (apart == 0.0) {
    return std::nullopt;
  }
  const auto along =
      ((apart * apart) + (first.radius * first.radius) - (second.radius * second.radius)) /
      (2.0 * apart);
  const auto squared = (first.radius * first.radius) - (along * along);
  if (squared < 0.0) {
    return std::nullopt;
  }
  const auto off = side * std::sqrt(squared);
  return std::array{first.center[0] + (((along * x) - (off * y)) / apart),
                    first.center[1] + (((along * y) + (off * x)) / apart)};
}

// Every point in the plane where the fluid nearest to a point may begin.
[[nodiscard]] std::vector<Place> nearest_places(const std::vector<BlockingWall>& walls,
                                                const Point& point) {
  const std::array flat{point[0], point[1]};
  const auto stated = outlines(walls, false);
  const auto grown = outlines(walls, true);
  std::vector<Place> places{{.stated = flat, .grown = flat}};
  for (std::size_t first = 0; first < stated.size(); ++first) {
    places.push_back(
        {.stated = nearest_on(stated[first], flat), .grown = nearest_on(grown[first], flat)});
    for (std::size_t second = first + 1; second < stated.size(); ++second) {
      for (const auto side : {-1.0, 1.0}) {
        if (const auto meets = meeting(grown[first], grown[second], side)) {
          places.push_back({.stated = meeting(stated[first], stated[second], side).value_or(*meets),
                            .grown = *meets});
        }
      }
    }
  }
  return places;
}

// Every height at which it may begin.
[[nodiscard]] std::vector<Height> nearest_heights(const std::vector<BlockingWall>& walls,
                                                  double height) {
  std::vector<Height> heights{{.stated = height, .grown = height}};
  for (const auto& wall : walls) {
    for (const auto side : {-1.0, 1.0}) {
      const auto stated = wall.center[2] + (side * wall.half[2]);
      heights.push_back({.stated = stated, .grown = stated + (side * wall.growth())});
    }
  }
  return heights;
}

// One axis of a lattice.
struct Axis {
  float origin{0.0F};
  float spacing{1.0F};
  std::uint32_t count{1};

  // Where a site lies, on the lattice's side of any rounding.
  [[nodiscard]] float site(std::uint32_t index) const noexcept {
    auto position = origin + (static_cast<float>(index) * spacing);
    while ((static_cast<double>(position) - origin) / spacing > static_cast<double>(count - 1)) {
      position = std::nextafter(position, -std::numeric_limits<float>::infinity());
    }
    return position;
  }
  // The first and last site within `reach` of a position.
  [[nodiscard]] std::array<std::uint32_t, 2> around(float position, float reach) const noexcept {
    const auto last = static_cast<float>(count - 1);
    const auto index = [&](float at) {
      return static_cast<std::uint32_t>(std::clamp((at - origin) / spacing, 0.0F, last));
    };
    return {index(position - reach), index(position + reach)};
  }
};

// Whether the tent through which a cell of `radius` exchanges signals covers
// part of a fluid site.
[[nodiscard]] bool reaches_fluid(const SignalGridSpec& spec, Vec3 center, float radius) {
  const auto covered = [&](float position, float origin, float spacing, std::uint32_t count) {
    // The sites whose middles are closer than half a site past the tent's end.
    const auto reach =
        (std::max(exchange_radius_per_cell_radius * radius, spacing) / spacing) + 0.5F;
    const auto at = count == 1 ? 0.0F : (position - origin) / spacing;
    const auto last = static_cast<float>(count - 1);
    return std::array{
        static_cast<std::uint32_t>(std::clamp(std::floor(at - reach) + 1.0F, 0.0F, last)),
        static_cast<std::uint32_t>(std::clamp(std::ceil(at + reach) - 1.0F, 0.0F, last))};
  };
  const auto x = covered(center.x, spec.origin.x, spec.spacing.x, spec.shape.x);
  const auto y = covered(center.y, spec.origin.y, spec.spacing.y, spec.shape.y);
  const auto z = covered(center.z, spec.origin.z, spec.spacing.z, spec.shape.z);
  for (auto i = x[0]; i <= x[1]; ++i) {
    for (auto j = y[0]; j <= y[1]; ++j) {
      for (auto k = z[0]; k <= z[1]; ++k) {
        if (!spec.solid_site((((static_cast<std::size_t>(i) * spec.shape.y) + j) * spec.shape.z) +
                             k)) {
          return true;
        }
      }
    }
  }
  return false;
}

[[nodiscard]] std::optional<Vec3> nearest_fluid_site(const SignalGridSpec& spec, Vec3 center,
                                                     float radius) {
  const Axis x{spec.origin.x, spec.spacing.x, spec.shape.x};
  const Axis y{spec.origin.y, spec.spacing.y, spec.shape.y};
  const Axis z{spec.origin.z, spec.spacing.z, spec.shape.z};
  const auto xs = x.around(center.x, radius + spec.spacing.x);
  const auto ys = y.around(center.y, radius + spec.spacing.y);
  const auto zs = z.around(center.z, radius + spec.spacing.z);
  std::optional<Vec3> nearest;
  auto least = std::numeric_limits<float>::infinity();
  for (auto i = xs[0]; i <= xs[1]; ++i) {
    for (auto j = ys[0]; j <= ys[1]; ++j) {
      for (auto k = zs[0]; k <= zs[1]; ++k) {
        const auto site = (((static_cast<std::size_t>(i) * spec.shape.y) + j) * spec.shape.z) + k;
        if (spec.solid_site(site)) {
          continue;
        }
        const Vec3 position{x.site(i), y.site(j), z.site(k)};
        const auto distance =
            std::hypot(position.x - center.x, position.y - center.y, position.z - center.z);
        if (distance < least) {
          least = distance;
          nearest = position;
        }
      }
    }
  }
  return nearest;
}

}  // namespace

float depth_in_walls(const SignalGridSpec& spec, const ConstraintSet& constraints, Vec3 center,
                     float limit) {
  const std::array point{static_cast<double>(center.x), static_cast<double>(center.y),
                         static_cast<double>(center.z)};
  const auto walls = blocking_walls(spec, constraints, point, limit);
  if (!is_solid(walls, point)) {
    return 0.0F;
  }
  // The nearest fluid lies straight across a face of some wall, or where the
  // faces of two or three meet. The walls stand upright, so that place is made
  // of a point in the plane and a height, each the nearest on its own.
  const auto places = nearest_places(walls, point);
  const auto heights = nearest_heights(walls, point[2]);
  auto least = static_cast<double>(limit);
  for (const auto& place : places) {
    for (const auto& height : heights) {
      const auto distance = std::hypot(place.stated[0] - point[0], place.stated[1] - point[1],
                                       height.stated - point[2]);
      if (distance < least && !is_solid(walls, {place.grown[0], place.grown[1], height.grown})) {
        least = distance;
      }
    }
  }
  return static_cast<float>(least);
}

float room_between_walls(const ConstraintSet& constraints, Vec3 center, float radius) noexcept {
  auto least = radius;
  for (const auto& plane : constraints.planes()) {
    least = std::min(least, dot(center - plane.point, plane.inward_normal));
  }
  for (const auto& sphere : constraints.spheres()) {
    const auto past = norm(center - sphere.center) - sphere.radius;
    least = std::min(least, sphere.allowed_region == ConstraintRegion::outside ? past : -past);
  }
  for (const auto& box : constraints.boxes()) {
    least = std::min(least, clearance(past_faces(box, center), box.allowed_region));
  }
  for (const auto& cylinder : constraints.cylinders()) {
    least = std::min(least, clearance(past_faces(cylinder, center), cylinder.allowed_region));
  }
  return std::max(least, 0.0F) / radius;
}

float fluid_share(const SignalGridSpec& spec, const ConstraintSet& constraints, Vec3 center,
                  float reach) {
  if (!spec.has_obstacles()) {
    return 1.0F;
  }
  return std::max(0.0F, 1.0F - (depth_in_walls(spec, constraints, center, reach) / reach));
}

std::vector<FluidContact> fluid_contacts(const SignalGridSpec& spec,
                                         const ConstraintSet& constraints,
                                         const WorldState& state) {
  const auto geometry = state.geometry_state();
  std::vector<FluidContact> contacts(state.size());
  parallel_for(state.size(), cell_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t cell = begin; cell < end; ++cell) {
      const Vec3 center{geometry.position_x[cell], geometry.position_y[cell],
                        geometry.position_z[cell]};
      const auto radius = geometry.radii[cell];
      const auto stencil = signal_grid_stencil(spec, center);
      auto& contact = contacts[cell];
      contact = {.position = center, .share = fluid_share(spec, constraints, center, radius)};
      if (stencil.entirely_solid && contact.share > 0.0F && !reaches_fluid(spec, center, radius)) {
        const auto site = nearest_fluid_site(spec, center, radius);
        contact.position = site.value_or(center);
        contact.share = site.has_value() ? contact.share : 0.0F;
      }
    }
  });
  return contacts;
}

}  // namespace microsimulator::detail

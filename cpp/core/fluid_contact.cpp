#include "core/fluid_contact.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>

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

// How deep a point lies in a wall, given how far it lies past each pair of
// the wall's faces.
template <std::size_t Axes>
[[nodiscard]] float depth(const std::array<float, Axes>& past, ConstraintRegion allowed) noexcept {
  if (allowed == ConstraintRegion::outside) {
    return std::max(0.0F, -std::ranges::max(past));
  }
  float squared = 0.0F;
  for (const auto distance : past) {
    const auto beyond = std::max(0.0F, distance);
    squared += beyond * beyond;
  }
  return std::sqrt(squared);
}

// How far a point on the cells' side of a wall lies from its surface, and zero
// for a point past it. What is deep in the wall for cells kept inside it is
// clear of it for cells kept out.
template <std::size_t Axes>
[[nodiscard]] float clearance(const std::array<float, Axes>& past,
                              ConstraintRegion allowed) noexcept {
  return depth(past, allowed == ConstraintRegion::outside ? ConstraintRegion::inside
                                                          : ConstraintRegion::outside);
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

float depth_in_walls(const ConstraintSet& constraints, Vec3 center) noexcept {
  float deepest = 0.0F;
  for (const auto& box : constraints.boxes()) {
    deepest = std::max(deepest, depth(past_faces(box, center), box.allowed_region));
  }
  for (const auto& cylinder : constraints.cylinders()) {
    deepest = std::max(deepest, depth(past_faces(cylinder, center), cylinder.allowed_region));
  }
  return deepest;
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
                  float reach) noexcept {
  if (!spec.has_obstacles()) {
    return 1.0F;
  }
  return std::max(0.0F, 1.0F - (depth_in_walls(constraints, center) / reach));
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
      if (stencil.entirely_solid && contact.share > 0.0F) {
        const auto site = nearest_fluid_site(spec, center, radius);
        contact.position = site.value_or(center);
        contact.share = site.has_value() ? contact.share : 0.0F;
      }
    }
  });
  return contacts;
}

}  // namespace microsimulator::detail

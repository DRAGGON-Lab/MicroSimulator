#include "core/cell_weights.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>

namespace microsimulator::detail {
namespace {

[[nodiscard]] std::uint32_t checked_uint(std::size_t value, const char* description) {
  if (value > std::numeric_limits<std::uint32_t>::max()) {
    throw std::overflow_error(std::string(description) + " exceeds the uint32 index space");
  }
  return static_cast<std::uint32_t>(value);
}

// The most sites a tent of `radius` can reach along an axis of `count` sites
// at `spacing`: its 2 radius / spacing sites, one more for a center between
// sites, and two for rounding.
[[nodiscard]] std::uint32_t largest_extent(float radius, float spacing, std::uint32_t count) {
  const auto sites = std::ceil(2.0 * static_cast<double>(radius) / spacing) + 3.0;
  return sites >= count ? count : static_cast<std::uint32_t>(sites);
}

}  // namespace

CellWeightPlan plan_cell_weights(const SignalGridSpec& spec, std::vector<device::float4> centers,
                                 Vec3 least_radius) {
  CellWeightPlan plan;
  auto& grid = plan.grid;
  float widest = 0.0F;
  for (const auto& center : centers) {
    widest = std::max(widest, center.w);
  }
  grid.shape = {spec.shape.x, spec.shape.y, spec.shape.z,
                checked_uint(spec.site_count(), "cell weight site count")};
  grid.origin = {spec.origin.x, spec.origin.y, spec.origin.z, 0.0F};
  grid.spacing = {spec.spacing.x, spec.spacing.y, spec.spacing.z, spec.voxel_volume()};
  grid.least_radius = {least_radius.x, least_radius.y, least_radius.z, 0.0F};
  grid.box = {largest_extent(std::max(widest, least_radius.x), spec.spacing.x, spec.shape.x),
              largest_extent(std::max(widest, least_radius.y), spec.spacing.y, spec.shape.y),
              largest_extent(std::max(widest, least_radius.z), spec.spacing.z, spec.shape.z), 0};
  grid.box.w = checked_uint(static_cast<std::size_t>(grid.box.x) * grid.box.y * grid.box.z,
                            "cell weight box size");
  grid.cell_count = checked_uint(centers.size(), "weighed cell count");
  grid.has_obstacles = spec.has_obstacles() ? 1U : 0U;
  plan.shares.assign(centers.size(), 1.0F);
  plan.centers = std::move(centers);
  static_cast<void>(checked_uint(plan.weight_count(), "cell weight count"));
  return plan;
}

CellWeightPlan plan_exchange(const SignalGridSpec& spec, std::span<const FluidContact> contacts,
                             std::span<const float> radii) {
  const auto along = [](float position, float origin, std::uint32_t count) {
    return count == 1 ? origin : position;
  };
  std::vector<device::float4> centers;
  centers.reserve(contacts.size());
  for (std::size_t cell = 0; cell < contacts.size(); ++cell) {
    const auto& position = contacts[cell].position;
    centers.push_back({along(position.x, spec.origin.x, spec.shape.x),
                       along(position.y, spec.origin.y, spec.shape.y),
                       along(position.z, spec.origin.z, spec.shape.z),
                       exchange_radius_per_cell_radius * radii[cell]});
  }
  auto plan = plan_cell_weights(spec, std::move(centers), spec.spacing);
  std::ranges::transform(contacts, plan.shares.begin(), &FluidContact::share);
  return plan;
}

}  // namespace microsimulator::detail

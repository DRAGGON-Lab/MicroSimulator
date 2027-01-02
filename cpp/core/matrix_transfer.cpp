#include <algorithm>
#include <array>
#include <cmath>
#include <numbers>

#include "core/flow_grid.hpp"
#include "core/fluid_contact.hpp"
#include "core/matrix.hpp"
#include "core/random.hpp"
#include "core/shedding.hpp"

namespace microsimulator::detail {
namespace {
MatrixAxis axis_at(CellGeometryView g, std::size_t i) {
  const Vec3 center{g.position_x[i], g.position_y[i], g.position_z[i]};
  const Vec3 direction{g.direction_x[i], g.direction_y[i], g.direction_z[i]};
  const auto arm = direction * (g.lengths[i] * 0.5f);
  return {center - arm, center + arm};
}

float distance_to_axis(MatrixAxis axis, Vec3 point) {
  const auto segment = axis.second - axis.first;
  const auto offset = point - axis.first;
  const auto length2 = dot(segment, segment);
  if (length2 == 0) return norm(offset);
  return norm(offset - segment * std::clamp(dot(offset, segment) / length2, 0.f, 1.f));
}

// Fraction of a rectangular face inside the hydrated capsule. Convexity
// certifies full rectangles. Only resolve the boundary to sub-voxel scale.
double coverage(MatrixAxis axis, double radius, Vec3 center, Vec3 u, Vec3 v, int depth) {
  const auto d = distance_to_axis(axis, center);
  if (d >= radius + norm(u + v)) return 0;
  if (depth == 0) return d < radius ? 1 : 0;
  if (distance_to_axis(axis, center + u + v) <= radius &&
      distance_to_axis(axis, center + u - v) <= radius &&
      distance_to_axis(axis, center - u + v) <= radius &&
      distance_to_axis(axis, center - u - v) <= radius)
    return 1;
  u = u * 0.5f;
  v = v * 0.5f;
  double sum = 0;
  for (const auto p : {center + u + v, center + u - v, center - u + v, center - u - v})
    sum += coverage(axis, radius, p, u, v, depth - 1);
  return sum * 0.25;
}

// Only visit nearby fluid sites. The sorted face table already excludes ports.
void footprint(const SignalGridSpec& grid, std::span<const MatrixFace> faces, MatrixAxis axis,
               double radius, double weight, std::map<std::size_t, double>& patch) {
  const FlowGridLayout layout(grid);
  const auto& h = layout.spacing();
  const auto a = axis.first - grid.origin, b = axis.second - grid.origin;
  const std::array first{a.x, a.y, a.z}, second{b.x, b.y, b.z};
  std::array<std::uint32_t, 3> low{}, high{};
  for (unsigned k = 0; k < 3; ++k) {
    const auto n = static_cast<double>(layout.dimensions()[k]);
    low[k] = static_cast<std::uint32_t>(
        std::clamp(std::ceil((std::min(first[k], second[k]) - radius) / h[k] - 0.5), 0., n));
    high[k] = static_cast<std::uint32_t>(
        std::clamp(std::floor((std::max(first[k], second[k]) + radius) / h[k] + 0.5) + 1, 0., n));
  }
  const std::array half{Vec3{h[0] / 2, 0, 0}, Vec3{0, h[1] / 2, 0}, Vec3{0, 0, h[2] / 2}};
  for (auto x = low[0]; x < high[0]; ++x)
    for (auto y = low[1]; y < high[1]; ++y)
      for (auto z = low[2]; z < high[2]; ++z) {
        const auto key = 6 * layout.site_index(x, y, z);
        auto it = std::ranges::lower_bound(faces, key, {}, &MatrixFace::key);
        for (; it != faces.end() && it->key < key + 6; ++it) {
          const auto side = it->key - key, k = side / 2;
          const float sign = side % 2 ? 1.f : -1.f;
          const auto center = grid.origin +
                              Vec3{h[0] * static_cast<float>(x), h[1] * static_cast<float>(y),
                                   h[2] * static_cast<float>(z)} +
                              half[k] * sign;
          // Exclude the far side of a thin solid wall.
          if (dot((axis.first + axis.second) * 0.5f - center, half[k]) * sign > 0) continue;
          const auto part = coverage(axis, radius, center, half[(k + 1) % 3], half[(k + 2) % 3], 5);
          if (part > 0)
            patch[static_cast<std::size_t>(it - faces.begin())] += weight * part * it->area;
        }
      }
}

void deposit(MatrixPool& pool, const WorldState& world, const SignalGridSpec& grid,
             std::span<const MatrixFace> faces, std::span<const MatrixAxis> start, double dt) {
  const auto g = world.geometry_state();
  const auto saturation = pool.rule.wall_adsorption->saturation_density;
  struct Request {
    CellId cell;
    std::size_t face;
    double amount;
  };
  std::vector<Request> requests;
  std::vector<double> demand(faces.size());
  const auto spacing = std::min({grid.spacing.x, grid.spacing.y, grid.spacing.z});
  for (std::size_t i = 0; i < g.size(); ++i) {
    const auto mass = pool.amount(g.ids[i]);
    if (mass <= 0) continue;
    const auto end = axis_at(g, i);
    const auto thickness = pool.thickness(world, static_cast<Slot>(i));
    const auto travel =
        std::max(norm(end.first - start[i].first), norm(end.second - start[i].second));
    const auto samples = std::max(1., std::ceil(2. * travel / std::min(spacing, g.radii[i])));
    if (!(samples <= 4096)) throw ModelError("EPS contact sweep too long, shorten the time step");
    std::map<std::size_t, double> patch;
    for (int j = 0; j < static_cast<int>(samples); ++j) {
      const auto t = static_cast<float>((j + 0.5) / samples);
      const MatrixAxis axis{start[i].first + (end.first - start[i].first) * t,
                            start[i].second + (end.second - start[i].second) * t};
      footprint(grid, faces, axis, g.radii[i] + thickness, 1. / samples, patch);
    }
    // Freeze free wall capacity and integrate the total first-order loss
    // once per donor. Allocate that loss across all contacted faces.
    double area = 0;
    for (auto& [face, w] : patch) {
      w *= std::max(0., 1. - pool.wall[face] / (faces[face].area * saturation));
      area += w;
    }
    if (area <= 0) continue;
    const double surface = effective_cell_surface_area(g.lengths[i], g.radii[i]);
    const auto sent = mass * -std::expm1(-pool.rule.deposition_rate * dt * area / surface);
    for (const auto& [face, w] : patch) {
      const auto amount = sent * (w / area);
      if (amount <= 0) continue;
      demand[face] += amount;
      requests.push_back({g.ids[i], face, amount});
    }
  }
  // All cells compete for the same remaining capacity, independent of order.
  std::vector<double> scale(faces.size(), 1.);
  for (std::size_t f = 0; f < faces.size(); ++f) {
    const double free = std::max(0., faces[f].area * saturation - pool.wall[f]);
    if (demand[f] > free) scale[f] = free / demand[f];
  }
  for (const auto& r : requests) {
    auto& held = pool.bound.at(r.cell);
    const double amount = std::min(held, r.amount * scale[r.face]);
    held -= amount;
    pool.wall[r.face] += amount;
  }
}

bool fits(const MatrixState& matrix, CellGeometryView g, const ConstraintSet& walls,
          const SignalGridSpec& grid, Vec3 p, float r) {
  if (room_between_walls(walls, p, r) < 1 || fluid_share(grid, walls, p, r) < 1) return false;
  const auto offset = p - grid.origin;
  const FlowGridLayout layout(grid);
  const std::array coord{offset.x, offset.y, offset.z};
  for (unsigned k = 0; k < 3; ++k) {
    const auto h = layout.spacing()[k];
    if (!(coord[k] >= r - h * 0.5 && coord[k] + r <= (layout.dimensions()[k] - 0.5) * h))
      return false;
  }
  for (std::size_t j = 0; j < g.size(); ++j)
    if (distance_to_axis(axis_at(g, j), p) < g.radii[j] + r) return false;
  for (const auto& [index, other] : matrix.pools)
    for (const auto& [id, particle] : other.fragments)
      if (norm(particle.center - p) < r + particle.radius(other.rule.density)) return false;
  return true;
}
}  // namespace

double MatrixFragment::radius(double density) const {
  return std::cbrt(0.75 * amount / (std::numbers::pi * density));
}

std::vector<MatrixAxis> MatrixState::start_axes(const WorldState& world) const {
  std::vector<MatrixAxis> axes;
  if (std::ranges::any_of(pools, [](const auto& p) { return p.second.rule.deposition_rate > 0; })) {
    const auto g = world.geometry_state();
    for (std::size_t i = 0; i < g.size(); ++i) axes.push_back(axis_at(g, i));
  }
  return axes;
}

void MatrixState::transfer(const WorldState& world, const SignalGridSpec& grid,
                           const ConstraintSet& walls, std::span<const MatrixAxis> start, double dt,
                           std::uint64_t seed, std::uint64_t step) {
  const auto g = world.geometry_state();
  CellId last = first_fragment - 1;
  for (const auto& [index, pool] : pools) last = std::max(last, pool.last_fragment);
  for (auto& [index, pool] : pools) {
    if (pool.rule.deposition_rate > 0) deposit(pool, world, grid, faces, start, dt);
    if (!pool.rule.aggregation) continue;
    const auto& aggregation = *pool.rule.aggregation;
    // One trial per cell and material at the end of the step. Only a
    // successful placement transfers mass. Failed trials retain the coat.
    for (std::size_t i = 0; i < g.size(); ++i) {
      const auto thickness = pool.thickness(world, static_cast<Slot>(i));
      if (thickness <= aggregation.shedding_thickness) continue;
      auto& mass = pool.bound.at(g.ids[i]);
      MatrixFragment candidate{{}, mass * aggregation.shedding_fraction};
      const auto radius = static_cast<float>(candidate.radius(pool.rule.density));
      if (!(radius > 0 && std::isfinite(radius) && mass - candidate.amount < mass))
        throw ModelError("EPS fragment is outside the representable range");
      const Vec3 center{g.position_x[i], g.position_y[i], g.position_z[i]};
      const Vec3 direction{g.direction_x[i], g.direction_y[i], g.direction_z[i]};
      for (std::uint32_t attempt = 0; attempt < 8; ++attempt) {
        DrawKey key{.seed = seed ^ mix(index),
                    .cell = g.ids[i],
                    .step = step,
                    .purpose = DrawPurpose::eps_fragment,
                    .index = 4 * attempt};
        const auto height = draw_unit(key);
        ++key.index;
        candidate.center =
            shed_place(center, direction, g.lengths[i], g.radii[i] + static_cast<float>(thickness),
                       radius, height, draw_direction(key, false));
        if (!fits(*this, g, walls, grid, candidate.center, radius)) continue;
        pool.last_fragment = ++last;
        if (pool.last_fragment >= fragment_limit) throw ModelError("EPS fragment ID exhausted");
        pool.fragments.emplace(pool.last_fragment, candidate);
        mass -= candidate.amount;
        break;
      }
    }
  }
}
}  // namespace microsimulator::detail

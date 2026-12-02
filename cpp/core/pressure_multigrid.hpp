#pragma once

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "core/flow_system.hpp"

namespace microsimulator::detail {

// One grid of the hierarchy that preconditions L = -D M^-1 G, the pressure
// operator of a resolved block system. A level holds L as a seven-point
// stencil over its sites: (L p)_i = diagonal_i p_i - sum of weight * p_j over
// the six neighbors j. A site with a zero diagonal is not part of the level.
struct PressureLevel {
  std::array<std::uint32_t, 3> dimensions{};
  // Whether the next level halves each axis.
  std::array<std::uint32_t, 3> halved{};
  std::vector<float> diagonal;
  // The weight toward the lower and the upper neighbor along each axis, at
  // [axis * site_count + site].
  std::vector<float> lower;
  std::vector<float> upper;

  [[nodiscard]] std::size_t site_count() const noexcept {
    return static_cast<std::size_t>(dimensions[0]) * dimensions[1] * dimensions[2];
  }

  [[nodiscard]] std::size_t site_index(std::uint32_t x, std::uint32_t y,
                                       std::uint32_t z) const noexcept {
    return (static_cast<std::size_t>(x) * dimensions[1] + y) * dimensions[2] + z;
  }
};

// The weight of damped Jacobi and the sweeps a cycle makes on the way down a
// level, on the way up, and at the coarsest level.
inline constexpr float pressure_smoothing_weight = 0.8F;
inline constexpr std::uint32_t pressure_smoothing_sweeps = 2;
inline constexpr std::uint32_t pressure_coarsest_sweeps = 8;

// The levels of a block system's pressure operator over the sites an open
// face holds, finest first. Each coarser level joins the sites of the one
// before in blocks of two along every axis that has more than one site. A
// coarse weight is the sum of the fine weights that cross between two blocks,
// halved along a halved axis, where the centres it joins stand twice as far
// apart. That is the operator a discretisation of the coarse grid gives, and
// it joins two blocks only where fluid joins their sites.
[[nodiscard]] inline std::vector<PressureLevel> make_pressure_levels(
    const ResolvedFlowSystem& system, std::span<const float> held) {
  const auto& layout = system.layout();
  std::vector<PressureLevel> levels(1);
  // What the open exterior faces add to each site's diagonal, by axis.
  std::vector<double> boundary;
  {
    auto& level = levels.front();
    level.dimensions = layout.dimensions();
    const auto count = layout.site_count();
    level.diagonal.assign(count, 0.0F);
    level.lower.assign(3 * count, 0.0F);
    level.upper.assign(3 * count, 0.0F);
    boundary.assign(3 * count, 0.0);
    for (std::size_t site = 0; site < count; ++site) {
      if (held[site] == 0.0F) {
        continue;
      }
      const auto coordinates = layout.site_coordinates(site);
      double diagonal = 0.0;
      for (std::size_t axis = 0; axis < 3; ++axis) {
        auto above = coordinates;
        ++above[axis];
        const std::array<std::size_t, 2> faces{
            layout.face_index(axis, coordinates[0], coordinates[1], coordinates[2]),
            layout.face_index(axis, above[0], above[1], above[2])};
        for (std::size_t side = 0; side < 2; ++side) {
          const auto face = faces[side];
          if (system.active()[face] == 0 || system.diagonal()[face] <= 0.0F) {
            continue;
          }
          const auto weight = 1.0 / (static_cast<double>(system.diagonal()[face]) *
                                     layout.spacing()[axis] * layout.spacing()[axis]);
          diagonal += weight;
          if (layout.neighbor_site(site, axis, side == 0 ? -1 : 1).has_value()) {
            (side == 0 ? level.lower : level.upper)[axis * count + site] =
                static_cast<float>(weight);
          } else {
            boundary[axis * count + site] += weight;
          }
        }
      }
      level.diagonal[site] = static_cast<float>(diagonal);
    }
  }
  while (true) {
    auto& fine = levels.back();
    PressureLevel coarse;
    bool smaller = false;
    for (std::size_t axis = 0; axis < 3; ++axis) {
      fine.halved[axis] = fine.dimensions[axis] > 1 ? 1 : 0;
      coarse.dimensions[axis] = (fine.dimensions[axis] + 1) / 2;
      smaller = smaller || fine.halved[axis] != 0;
    }
    if (!smaller) {
      break;
    }
    const auto fine_count = fine.site_count();
    const auto count = coarse.site_count();
    std::vector<double> diagonal(count, 0.0);
    std::vector<double> lower(3 * count, 0.0);
    std::vector<double> upper(3 * count, 0.0);
    std::vector<double> coarse_boundary(3 * count, 0.0);
    for (std::uint32_t x = 0; x < fine.dimensions[0]; ++x) {
      for (std::uint32_t y = 0; y < fine.dimensions[1]; ++y) {
        for (std::uint32_t z = 0; z < fine.dimensions[2]; ++z) {
          const auto site = fine.site_index(x, y, z);
          if (fine.diagonal[site] <= 0.0F) {
            continue;
          }
          const std::array<std::uint32_t, 3> at{x, y, z};
          const auto parent =
              coarse.site_index(x >> fine.halved[0], y >> fine.halved[1], z >> fine.halved[2]);
          for (std::size_t axis = 0; axis < 3; ++axis) {
            const auto scale = fine.halved[axis] != 0 ? 0.5 : 1.0;
            coarse_boundary[axis * count + parent] += scale * boundary[axis * fine_count + site];
            const auto weight = static_cast<double>(fine.upper[axis * fine_count + site]);
            if (weight <= 0.0) {
              continue;
            }
            auto next = at;
            ++next[axis];
            const auto beyond = coarse.site_index(
                next[0] >> fine.halved[0], next[1] >> fine.halved[1], next[2] >> fine.halved[2]);
            if (beyond != parent) {
              upper[axis * count + parent] += scale * weight;
              lower[axis * count + beyond] += scale * weight;
            }
          }
        }
      }
    }
    coarse.diagonal.resize(count);
    coarse.lower.resize(3 * count);
    coarse.upper.resize(3 * count);
    for (std::size_t site = 0; site < count; ++site) {
      for (std::size_t axis = 0; axis < 3; ++axis) {
        const auto entry = axis * count + site;
        diagonal[site] += lower[entry] + upper[entry] + coarse_boundary[entry];
        coarse.lower[entry] = static_cast<float>(lower[entry]);
        coarse.upper[entry] = static_cast<float>(upper[entry]);
      }
      coarse.diagonal[site] = static_cast<float>(diagonal[site]);
    }
    boundary = std::move(coarse_boundary);
    levels.push_back(std::move(coarse));
  }
  return levels;
}

// One cycle down the levels and back, as calls on a backend's own vectors.
// Each level has a right-hand side and a correction. `clear(level)` zeroes a
// level's correction; `smooth(level, sweeps)` makes damped Jacobi sweeps on
// it; `restrict_residual(level)` sets the next level's right-hand side to the
// sum, over each of its blocks, of this level's residual; `prolong(level)`
// adds the next level's correction to this one's, each site taking its
// block's. With equal sweeps down and up and a correction that starts at
// zero, the cycle is a symmetric positive map of the finest right-hand side.
template <typename Clear, typename Smooth, typename Restrict, typename Prolong>
void pressure_cycle(std::size_t level_count, Clear&& clear, Smooth&& smooth,
                    Restrict&& restrict_residual, Prolong&& prolong) {
  for (std::size_t level = 0; level + 1 < level_count; ++level) {
    clear(level);
    smooth(level, pressure_smoothing_sweeps);
    restrict_residual(level);
  }
  clear(level_count - 1);
  smooth(level_count - 1, pressure_coarsest_sweeps);
  for (std::size_t level = level_count - 1; level-- > 0;) {
    prolong(level);
    smooth(level, pressure_smoothing_sweeps);
  }
}

}  // namespace microsimulator::detail

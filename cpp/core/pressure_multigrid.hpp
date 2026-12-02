#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <span>
#include <stdexcept>
#include <vector>

#include "core/flow_system.hpp"

namespace microsimulator::detail {

// One grid of a hierarchy that preconditions a symmetric positive operator
// with a seven-point stencil: the pressure operator L = -D M^-1 G of a
// resolved block system, or the momentum operator of one velocity component.
// A level holds the operator over its lattice: (A x)_i = diagonal_i x_i - sum
// of weight * x_j over the six neighbors j. A point with a zero diagonal is
// not part of the level.
struct PressureLevel {
  std::array<std::uint32_t, 3> dimensions{};
  // Whether the next level halves each axis, and by how much an index along
  // it is shifted before it is halved: the next level's point (i + shift) / 2
  // joins this level's point i.
  std::array<std::uint32_t, 3> halved{};
  std::array<std::uint32_t, 3> shift{};
  std::vector<float> diagonal;
  // The weight toward the lower and the upper neighbor along each axis, at
  // [axis * site_count + site].
  std::vector<float> lower;
  std::vector<float> upper;
  // The inverse of the operator over the coarsest level's points, row by
  // row, and empty on every other level.
  std::vector<float> inverse;

  [[nodiscard]] std::size_t site_count() const noexcept {
    return static_cast<std::size_t>(dimensions[0]) * dimensions[1] * dimensions[2];
  }

  [[nodiscard]] std::size_t site_index(std::uint32_t x, std::uint32_t y,
                                       std::uint32_t z) const noexcept {
    return (static_cast<std::size_t>(x) * dimensions[1] + y) * dimensions[2] + z;
  }

  // The point of the next level that joins this level's point.
  [[nodiscard]] std::array<std::uint32_t, 3> parent(std::uint32_t x, std::uint32_t y,
                                                    std::uint32_t z) const noexcept {
    return {halved[0] != 0 ? (x + shift[0]) >> 1 : x, halved[1] != 0 ? (y + shift[1]) >> 1 : y,
            halved[2] != 0 ? (z + shift[2]) >> 1 : z};
  }
};

// The weight of damped Jacobi and the sweeps a cycle makes on a level on the
// way down and on the way up.
inline constexpr float pressure_smoothing_weight = 0.8F;
inline constexpr std::uint32_t pressure_smoothing_sweeps = 2;
// The lattice at which a hierarchy stops, where the operator is inverted
// outright: one pass and an exact answer, where sweeps over ever smaller
// lattices would be many passes and an inexact one.
inline constexpr std::size_t pressure_coarsest_points = 256;

// The inverse of a level's operator over its points, row by row. A point
// that is not part of the level has a zero row and column. The operator is
// positive but may leave a constant free, as a momentum operator between no
// walls does, so a small part of its largest diagonal is added first.
[[nodiscard]] inline std::vector<float> invert_level(const PressureLevel& level) {
  const auto count = level.site_count();
  std::vector<double> matrix(count * count, 0.0);
  double largest = 0.0;
  for (std::uint32_t x = 0; x < level.dimensions[0]; ++x) {
    for (std::uint32_t y = 0; y < level.dimensions[1]; ++y) {
      for (std::uint32_t z = 0; z < level.dimensions[2]; ++z) {
        const auto site = level.site_index(x, y, z);
        if (level.diagonal[site] <= 0.0F) {
          continue;
        }
        matrix[site * count + site] = level.diagonal[site];
        largest = std::max(largest, static_cast<double>(level.diagonal[site]));
        const std::array<std::uint32_t, 3> at{x, y, z};
        for (std::size_t axis = 0; axis < 3; ++axis) {
          const auto entry = axis * count + site;
          if (level.lower[entry] > 0.0F) {
            auto next = at;
            --next[axis];
            matrix[site * count + level.site_index(next[0], next[1], next[2])] =
                -static_cast<double>(level.lower[entry]);
          }
          if (level.upper[entry] > 0.0F) {
            auto next = at;
            ++next[axis];
            matrix[site * count + level.site_index(next[0], next[1], next[2])] =
                -static_cast<double>(level.upper[entry]);
          }
        }
      }
    }
  }
  // Cholesky factors of the points that are part of the level, in place.
  std::vector<std::size_t> points;
  for (std::size_t site = 0; site < count; ++site) {
    if (level.diagonal[site] > 0.0F) {
      matrix[site * count + site] += 1.0e-7 * largest;
      points.push_back(site);
    }
  }
  const auto size = points.size();
  std::vector<double> factor(size * size, 0.0);
  for (std::size_t row = 0; row < size; ++row) {
    for (std::size_t column = 0; column <= row; ++column) {
      auto sum = matrix[points[row] * count + points[column]];
      for (std::size_t k = 0; k < column; ++k) {
        sum -= factor[row * size + k] * factor[column * size + k];
      }
      if (row == column) {
        if (!(sum > 0.0)) {
          throw std::runtime_error("a multigrid level's coarsest operator is not positive");
        }
        factor[row * size + row] = std::sqrt(sum);
      } else {
        factor[row * size + column] = sum / factor[column * size + column];
      }
    }
  }
  // The inverse, a column at a time, by the two triangular solves.
  std::vector<float> inverse(count * count, 0.0F);
  std::vector<double> column(size);
  for (std::size_t target = 0; target < size; ++target) {
    for (std::size_t row = 0; row < size; ++row) {
      auto sum = row == target ? 1.0 : 0.0;
      for (std::size_t k = 0; k < row; ++k) {
        sum -= factor[row * size + k] * column[k];
      }
      column[row] = sum / factor[row * size + row];
    }
    for (std::size_t row = size; row-- > 0;) {
      auto sum = column[row];
      for (std::size_t k = row + 1; k < size; ++k) {
        sum -= factor[k * size + row] * column[k];
      }
      column[row] = sum / factor[row * size + row];
    }
    for (std::size_t row = 0; row < size; ++row) {
      inverse[points[row] * count + points[target]] = static_cast<float>(column[row]);
    }
  }
  return inverse;
}

// Adds the coarser levels of an operator whose finest level is given. Each
// joins the points of the level before in blocks of two along every axis it
// can shorten. A coarse weight is the sum of the fine weights that cross
// between two blocks, halved along a halved axis, where the centres it joins
// stand twice as far apart. That is the operator a discretisation of the
// coarse lattice gives, and it joins two blocks only where the fine operator
// joins their points.
//
// What a point's diagonal holds beyond its weights is given apart, since it
// coarsens by its kind. `boundary`, at [axis * count + point], is what a held
// value beyond the point along an axis adds, and is halved with that axis.
// `mass`, per point, is what acts on the point's own value alone, and adds.
inline void coarsen_levels(std::vector<PressureLevel>& levels, std::vector<double> boundary,
                           std::vector<double> mass, const std::array<std::uint32_t, 3>& shift) {
  while (true) {
    auto& fine = levels.back();
    fine.shift = shift;
    PressureLevel coarse;
    bool smaller = false;
    for (std::size_t axis = 0; axis < 3; ++axis) {
      const auto count = fine.dimensions[axis];
      const auto joined = count > 1 ? ((count - 1 + shift[axis]) >> 1) + 1 : 1;
      fine.halved[axis] = joined < count ? 1 : 0;
      coarse.dimensions[axis] = fine.halved[axis] != 0 ? joined : count;
      smaller = smaller || fine.halved[axis] != 0;
    }
    if (!smaller || fine.site_count() <= pressure_coarsest_points) {
      fine.halved = {0, 0, 0};
      fine.inverse = invert_level(fine);
      break;
    }
    const auto fine_count = fine.site_count();
    const auto count = coarse.site_count();
    std::vector<double> diagonal(count, 0.0);
    std::vector<double> lower(3 * count, 0.0);
    std::vector<double> upper(3 * count, 0.0);
    std::vector<double> coarse_boundary(3 * count, 0.0);
    std::vector<double> coarse_mass(count, 0.0);
    for (std::uint32_t x = 0; x < fine.dimensions[0]; ++x) {
      for (std::uint32_t y = 0; y < fine.dimensions[1]; ++y) {
        for (std::uint32_t z = 0; z < fine.dimensions[2]; ++z) {
          const auto site = fine.site_index(x, y, z);
          if (fine.diagonal[site] <= 0.0F) {
            continue;
          }
          const std::array<std::uint32_t, 3> at{x, y, z};
          const auto above = fine.parent(x, y, z);
          const auto parent = coarse.site_index(above[0], above[1], above[2]);
          coarse_mass[parent] += mass[site];
          for (std::size_t axis = 0; axis < 3; ++axis) {
            const auto scale = fine.halved[axis] != 0 ? 0.5 : 1.0;
            coarse_boundary[axis * count + parent] += scale * boundary[axis * fine_count + site];
            const auto weight = static_cast<double>(fine.upper[axis * fine_count + site]);
            if (weight <= 0.0) {
              continue;
            }
            auto next = at;
            ++next[axis];
            const auto beside = fine.parent(next[0], next[1], next[2]);
            const auto beyond = coarse.site_index(beside[0], beside[1], beside[2]);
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
      diagonal[site] = coarse_mass[site];
      for (std::size_t axis = 0; axis < 3; ++axis) {
        const auto entry = axis * count + site;
        diagonal[site] += lower[entry] + upper[entry] + coarse_boundary[entry];
        coarse.lower[entry] = static_cast<float>(lower[entry]);
        coarse.upper[entry] = static_cast<float>(upper[entry]);
      }
      coarse.diagonal[site] = static_cast<float>(diagonal[site]);
    }
    boundary = std::move(coarse_boundary);
    mass = std::move(coarse_mass);
    levels.push_back(std::move(coarse));
  }
}

// The levels of a block system's pressure operator over the sites an open
// face holds, finest first.
[[nodiscard]] inline std::vector<PressureLevel> make_pressure_levels(
    const ResolvedFlowSystem& system, std::span<const float> held) {
  const auto& layout = system.layout();
  std::vector<PressureLevel> levels(1);
  auto& level = levels.front();
  level.dimensions = layout.dimensions();
  const auto count = layout.site_count();
  level.diagonal.assign(count, 0.0F);
  level.lower.assign(3 * count, 0.0F);
  level.upper.assign(3 * count, 0.0F);
  // What the open exterior faces add to each site's diagonal, by axis.
  std::vector<double> boundary(3 * count, 0.0);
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
          (side == 0 ? level.lower : level.upper)[axis * count + site] = static_cast<float>(weight);
        } else {
          boundary[axis * count + site] += weight;
        }
      }
    }
    level.diagonal[site] = static_cast<float>(diagonal);
  }
  coarsen_levels(levels, std::move(boundary), std::vector<double>(count, 0.0), {0, 0, 0});
  return levels;
}

// The levels of a block system's momentum operator for each velocity
// component, finest first, over the component's own lattice of faces. Along
// the component's axis that lattice has one point more than the grid has
// sites, and its blocks are shifted by one so that the faces of the grid's
// two ends stand alone.
[[nodiscard]] inline std::array<std::vector<PressureLevel>, 3> make_momentum_levels(
    const ResolvedFlowSystem& system) {
  const auto& layout = system.layout();
  std::array<std::vector<PressureLevel>, 3> hierarchy;
  for (std::size_t component = 0; component < 3; ++component) {
    auto& levels = hierarchy[component];
    levels.resize(1);
    auto& level = levels.front();
    level.dimensions = layout.face_dimensions(component);
    const auto count = layout.face_count(component);
    const auto offset = layout.face_offsets()[component];
    level.diagonal.assign(count, 0.0F);
    level.lower.assign(3 * count, 0.0F);
    level.upper.assign(3 * count, 0.0F);
    std::vector<double> boundary(3 * count, 0.0);
    std::vector<double> mass(count, 0.0);
    for (std::size_t local = 0; local < count; ++local) {
      const auto index = offset + local;
      if (system.active()[index] == 0) {
        continue;
      }
      mass[local] = static_cast<double>(system.face_drag()[index]);
      double diagonal = mass[local];
      for (std::size_t axis = 0; axis < 3; ++axis) {
        if (layout.dimensions()[axis] == 1) {
          continue;
        }
        const auto weight =
            1.0 / (static_cast<double>(layout.spacing()[axis]) * layout.spacing()[axis]);
        for (const auto side : {-1, 1}) {
          const auto neighbor = layout.neighbor_face(index, axis, side);
          if (neighbor.has_value() && system.active()[*neighbor] != 0) {
            (side < 0 ? level.lower : level.upper)[axis * count + local] =
                static_cast<float>(weight);
            diagonal += weight;
            continue;
          }
          // Along its own axis a face meets a face that carries no flow as a
          // held zero, and the grid's end as its own value. Across it, a face
          // that exists holds zero, and a wall holds the opposite value.
          auto held = 0.0;
          if (axis == component) {
            held = neighbor.has_value() ? weight : 0.0;
          } else {
            held = neighbor.has_value() && system.exists()[*neighbor] != 0 ? weight : 2.0 * weight;
          }
          boundary[axis * count + local] += held;
          diagonal += held;
        }
      }
      level.diagonal[local] = static_cast<float>(diagonal);
    }
    std::array<std::uint32_t, 3> shift{0, 0, 0};
    shift[component] = 1;
    coarsen_levels(levels, std::move(boundary), std::move(mass), shift);
  }
  return hierarchy;
}

// One cycle down the levels and back, as calls on a backend's own vectors.
// Each level has a right-hand side and a correction. `clear(level)` zeroes a
// level's correction; `smooth(level, sweeps)` makes damped Jacobi sweeps on
// it; `restrict_residual(level)` sets the next level's right-hand side to the
// sum, over each of its blocks, of this level's residual; `prolong(level)`
// adds the next level's correction to this one's, each point taking its
// block's; and `solve(level)` sets the coarsest level's correction to its
// inverse times its right-hand side. With equal sweeps down and up and a
// correction that starts at zero, the cycle is a symmetric positive map of
// the finest right-hand side.
template <typename Clear, typename Smooth, typename Restrict, typename Prolong, typename Solve>
void pressure_cycle(std::size_t level_count, Clear&& clear, Smooth&& smooth,
                    Restrict&& restrict_residual, Prolong&& prolong, Solve&& solve,
                    std::size_t level = 0) {
  if (level + 1 == level_count) {
    solve(level);
    return;
  }
  clear(level);
  smooth(level, pressure_smoothing_sweeps);
  restrict_residual(level);
  pressure_cycle(level_count, clear, smooth, restrict_residual, prolong, solve, level + 1);
  prolong(level);
  smooth(level, pressure_smoothing_sweeps);
}

}  // namespace microsimulator::detail

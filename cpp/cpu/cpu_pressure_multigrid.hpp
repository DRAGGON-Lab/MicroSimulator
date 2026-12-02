#pragma once

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "core/pressure_multigrid.hpp"

namespace microsimulator {

// The CPU backend's vectors and stencils for a cycle over the levels of a
// block system's pressure operator.
class PressureMultigrid {
 public:
  PressureMultigrid(const detail::ResolvedFlowSystem& system, std::span<const float> held)
      : levels_(detail::make_pressure_levels(system, held)) {
    for (const auto& level : levels_) {
      sought_.emplace_back(level.site_count(), 0.0);
      correction_.emplace_back(level.site_count(), 0.0);
      scratch_.emplace_back(level.site_count(), 0.0);
    }
  }

  // output = the cycle's answer to `input`.
  void apply(std::span<const double> input, std::vector<double>& output) {
    std::copy(input.begin(), input.end(), sought_.front().begin());
    detail::pressure_cycle(
        levels_.size(),
        [&](std::size_t level) {
          std::fill(correction_[level].begin(), correction_[level].end(), 0.0);
        },
        [&](std::size_t level, std::uint32_t sweeps) {
          for (std::uint32_t sweep = 0; sweep < sweeps; ++sweep) {
            smooth(level);
          }
        },
        [&](std::size_t level) { restrict_residual(level); },
        [&](std::size_t level) { prolong(level); });
    output.assign(correction_.front().begin(), correction_.front().end());
  }

 private:
  // b - L x at one site of a level.
  [[nodiscard]] static double residual(const detail::PressureLevel& level,
                                       std::span<const double> sought,
                                       std::span<const double> correction, std::uint32_t x,
                                       std::uint32_t y, std::uint32_t z) {
    const auto count = level.site_count();
    const auto site = level.site_index(x, y, z);
    auto value = sought[site] - level.diagonal[site] * correction[site];
    const std::array<std::uint32_t, 3> at{x, y, z};
    for (std::size_t axis = 0; axis < 3; ++axis) {
      const auto entry = axis * count + site;
      if (level.lower[entry] > 0.0F) {
        auto next = at;
        --next[axis];
        value += level.lower[entry] * correction[level.site_index(next[0], next[1], next[2])];
      }
      if (level.upper[entry] > 0.0F) {
        auto next = at;
        ++next[axis];
        value += level.upper[entry] * correction[level.site_index(next[0], next[1], next[2])];
      }
    }
    return value;
  }

  void smooth(std::size_t index) {
    const auto& level = levels_[index];
    auto& correction = correction_[index];
    auto& next = scratch_[index];
    detail::parallel_for(level.dimensions[0], 1, [&](std::size_t begin, std::size_t end) {
      for (auto x = static_cast<std::uint32_t>(begin); x < end; ++x) {
        for (std::uint32_t y = 0; y < level.dimensions[1]; ++y) {
          for (std::uint32_t z = 0; z < level.dimensions[2]; ++z) {
            const auto site = level.site_index(x, y, z);
            next[site] =
                level.diagonal[site] > 0.0F
                    ? correction[site] + detail::pressure_smoothing_weight *
                                             residual(level, sought_[index], correction, x, y, z) /
                                             level.diagonal[site]
                    : 0.0;
          }
        }
      }
    });
    correction.swap(next);
  }

  void restrict_residual(std::size_t index) {
    const auto& fine = levels_[index];
    const auto& coarse = levels_[index + 1];
    auto& target = sought_[index + 1];
    detail::parallel_for(coarse.dimensions[0], 1, [&](std::size_t begin, std::size_t end) {
      for (auto x = static_cast<std::uint32_t>(begin); x < end; ++x) {
        for (std::uint32_t y = 0; y < coarse.dimensions[1]; ++y) {
          for (std::uint32_t z = 0; z < coarse.dimensions[2]; ++z) {
            double sum = 0.0;
            for (std::uint32_t i = 0; i <= fine.halved[0]; ++i) {
              for (std::uint32_t j = 0; j <= fine.halved[1]; ++j) {
                for (std::uint32_t k = 0; k <= fine.halved[2]; ++k) {
                  const std::array<std::uint32_t, 3> child{(x << fine.halved[0]) + i,
                                                           (y << fine.halved[1]) + j,
                                                           (z << fine.halved[2]) + k};
                  if (child[0] < fine.dimensions[0] && child[1] < fine.dimensions[1] &&
                      child[2] < fine.dimensions[2] &&
                      fine.diagonal[fine.site_index(child[0], child[1], child[2])] > 0.0F) {
                    sum += residual(fine, sought_[index], correction_[index], child[0], child[1],
                                    child[2]);
                  }
                }
              }
            }
            target[coarse.site_index(x, y, z)] = sum;
          }
        }
      }
    });
  }

  void prolong(std::size_t index) {
    const auto& fine = levels_[index];
    const auto& coarse = levels_[index + 1];
    auto& correction = correction_[index];
    detail::parallel_for(fine.dimensions[0], 1, [&](std::size_t begin, std::size_t end) {
      for (auto x = static_cast<std::uint32_t>(begin); x < end; ++x) {
        for (std::uint32_t y = 0; y < fine.dimensions[1]; ++y) {
          for (std::uint32_t z = 0; z < fine.dimensions[2]; ++z) {
            const auto site = fine.site_index(x, y, z);
            if (fine.diagonal[site] > 0.0F) {
              correction[site] += correction_[index + 1][coarse.site_index(
                  x >> fine.halved[0], y >> fine.halved[1], z >> fine.halved[2])];
            }
          }
        }
      }
    });
  }

  std::vector<detail::PressureLevel> levels_;
  std::vector<std::vector<double>> sought_;
  std::vector<std::vector<double>> correction_;
  std::vector<std::vector<double>> scratch_;
};

}  // namespace microsimulator

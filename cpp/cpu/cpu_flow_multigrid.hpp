#pragma once

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <stdexcept>
#include <utility>
#include <vector>

#include "core/flow_grid.hpp"
#include "core/flow_multigrid.hpp"
#include "core/parallel.hpp"

namespace microsimulator {

// b - L x at one site of a level.
[[nodiscard]] inline double pressure_residual(const detail::PressureLevel& level,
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

// The dot product of two of the CPU's Krylov vectors, added in pieces of
// detail::flow_grain entries and the pieces in order.
[[nodiscard]] inline double dot_product(std::span<const double> left,
                                        std::span<const double> right) {
  if (left.size() != right.size()) {
    throw std::logic_error("conjugate-gradient vectors have inconsistent sizes");
  }
  return detail::parallel_reduce(
      left.size(), detail::flow_grain, 0.0,
      [&](std::size_t begin, std::size_t end) {
        double piece = 0.0;
        for (std::size_t index = begin; index < end; ++index) {
          piece += left[index] * right[index];
        }
        return piece;
      },
      [](double first, double second) { return first + second; });
}

// The CPU backend's vectors and stencils for a cycle over the levels of an
// operator.
class PressureMultigrid {
 public:
  explicit PressureMultigrid(std::vector<detail::PressureLevel> levels)
      : levels_(std::move(levels)) {
    for (const auto& level : levels_) {
      sought_.emplace_back(level.site_count(), 0.0);
      correction_.emplace_back(level.site_count(), 0.0);
      scratch_.emplace_back(level.site_count(), 0.0);
    }
  }

  // output = the cycle's answer to `input`.
  void apply(std::span<const double> input, std::span<double> output) {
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
        [&](std::size_t level) { prolong(level); },
        [&](std::size_t level) {
          const auto count = levels_[level].site_count();
          const auto& inverse = levels_[level].inverse;
          for (std::size_t row = 0; row < count; ++row) {
            double sum = 0.0;
            for (std::size_t column = 0; column < count; ++column) {
              sum += inverse[row * count + column] * sought_[level][column];
            }
            correction_[level][row] = sum;
          }
        });
    std::copy(correction_.front().begin(), correction_.front().end(), output.begin());
  }

 private:
  // The planes of a level one task takes, so that a small level is one task.
  [[nodiscard]] static std::size_t rows(const detail::PressureLevel& level) {
    const auto plane = static_cast<std::size_t>(level.dimensions[1]) * level.dimensions[2];
    return std::max<std::size_t>(1, detail::flow_grain / plane);
  }

  void smooth(std::size_t index) {
    const auto& level = levels_[index];
    auto& correction = correction_[index];
    auto& next = scratch_[index];
    detail::parallel_for(level.dimensions[0], rows(level), [&](std::size_t begin, std::size_t end) {
      for (auto x = static_cast<std::uint32_t>(begin); x < end; ++x) {
        for (std::uint32_t y = 0; y < level.dimensions[1]; ++y) {
          for (std::uint32_t z = 0; z < level.dimensions[2]; ++z) {
            const auto site = level.site_index(x, y, z);
            next[site] = level.diagonal[site] > 0.0F
                             ? correction[site] + detail::pressure_smoothing_weight *
                                                      pressure_residual(level, sought_[index],
                                                                        correction, x, y, z) /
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
    detail::parallel_for(
        coarse.dimensions[0], rows(coarse), [&](std::size_t begin, std::size_t end) {
          for (auto x = static_cast<std::uint32_t>(begin); x < end; ++x) {
            for (std::uint32_t y = 0; y < coarse.dimensions[1]; ++y) {
              for (std::uint32_t z = 0; z < coarse.dimensions[2]; ++z) {
                double sum = 0.0;
                // A point's block along a halved axis is the two points whose
                // shifted indices halve to it. An index below zero wraps past
                // the lattice and is passed over with those beyond its end.
                const std::array<std::uint32_t, 3> first{
                    (x << fine.halved[0]) - fine.halved[0] * fine.shift[0],
                    (y << fine.halved[1]) - fine.halved[1] * fine.shift[1],
                    (z << fine.halved[2]) - fine.halved[2] * fine.shift[2]};
                for (std::uint32_t i = 0; i <= fine.halved[0]; ++i) {
                  for (std::uint32_t j = 0; j <= fine.halved[1]; ++j) {
                    for (std::uint32_t k = 0; k <= fine.halved[2]; ++k) {
                      const std::array<std::uint32_t, 3> child{first[0] + i, first[1] + j,
                                                               first[2] + k};
                      if (child[0] < fine.dimensions[0] && child[1] < fine.dimensions[1] &&
                          child[2] < fine.dimensions[2] &&
                          fine.diagonal[fine.site_index(child[0], child[1], child[2])] > 0.0F) {
                        sum += pressure_residual(fine, sought_[index], correction_[index], child[0],
                                                 child[1], child[2]);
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
    detail::parallel_for(fine.dimensions[0], rows(fine), [&](std::size_t begin, std::size_t end) {
      for (auto x = static_cast<std::uint32_t>(begin); x < end; ++x) {
        for (std::uint32_t y = 0; y < fine.dimensions[1]; ++y) {
          for (std::uint32_t z = 0; z < fine.dimensions[2]; ++z) {
            const auto site = fine.site_index(x, y, z);
            if (fine.diagonal[site] > 0.0F) {
              const auto above = fine.parent(x, y, z);
              correction[site] +=
                  correction_[index + 1][coarse.site_index(above[0], above[1], above[2])];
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

#pragma once

#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "core/device_types.hpp"
#include "microsimulator/signals.hpp"

namespace microsimulator::detail {

// The radius of the tent a cell reads and writes signals over, in radii of the
// cell. At this radius a cell that takes up all it meets draws a diffusing
// signal down as a rod four times as long as it is wide does.
inline constexpr float exchange_radius_per_cell_radius = 2.5F;

// What the kernels that weigh cells against a grid's sites read.
struct CellWeightPlan {
  device::CellWeightGrid grid{};
  // Each cell's center with the radius of its tent in w.
  std::vector<device::float4> centers;
  // What each cell's weights sum to: how much the cell is in touch with the
  // fluid.
  std::vector<float> shares;

  // Weights over all cells' boxes, and the most site entries they can make.
  [[nodiscard]] std::size_t weight_count() const noexcept {
    return static_cast<std::size_t>(grid.cell_count) * grid.box.w;
  }
};

// Lays out the tents of `centers` on a grid, for cells wholly in touch with its
// fluid. A tent narrower than
// `least_radius` along an axis takes that radius there.
[[nodiscard]] CellWeightPlan plan_cell_weights(const SignalGridSpec& spec,
                                               std::vector<device::float4> centers,
                                               Vec3 least_radius);

// Lays out the tents through which cells exchange signals with a grid. A tent
// has a fixed physical size, so a cell meets the same medium however fine the
// grid is, and it is never narrower than the grid can resolve. A cell's place
// along an axis with a single site does not matter.
[[nodiscard]] CellWeightPlan plan_exchange(const SignalGridSpec& spec,
                                           std::span<const FluidContact> contacts,
                                           std::span<const float> radii);

}  // namespace microsimulator::detail

#pragma once

#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "core/device_types.hpp"
#include "microsimulator/deposition.hpp"

namespace microsimulator::detail {

// What every backend's deposit kernels read, in the layout of
// shared/device_types.h. Each array holds at least one element, so a backend binds
// a buffer even where a deposit has no cells or no channels.
struct DepositPlan {
  device::DepositGrid grid{};
  // Each cell's center with its length in w.
  std::vector<device::float4> centers;
  std::vector<float> radii;
  // Each channel's values over the cells in turn.
  std::vector<float> channels;
  // Each sampled field's values over the sites in turn.
  std::vector<float> samples;
  // One flag per site, nonzero where the site is solid.
  std::vector<std::uint8_t> solid;

  [[nodiscard]] std::uint32_t cell_count() const noexcept {
    return grid.cell_count;
  }
  [[nodiscard]] std::uint32_t site_count() const noexcept {
    return grid.shape.w;
  }
  // Weights over all cells' boxes, and the most site entries they can make.
  [[nodiscard]] std::size_t weight_count() const noexcept {
    return static_cast<std::size_t>(grid.cell_count) * grid.box.w;
  }
};

// Validates a deposit and lays it out for the kernels.
[[nodiscard]] DepositPlan plan_deposit(const SignalGridSpec& spec, const DepositCells& cells,
                                       const BiomassDepositParameters& parameters);

// Throws when a cell's tent reached no fluid site. `status` holds the value
// deposit_cell_weights returned for each cell.
void check_deposit_status(std::span<const std::uint32_t> status);

}  // namespace microsimulator::detail

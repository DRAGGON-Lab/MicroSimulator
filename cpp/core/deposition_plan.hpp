#pragma once

#include <cstdint>
#include <vector>

#include "core/cell_weights.hpp"
#include "microsimulator/deposition.hpp"

namespace microsimulator::detail {

// What every backend's deposit kernels read, in the layout of
// shared/device_types.h. Each array holds at least one element, so a backend binds
// a buffer even where a deposit has no cells or no channels.
struct DepositPlan {
  // The tents the cells are spread over.
  CellWeightPlan cells;
  std::uint32_t channel_count{0};
  // The fields each cell samples with the weights it deposits with.
  std::uint32_t sample_count{0};
  // Each cell's conserved biomass.
  std::vector<float> biomass;
  // Each channel's values over the cells in turn.
  std::vector<float> channels;
  // Each sampled field's values over the sites in turn.
  std::vector<float> samples;
  // One flag per site, nonzero where the site is solid.
  std::vector<std::uint8_t> solid;

  [[nodiscard]] std::uint32_t cell_count() const noexcept {
    return cells.grid.cell_count;
  }
  [[nodiscard]] std::uint32_t site_count() const noexcept {
    return cells.grid.shape.w;
  }
};

// Validates a deposit and lays it out for the kernels.
[[nodiscard]] DepositPlan plan_deposit(const SignalGridSpec& spec, const DepositCells& cells,
                                       const BiomassDepositParameters& parameters);

}  // namespace microsimulator::detail

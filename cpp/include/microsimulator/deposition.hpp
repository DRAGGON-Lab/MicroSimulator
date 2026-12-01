#pragma once

#include <cstddef>
#include <cstdint>
#include <vector>

#include "microsimulator/signals.hpp"
#include "microsimulator/types.hpp"

namespace microsimulator {

// Cells to deposit on a grid, as parallel arrays by cell. Each cell may carry
// `channel_count` values, such as an intracellular concentration or a
// velocity component, which the deposit spreads with its biomass. `channels`
// holds each channel's values over the cells in turn.
struct DepositCells {
  std::vector<Vec3> positions;
  std::vector<float> lengths;
  std::vector<float> radii;
  std::uint32_t channel_count{0};
  std::vector<float> channels;
  // Fields over the grid's sites that each cell samples with the weights it
  // deposits with, so that what a cell reads from the grid and what it
  // spreads onto it are averaged alike. `samples` holds each field's values
  // over the sites in turn.
  std::uint32_t sample_count{0};
  std::vector<float> samples;

  [[nodiscard]] std::size_t size() const noexcept;
  void validate() const;
};

// The radius of the separable tent each cell spreads its biomass with, in
// physical length units, so that the averaging does not change under grid
// refinement.
struct BiomassDepositParameters {
  float averaging_radius{4.0F};

  void validate() const;
};

// Conserved biomass B = pi r^2 (L + 2r) per unit volume at each grid site,
// and for each channel its per-cell value times B per unit volume. Each cell
// spreads over the sites of its tent within one face-connected fluid region,
// renormalized there, so the sum over sites of density times site volume is
// the total biomass of the cells inside the grid. Cells outside the grid's
// extent deposit nothing.
struct BiomassDeposit {
  std::vector<float> density;
  std::uint32_t channel_count{0};
  std::vector<float> channels;
  // Each sampled field's value at every cell, over the cells in turn: the
  // mean of the field under the cell's weights.
  std::vector<float> sampled;
};

namespace detail {

// Checks a deposit's grid, cells, and parameters together.
void validate_deposit(const SignalGridSpec& spec, const DepositCells& cells,
                      const BiomassDepositParameters& parameters);

}  // namespace detail

}  // namespace microsimulator

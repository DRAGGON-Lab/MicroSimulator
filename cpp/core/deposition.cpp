#include "microsimulator/deposition.hpp"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <vector>

#include "core/deposition_plan.hpp"
#include "core/shared_constants.hpp"

namespace microsimulator {
namespace {

[[nodiscard]] bool finite(Vec3 value) noexcept {
  return std::isfinite(value.x) && std::isfinite(value.y) && std::isfinite(value.z);
}

// The conserved biomass of a cell.
[[nodiscard]] float biomass(float length, float radius) noexcept {
  return shared::pi * radius * radius * (length + 2.0F * radius);
}

[[nodiscard]] std::vector<std::uint8_t> solid_flags(const SignalGridSpec& spec) {
  if (spec.obstacles.empty()) {
    return std::vector<std::uint8_t>(spec.site_count(), 0);
  }
  std::vector<std::uint8_t> solid(spec.obstacles.size());
  std::ranges::transform(spec.obstacles, solid.begin(),
                         [](std::uint8_t value) { return value != 0 ? 1 : 0; });
  return solid;
}

}  // namespace

std::size_t DepositCells::size() const noexcept {
  return positions.size();
}

void DepositCells::validate() const {
  const auto count = positions.size();
  if (lengths.size() != count || radii.size() != count) {
    throw std::invalid_argument("deposited cells need one length and one radius per position");
  }
  if (channels.size() != static_cast<std::size_t>(channel_count) * count) {
    throw std::invalid_argument("deposited cells need one value per channel and cell");
  }
  for (std::size_t cell = 0; cell < count; ++cell) {
    if (!finite(positions[cell])) {
      throw std::invalid_argument("deposited positions must be finite");
    }
    if (!std::isfinite(lengths[cell]) || lengths[cell] < 0.0F || !std::isfinite(radii[cell]) ||
        radii[cell] <= 0.0F) {
      throw std::invalid_argument(
          "deposited lengths must be finite and nonnegative, and radii finite and positive");
    }
  }
  for (const auto value : channels) {
    if (!std::isfinite(value)) {
      throw std::invalid_argument("deposited channel values must be finite");
    }
  }
}

void BiomassDepositParameters::validate() const {
  if (!std::isfinite(averaging_radius) || averaging_radius <= 0.0F) {
    throw std::invalid_argument("averaging radius must be finite and positive");
  }
}

namespace detail {

void validate_deposit(const SignalGridSpec& spec, const DepositCells& cells,
                      const BiomassDepositParameters& parameters) {
  spec.validate_lattice();
  cells.validate();
  parameters.validate();
}

DepositPlan plan_deposit(const SignalGridSpec& spec, const DepositCells& cells,
                         const BiomassDepositParameters& parameters) {
  validate_deposit(spec, cells, parameters);
  if (cells.samples.size() != static_cast<std::size_t>(cells.sample_count) * spec.site_count()) {
    throw std::invalid_argument("sampled fields need one value per field and grid site");
  }
  DepositPlan plan;
  plan.channel_count = cells.channel_count;
  plan.sample_count = cells.sample_count;
  std::vector<device::float4> centers;
  centers.reserve(cells.size());
  plan.biomass.reserve(cells.size());
  for (std::size_t cell = 0; cell < cells.size(); ++cell) {
    const auto& position = cells.positions[cell];
    centers.push_back({position.x, position.y, position.z, parameters.averaging_radius});
    plan.biomass.push_back(biomass(cells.lengths[cell], cells.radii[cell]));
  }
  plan.cells = plan_cell_weights(spec, std::move(centers), {0.0F, 0.0F, 0.0F});
  plan.channels = cells.channels;
  if (plan.cells.centers.empty()) {
    plan.cells.centers.push_back({0.0F, 0.0F, 0.0F, 0.0F});
    plan.biomass.push_back(0.0F);
  }
  if (plan.channels.empty()) {
    plan.channels.push_back(0.0F);
  }
  plan.samples = cells.samples;
  if (plan.samples.empty()) {
    plan.samples.push_back(0.0F);
  }
  plan.solid = solid_flags(spec);
  return plan;
}

}  // namespace detail
}  // namespace microsimulator

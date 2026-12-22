#pragma once

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <span>
#include <stdexcept>

#include "microsimulator/rate_plan.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

// What one cell offers the instructions of a rate plan or a cell rule plan.
// A plan's validation keeps an instruction from reading a span its kind of
// plan leaves empty.
struct RateInputs {
  std::span<const float> species;
  std::span<const float> signals;
  std::span<const float> properties;
  const CellGeometryView& geometry;
  const CellAttributeView& attributes;
  std::size_t cell{0};
  float volume{0.0F};
  float volume_change_rate{0.0F};
};

[[nodiscard]] inline float evaluate_rate_instruction(const RateInstruction& instruction,
                                                     std::span<const float> workspace,
                                                     const RateInputs& inputs) {
  const auto cell = inputs.cell;
  switch (instruction.operation) {
    case RateOp::constant:
      return instruction.value;
    case RateOp::species:
      return inputs.species[instruction.first];
    case RateOp::signal:
      return inputs.signals[instruction.first];
    case RateOp::property:
      return inputs.properties[instruction.first];
    case RateOp::position_x:
      return inputs.geometry.position_x[cell];
    case RateOp::position_y:
      return inputs.geometry.position_y[cell];
    case RateOp::position_z:
      return inputs.geometry.position_z[cell];
    case RateOp::cell_length:
      return inputs.geometry.lengths[cell];
    case RateOp::cell_radius:
      return inputs.geometry.radii[cell];
    case RateOp::growth_rate:
      return inputs.attributes.growth_rates[cell];
    case RateOp::cell_type:
      return static_cast<float>(inputs.attributes.cell_types[cell]);
    case RateOp::cell_volume_change_rate:
      return inputs.volume_change_rate;
    case RateOp::cell_volume:
      return inputs.volume;
    case RateOp::cell_surface_area:
      return effective_cell_surface_area(inputs.geometry.lengths[cell],
                                         inputs.geometry.radii[cell]);
    case RateOp::add:
      return workspace[instruction.first] + workspace[instruction.second];
    case RateOp::subtract:
      return workspace[instruction.first] - workspace[instruction.second];
    case RateOp::multiply:
      return workspace[instruction.first] * workspace[instruction.second];
    case RateOp::divide:
      return workspace[instruction.first] / workspace[instruction.second];
    case RateOp::power:
      return std::pow(workspace[instruction.first], workspace[instruction.second]);
    case RateOp::minimum:
      return std::min(workspace[instruction.first], workspace[instruction.second]);
    case RateOp::maximum:
      return std::max(workspace[instruction.first], workspace[instruction.second]);
    case RateOp::negate:
      return -workspace[instruction.first];
    case RateOp::exponential:
      return std::exp(workspace[instruction.first]);
    case RateOp::logarithm:
      return std::log(workspace[instruction.first]);
    case RateOp::less:
      return workspace[instruction.first] < workspace[instruction.second] ? 1.0F : 0.0F;
    case RateOp::less_equal:
      return workspace[instruction.first] <= workspace[instruction.second] ? 1.0F : 0.0F;
    case RateOp::greater:
      return workspace[instruction.first] > workspace[instruction.second] ? 1.0F : 0.0F;
    case RateOp::greater_equal:
      return workspace[instruction.first] >= workspace[instruction.second] ? 1.0F : 0.0F;
    case RateOp::equal:
      return workspace[instruction.first] == workspace[instruction.second] ? 1.0F : 0.0F;
    case RateOp::select:
      return workspace[instruction.first] != 0.0F ? workspace[instruction.second]
                                                  : workspace[instruction.third];
  }
  throw std::logic_error("unknown rate operation");
}

// The concentration of every signal at a cell's center.
inline void sample_cell_signals(const SignalGrid& grid, const CellGeometryView& geometry,
                                std::size_t cell, std::span<float> sampled) {
  const auto& spec = grid.spec();
  const auto levels = grid.levels();
  const auto site_count = spec.site_count();
  const auto stencil = signal_grid_stencil(
      spec, {geometry.position_x[cell], geometry.position_y[cell], geometry.position_z[cell]});
  if (stencil.entirely_solid) {
    throw std::invalid_argument("signal sample position is inside a grid obstacle");
  }
  for (std::size_t signal = 0; signal < sampled.size(); ++signal) {
    float value = 0.0F;
    for (std::size_t entry = 0; entry < stencil.count; ++entry) {
      value += stencil.weights[entry] * levels[(signal * site_count) + stencil.sites[entry]];
    }
    sampled[signal] = value;
  }
}

}  // namespace microsimulator::detail

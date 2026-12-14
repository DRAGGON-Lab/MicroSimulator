#include "microsimulator/cell_rules.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>

#include "core/resident_velocity.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {
namespace {

void checked_index(std::size_t index, const char* name) {
  if (index > std::numeric_limits<std::uint32_t>::max()) {
    throw std::overflow_error(std::string("cell rule ") + name + " exceeds the uint32 index space");
  }
}

void validate_input(std::uint32_t input, std::size_t instruction_index, const char* name) {
  if (input >= instruction_index) {
    throw std::invalid_argument(std::string("cell rule ") + name +
                                " input must refer to an earlier instruction");
  }
}

}  // namespace

CellRulePlan::CellRulePlan(std::size_t species_count, std::size_t signal_count,
                           std::size_t property_count, std::vector<RateInstruction> instructions,
                           std::vector<std::uint32_t> outputs)
    : species_count_(species_count),
      signal_count_(signal_count),
      property_count_(property_count),
      instructions_(std::move(instructions)),
      outputs_(std::move(outputs)) {
  validate();
}

std::size_t CellRulePlan::species_count() const noexcept {
  return species_count_;
}

std::size_t CellRulePlan::signal_count() const noexcept {
  return signal_count_;
}

std::size_t CellRulePlan::property_count() const noexcept {
  return property_count_;
}

std::span<const RateInstruction> CellRulePlan::instructions() const& noexcept {
  return instructions_;
}

std::span<const std::uint32_t> CellRulePlan::outputs() const& noexcept {
  return outputs_;
}

bool CellRulePlan::reads_signals() const noexcept {
  return std::ranges::any_of(instructions_, [](const RateInstruction& instruction) {
    return instruction.operation == RateOp::signal;
  });
}

void CellRulePlan::validate() const {
  checked_index(species_count_, "species count");
  checked_index(signal_count_, "signal count");
  checked_index(property_count_, "property count");
  checked_index(instructions_.size(), "instruction count");
  checked_index(outputs_.size(), "output count");
  if (!outputs_.empty() && instructions_.empty()) {
    throw std::invalid_argument("a cell rule plan with outputs needs instructions");
  }

  for (std::size_t index = 0; index < instructions_.size(); ++index) {
    const auto& instruction = instructions_[index];
    switch (instruction.operation) {
      case RateOp::constant:
        if (!std::isfinite(instruction.value)) {
          throw std::invalid_argument("cell rule constants must be finite");
        }
        break;
      case RateOp::species:
        if (instruction.first >= species_count_) {
          throw std::invalid_argument("cell rule instruction uses an unknown species");
        }
        break;
      case RateOp::signal:
        if (instruction.first >= signal_count_) {
          throw std::invalid_argument("cell rule instruction uses an unknown signal");
        }
        break;
      case RateOp::property:
        if (instruction.first >= property_count_) {
          throw std::invalid_argument("cell rule instruction uses an unknown property");
        }
        break;
      case RateOp::cell_volume_change_rate:
        throw std::invalid_argument("cell rules cannot read the volume change rate of a step");
      case RateOp::position_x:
      case RateOp::position_y:
      case RateOp::position_z:
      case RateOp::cell_length:
      case RateOp::cell_radius:
      case RateOp::growth_rate:
      case RateOp::cell_type:
      case RateOp::cell_volume:
      case RateOp::cell_surface_area:
        break;
      case RateOp::negate:
      case RateOp::exponential:
      case RateOp::logarithm:
        validate_input(instruction.first, index, "unary");
        break;
      case RateOp::add:
      case RateOp::subtract:
      case RateOp::multiply:
      case RateOp::divide:
      case RateOp::power:
      case RateOp::minimum:
      case RateOp::maximum:
      case RateOp::less:
      case RateOp::less_equal:
      case RateOp::greater:
      case RateOp::greater_equal:
      case RateOp::equal:
        validate_input(instruction.first, index, "first");
        validate_input(instruction.second, index, "second");
        break;
      case RateOp::select:
        validate_input(instruction.first, index, "condition");
        validate_input(instruction.second, index, "true");
        validate_input(instruction.third, index, "false");
        break;
      default:
        throw std::invalid_argument("cell rule plan uses an unknown operation");
    }
  }

  for (const auto output : outputs_) {
    if (output >= instructions_.size()) {
      throw std::invalid_argument("cell rule output uses an unknown instruction");
    }
  }
}

void validate_cell_rules(const WorldState& state, const SignalGrid* grid,
                         const CellRulePlan& plan) {
  plan.validate();
  if (plan.species_count() != state.species_count()) {
    throw std::invalid_argument("cell rule plan and world state species counts disagree");
  }
  if (plan.property_count() != state.property_count()) {
    throw std::invalid_argument("cell rule plan and world state property counts disagree");
  }
  const auto signal_count =
      grid != nullptr ? std::size_t{detail::GridAccess::metadata(*grid).signal_count} : 0;
  if (plan.signal_count() != signal_count) {
    throw std::invalid_argument("cell rule plan and signal grid counts disagree");
  }
  if (state.size() > std::numeric_limits<std::uint32_t>::max()) {
    throw std::overflow_error("cell rules exceed the uint32 cell index space");
  }
  if (!plan.outputs().empty() &&
      state.size() > std::numeric_limits<std::size_t>::max() / plan.outputs().size()) {
    throw std::overflow_error("cell rule output size overflow");
  }
}

}  // namespace microsimulator

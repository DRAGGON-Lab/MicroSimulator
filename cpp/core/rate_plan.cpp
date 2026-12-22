#include "microsimulator/rate_plan.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>

#include "core/shared_constants.hpp"

namespace microsimulator {
namespace {

void checked_index(std::size_t index, const char* what, const char* name) {
  if (index > std::numeric_limits<std::uint32_t>::max()) {
    throw std::overflow_error(std::string(what) + " " + name + " exceeds the uint32 index space");
  }
}

void validate_input(std::uint32_t input, std::size_t instruction_index, const char* what,
                    const char* name) {
  if (input >= instruction_index) {
    throw std::invalid_argument(std::string(what) + " " + name +
                                " input must refer to an earlier instruction");
  }
}

}  // namespace

std::size_t rate_operand_count(RateOp operation) noexcept {
  switch (operation) {
    case RateOp::negate:
    case RateOp::exponential:
    case RateOp::logarithm:
      return 1;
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
      return 2;
    case RateOp::select:
      return 3;
    default:
      return 0;
  }
}

void validate_rate_program(std::span<const RateInstruction> instructions,
                           std::span<const std::uint32_t> outputs, std::size_t species_count,
                           std::size_t signal_count, std::size_t property_count, bool for_cell_rule,
                           const char* what) {
  checked_index(species_count, what, "species count");
  checked_index(signal_count, what, "signal count");
  checked_index(property_count, what, "property count");
  checked_index(instructions.size(), what, "instruction count");
  checked_index(outputs.size(), what, "output count");
  if (!outputs.empty() && instructions.empty()) {
    throw std::invalid_argument(std::string("a ") + what + " with outputs needs instructions");
  }
  const auto fail = [what](const char* message) {
    throw std::invalid_argument(std::string(what) + " " + message);
  };
  for (std::size_t index = 0; index < instructions.size(); ++index) {
    const auto& instruction = instructions[index];
    switch (instruction.operation) {
      case RateOp::constant:
        if (!std::isfinite(instruction.value)) {
          fail("constants must be finite");
        }
        break;
      case RateOp::species:
        if (instruction.first >= species_count) {
          fail("instruction uses an unknown species");
        }
        break;
      case RateOp::signal:
        if (instruction.first >= signal_count) {
          fail("instruction uses an unknown signal");
        }
        break;
      case RateOp::property:
        if (instruction.first >= property_count) {
          fail("instruction uses an unknown property");
        }
        break;
      case RateOp::cell_volume_change_rate:
        if (for_cell_rule) {
          fail("cannot read the volume change rate of a step");
        }
        break;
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
        validate_input(instruction.first, index, what, "unary");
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
        validate_input(instruction.first, index, what, "first");
        validate_input(instruction.second, index, what, "second");
        break;
      case RateOp::select:
        validate_input(instruction.first, index, what, "condition");
        validate_input(instruction.second, index, what, "true");
        validate_input(instruction.third, index, what, "false");
        break;
      default:
        fail("uses an unknown operation");
    }
  }
  for (const auto output : outputs) {
    if (output >= instructions.size()) {
      fail("output uses an unknown instruction");
    }
  }
}

RatePlan::RatePlan(std::size_t species_count, std::size_t signal_count, std::size_t property_count,
                   std::vector<RateInstruction> instructions,
                   std::vector<std::uint32_t> species_outputs,
                   std::vector<std::uint32_t> signal_outputs)
    : species_count_(species_count),
      signal_count_(signal_count),
      property_count_(property_count),
      instructions_(std::move(instructions)),
      species_outputs_(std::move(species_outputs)),
      signal_outputs_(std::move(signal_outputs)) {
  validate();
}

RatePlan RatePlan::zero(std::size_t species_count) {
  if (species_count == 0) {
    return {};
  }
  return RatePlan(species_count, 0, 0, {{.operation = RateOp::constant}},
                  std::vector<std::uint32_t>(species_count, 0), {});
}

std::size_t RatePlan::species_count() const noexcept {
  return species_count_;
}

std::size_t RatePlan::signal_count() const noexcept {
  return signal_count_;
}

std::size_t RatePlan::property_count() const noexcept {
  return property_count_;
}

std::span<const RateInstruction> RatePlan::instructions() const& noexcept {
  return instructions_;
}

std::span<const std::uint32_t> RatePlan::species_outputs() const& noexcept {
  return species_outputs_;
}

std::span<const std::uint32_t> RatePlan::signal_outputs() const& noexcept {
  return signal_outputs_;
}

void RatePlan::validate() const {
  if (species_outputs_.size() != species_count_) {
    throw std::invalid_argument("rate plan species outputs must match its species count");
  }
  if (signal_outputs_.size() != signal_count_) {
    throw std::invalid_argument("rate plan signal outputs must match its signal count");
  }
  validate_rate_program(instructions_, species_outputs_, species_count_, signal_count_,
                        property_count_, false, "rate plan");
  validate_rate_program(instructions_, signal_outputs_, species_count_, signal_count_,
                        property_count_, false, "rate plan");
}

float effective_cell_volume(float length, float radius) noexcept {
  // Conserved biomass volume for the endpoint-preserving division rule.
  // This is a biochemical measure, not the geometric capsule volume.
  return shared::pi * radius * radius * (length + 2.0F * radius);
}

MaterialBalance material_balance(float initial, float increment, float radius) noexcept {
  // Compute the ratio once, before packing device inputs. Rounding one
  // volume on the GPU and the other on the host can dilute a static cell.
  const float before = effective_cell_volume(initial, radius);
  const float added = shared::pi * radius * radius * increment;
  const float after = before + added;
  return {after, added, added == 0.0F ? 1.0F : before / after};
}

float effective_cell_surface_area(float length, float radius) noexcept {
  return 2.0F * shared::pi * radius * (length + 2.0F * radius);
}

}  // namespace microsimulator

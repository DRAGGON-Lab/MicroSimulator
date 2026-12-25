#include "microsimulator/cell_rules.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>

#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {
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
  validate_rate_program(instructions_, outputs_, species_count_, signal_count_, property_count_,
                        true, "cell rule plan");
}

void validate_cell_rules(const WorldState& state, const SignalGrid* grid,
                         std::span<const FluidContact> contacts, const CellRulePlan& plan) {
  plan.validate();
  if (plan.species_count() != state.species_count()) {
    throw std::invalid_argument("cell rule plan and world state species counts disagree");
  }
  if (plan.property_count() != state.property_count()) {
    throw std::invalid_argument("cell rule plan and world state property counts disagree");
  }
  const auto signal_count = grid != nullptr ? std::size_t{grid->spec().signal_count} : 0;
  if (plan.signal_count() != signal_count) {
    throw std::invalid_argument("cell rule plan and signal grid counts disagree");
  }
  if (plan.reads_signals() && contacts.size() != state.size()) {
    throw std::invalid_argument("one touch with the fluid is required per cell");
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

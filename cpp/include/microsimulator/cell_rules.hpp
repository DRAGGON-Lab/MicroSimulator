#pragma once

#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "microsimulator/rate_plan.hpp"

namespace microsimulator {

// Expressions evaluated for every cell from the state as it stands, such as
// the growth rate a cell takes from the nutrient around it or whether it has
// reached the length at which it divides.
//
// The instructions are those of a rate plan. A cell rule also reads the
// cell's properties, and it reads species as they are, with no growth
// dilution. It cannot read the volume change rate, which exists only inside a
// step.
class CellRulePlan {
 public:
  CellRulePlan() = default;
  CellRulePlan(std::size_t species_count, std::size_t signal_count, std::size_t property_count,
               std::vector<RateInstruction> instructions, std::vector<std::uint32_t> outputs);

  [[nodiscard]] std::size_t species_count() const noexcept;
  [[nodiscard]] std::size_t signal_count() const noexcept;
  [[nodiscard]] std::size_t property_count() const noexcept;
  [[nodiscard]] std::span<const RateInstruction> instructions() const& noexcept;
  [[nodiscard]] std::span<const RateInstruction> instructions() && = delete;
  [[nodiscard]] std::span<const std::uint32_t> outputs() const& noexcept;
  [[nodiscard]] std::span<const std::uint32_t> outputs() && = delete;
  // Whether any instruction samples a signal.
  [[nodiscard]] bool reads_signals() const noexcept;
  void validate() const;

 private:
  std::size_t species_count_{0};
  std::size_t signal_count_{0};
  std::size_t property_count_{0};
  std::vector<RateInstruction> instructions_;
  std::vector<std::uint32_t> outputs_;
};

class SignalGrid;
class WorldState;
struct FluidContact;

// Checks a plan against the state it is evaluated on. `grid` is null when
// the simulation has no signal grid. `contacts` holds each cell's touch with
// the grid's fluid, which only a plan that reads signals needs.
void validate_cell_rules(const WorldState& state, const SignalGrid* grid,
                         std::span<const FluidContact> contacts, const CellRulePlan& plan);

// Every output of the plan for every cell, cell by cell: the value of output
// `k` for the cell in slot `s` is at `s * outputs + k`.
[[nodiscard]] std::vector<float> evaluate_cell_rules_cpu(const WorldState& state,
                                                         const SignalGrid* grid,
                                                         std::span<const FluidContact> contacts,
                                                         const CellRulePlan& plan);

}  // namespace microsimulator

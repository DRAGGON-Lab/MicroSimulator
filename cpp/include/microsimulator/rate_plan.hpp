#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <vector>

namespace microsimulator {

namespace detail {
class MatrixState;
}
class SignalGrid;
class WorldState;
struct FluidContact;
struct SignalSolveReport;

enum class RateOp : std::uint8_t {
#define MICROSIMULATOR_RATE_OP(name, code) name = code,
#include "microsimulator/rate_ops.def"
#undef MICROSIMULATOR_RATE_OP
};

struct RateInstruction {
  RateOp operation{RateOp::constant};
  std::uint32_t first{0};
  std::uint32_t second{0};
  std::uint32_t third{0};
  float value{0.0F};
};

// How many earlier instructions an operation reads.
[[nodiscard]] std::size_t rate_operand_count(RateOp operation) noexcept;

// Checks a program of rate instructions: every input refers to an earlier
// instruction, every species, signal, and property it reads exists, and every
// output names an instruction. `what` names the program in errors. A cell
// rule, `for_cell_rule`, cannot read the volume change rate, which exists only
// inside a step.
void validate_rate_program(std::span<const RateInstruction> instructions,
                           std::span<const std::uint32_t> outputs, std::size_t species_count,
                           std::size_t signal_count, std::size_t property_count, bool for_cell_rule,
                           const char* what);

// What every cell's species and its exchange with the grid change by over a
// step: one program, the instruction that gives each species its rate, and
// the instruction that gives each signal the amount a cell releases. A plan
// without signals moves species alone.
class RatePlan {
 public:
  RatePlan() = default;
  RatePlan(std::size_t species_count, std::size_t signal_count, std::size_t property_count,
           std::vector<RateInstruction> instructions, std::vector<std::uint32_t> species_outputs,
           std::vector<std::uint32_t> signal_outputs);

  // Every species constant, and no signals.
  [[nodiscard]] static RatePlan zero(std::size_t species_count);

  [[nodiscard]] std::size_t species_count() const noexcept;
  [[nodiscard]] std::size_t signal_count() const noexcept;
  // The properties of a cell that the program may read.
  [[nodiscard]] std::size_t property_count() const noexcept;
  [[nodiscard]] std::span<const RateInstruction> instructions() const& noexcept;
  [[nodiscard]] std::span<const RateInstruction> instructions() && = delete;
  [[nodiscard]] std::span<const std::uint32_t> species_outputs() const& noexcept;
  [[nodiscard]] std::span<const std::uint32_t> species_outputs() && = delete;
  [[nodiscard]] std::span<const std::uint32_t> signal_outputs() const& noexcept;
  [[nodiscard]] std::span<const std::uint32_t> signal_outputs() && = delete;
  void validate() const;

 private:
  std::size_t species_count_{0};
  std::size_t signal_count_{0};
  std::size_t property_count_{0};
  std::vector<RateInstruction> instructions_;
  std::vector<std::uint32_t> species_outputs_;
  std::vector<std::uint32_t> signal_outputs_;
};

[[nodiscard]] float effective_cell_volume(float length, float radius) noexcept;
[[nodiscard]] float effective_cell_surface_area(float length, float radius) noexcept;

// Rate inputs keep material volume distinct from geometric length and area.
struct MaterialBalance {
  float volume;
  float added;
  float dilution;
};
[[nodiscard]] MaterialBalance material_balance(float initial, float increment,
                                               float radius) noexcept;

// Checks a step of a plan: the state holds the plan's species and the
// properties it reads, the plan's signals are the grid's when it has any, there
// is one length and one increment per cell, and each cell has its touch with
// the fluid when the plan has signals.
void validate_rate_step(const WorldState& state, const SignalGrid* grid,
                        std::span<const FluidContact> contacts, const RatePlan& plan,
                        std::span<const float> previous_lengths, std::span<const float> increments,
                        float dt);

// Dilutes every cell's species by its growth, then moves them by the plan's
// rates over `dt`. A grid takes its implicit step, which the cells' releases
// enter, and whose report this returns.
std::optional<SignalSolveReport> advance_rates_cpu(WorldState& state, SignalGrid* grid,
                                                   std::span<const FluidContact> contacts,
                                                   const RatePlan& plan,
                                                   std::span<const float> previous_lengths,
                                                   std::span<const float> increments, float dt,
                                                   detail::MatrixState* matrix = nullptr);

}  // namespace microsimulator

#pragma once

#include <cstdint>
#include <span>
#include <vector>

#include "core/device_types.hpp"
#include "microsimulator/rate_plan.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

// What a device needs to move cells by a rate plan: the validated inputs laid
// out as its kernels read them. The spans view the state and plan the launch
// was planned from.
struct RateLaunch {
  // Zero when the plan moves nothing of a cell.
  std::uint32_t cell_count{0};
  std::uint32_t species_count{0};
  std::uint32_t property_count{0};
  // The signals the cells exchange, zero when they leave the grid alone.
  std::uint32_t signal_count{0};
  std::uint32_t instruction_count{0};
  std::uint32_t level_count{0};
  device::GridShape shape{.x = 1, .y = 1, .z = 1, .sites = 1};
  device::float4 origin{};
  device::float4 spacing{1.0F, 1.0F, 1.0F, 0.0F};
  // Each cell's position and dilution, and its length, radius, volume, and
  // added volume.
  std::vector<device::float4> centers;
  std::vector<device::float4> geometry;
  // Where each cell touches the fluid, and by how much. Empty without signals.
  std::vector<device::float4> contacts;
  std::span<const float> growth_rates;
  std::span<const std::int32_t> cell_types;
  std::span<const float> properties;
  std::vector<device::RateInstruction> instructions;
  std::span<const std::uint32_t> species_outputs;
  std::span<const std::uint32_t> signal_outputs;

  // Whether cells release signals into the grid.
  [[nodiscard]] bool exchanges() const noexcept {
    return cell_count != 0 && signal_count != 0;
  }
  [[nodiscard]] std::size_t species_level_count() const noexcept {
    return static_cast<std::size_t>(cell_count) * species_count;
  }
  [[nodiscard]] std::size_t workspace_count() const noexcept {
    return static_cast<std::size_t>(cell_count) * instruction_count;
  }
  [[nodiscard]] std::size_t cell_signal_count() const noexcept {
    return static_cast<std::size_t>(cell_count) * signal_count;
  }
};

// Validates a rate step and lays out its launch. Throws what the CPU step
// throws for the same inputs.
[[nodiscard]] RateLaunch plan_rates(const WorldState& state, const SignalGrid* grid,
                                    std::span<const FluidContact> contacts, const RatePlan& plan,
                                    std::span<const float> previous_lengths,
                                    std::span<const float> increments, float dt);

// Each cell's touch with the fluid as the kernels read it, with the share in w.
[[nodiscard]] std::vector<device::float4> device_contacts(std::span<const FluidContact> contacts);

// A plan's instructions as the kernels read them.
[[nodiscard]] std::vector<device::RateInstruction> device_instructions(
    std::span<const RateInstruction> instructions);

}  // namespace microsimulator::detail

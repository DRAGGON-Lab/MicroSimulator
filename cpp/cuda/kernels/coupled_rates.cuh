#pragma once

#include <cuda_runtime_api.h>

#include <cstdint>

#include "cell_weights.cuh"
#include "cuda/device_types.cuh"
#include "signals.cuh"

namespace microsimulator::cuda {

struct RateInstructionGpu {
  std::uint32_t operation;
  std::uint32_t first;
  std::uint32_t second;
  std::uint32_t third;
  float value;
};

static_assert(sizeof(RateInstructionGpu) == 20);

// Writes what each cell reads of every signal to `cell_readings`, its rates to
// `cell_signal_rates`, and the grid's levels with what the cells add over the
// step to `grid_output`. `view` is not read when `signal_count` is zero, and
// `ends` and `entries`, the cells that reach each site, when `level_count` is.
cudaError_t launch_advance_coupled(
    float* species_levels, const float* properties, const float4* centers, const float4* geometry,
    const float* growth_rates, const std::int32_t* cell_types,
    const RateInstructionGpu* instructions, const std::uint32_t* species_outputs,
    const std::uint32_t* signal_outputs, float* workspace, const float* grid_levels,
    float* grid_output, float* cell_readings, float* cell_signal_rates, std::uint32_t* error,
    const CellWeightView& view, float dt, std::uint32_t species_count, std::uint32_t property_count,
    std::uint32_t signal_count, std::uint32_t instruction_count, std::uint32_t cell_count,
    std::uint32_t level_count, const std::uint32_t* ends, const std::uint32_t* entries,
    cudaStream_t stream);

// Writes output k of cell c to `results[c * data.output_count + k]` and sets
// bit 0 of `*error` when an output is not finite. `samples` holds
// `data.signal_count` values per cell and `workspace` `data.instruction_count`;
// `grid_levels` and `view` are not read when `data.signal_count` is zero.
cudaError_t launch_evaluate_cell_rules(
    const float4* centers, const float4* geometry, const float* growth_rates,
    const std::int32_t* cell_types, const float* species, const float* properties,
    const float* grid_levels, const RateInstructionGpu* instructions, const std::uint32_t* outputs,
    float* samples, float* workspace, float* results, std::uint32_t* error,
    device::CellRuleData data, const CellWeightView& view, cudaStream_t stream);

// Plays at most MS_REACTIONS_PER_LAUNCH reactions of every cell out, in place in
// `properties` and `progress`, and sets bits of `*status` as
// shared/device_types.h defines them. Its other inputs are those of
// `launch_evaluate_cell_rules`.
cudaError_t launch_advance_reactions(
    const float4* centers, const float4* geometry, const float* growth_rates,
    const std::int32_t* cell_types, const float* species, float* properties,
    const float* grid_levels, const RateInstructionGpu* instructions, const std::uint32_t* outputs,
    float* samples, float* workspace, const std::uint32_t* change_ends,
    const device::CountChange* changes, const std::uint64_t* streams,
    device::ReactionProgress* progress, std::uint32_t* status, device::CellRuleData data,
    device::ReactionData step, const CellWeightView& view, cudaStream_t stream);

}  // namespace microsimulator::cuda

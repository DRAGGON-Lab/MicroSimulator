#pragma once

#include <cuda_runtime_api.h>

#include <cstdint>

#include "cuda/cuda_buffer.cuh"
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

// A trilinear stencil covers at most eight lattice sites.
inline constexpr std::uint32_t scatter_stencil_sites = 8;

// Builds the per-site cell lists the coupled grid kernel gathers from. On
// return `*ends` points at `counts` holding
// each site's inclusive end offset into `cells`; site s owns
// [ends[s - 1], ends[s]). `counts` and `cursors` hold one
// value per site, `stencils` one per cell, and `cells`
// `scatter_stencil_sites` per cell. `cell_count` must be positive.
cudaError_t launch_coupled_scatter_lists(const float4* contacts, uint2* stencils,
                                         std::uint32_t* counts, std::uint32_t* cursors,
                                         CudaBuffer<unsigned char>& scan, std::uint32_t* merge,
                                         std::uint32_t* cells, SignalGridShapeGpu shape,
                                         float4 origin, float4 spacing, std::uint32_t cell_count,
                                         cudaStream_t stream, const std::uint32_t** ends);

// `contacts` holds where each cell touches the fluid, with the share of its touch
// in w, and is not read when `signal_count` is zero.
// `scatter_ends` and `scatter_cells` are the lists built by
// `launch_coupled_scatter_lists`; they are not read when `cell_count` is zero.
cudaError_t launch_advance_coupled(
    float* species_levels, const float* properties, const float4* centers, const float4* contacts,
    const float4* geometry, const float* growth_rates, const std::int32_t* cell_types,
    const RateInstructionGpu* instructions, const std::uint32_t* species_outputs,
    const std::uint32_t* signal_outputs, float* workspace, const float* grid_levels,
    float* grid_output, const std::uint8_t* obstacles, float* cell_signal_rates,
    std::uint32_t* error, SignalGridShapeGpu shape, float4 origin, float4 spacing, float dt,
    std::uint32_t species_count, std::uint32_t property_count, std::uint32_t signal_count,
    std::uint32_t instruction_count, std::uint32_t cell_count, std::uint32_t level_count,
    const std::uint32_t* scatter_ends, const std::uint32_t* scatter_cells, cudaStream_t stream);

// Writes output k of cell c to `results[c * data.output_count + k]` and sets
// bit 0 of `*error` when an output is not finite. `samples` holds
// `data.signal_count` values per cell and `workspace` `data.instruction_count`;
// `contacts`, `grid_levels` and `obstacles` are not read when
// `data.signal_count` is zero.
cudaError_t launch_evaluate_cell_rules(const float4* centers, const float4* contacts,
                                       const float4* geometry, const float* growth_rates,
                                       const std::int32_t* cell_types, const float* species,
                                       const float* properties, const float* grid_levels,
                                       const std::uint8_t* obstacles,
                                       const RateInstructionGpu* instructions,
                                       const std::uint32_t* outputs, float* samples,
                                       float* workspace, float* results, std::uint32_t* error,
                                       device::CellRuleData data, cudaStream_t stream);

// Plays at most MS_REACTIONS_PER_LAUNCH reactions of every cell out, in place in
// `properties` and `progress`, and sets bits of `*status` as
// shared/device_types.h defines them. Its other inputs are those of
// `launch_evaluate_cell_rules`.
cudaError_t launch_advance_reactions(
    const float4* centers, const float4* contacts, const float4* geometry,
    const float* growth_rates, const std::int32_t* cell_types, const float* species,
    float* properties, const float* grid_levels, const std::uint8_t* obstacles,
    const RateInstructionGpu* instructions, const std::uint32_t* outputs, float* samples,
    float* workspace, const std::uint32_t* change_ends, const device::CountChange* changes,
    const std::uint64_t* streams, device::ReactionProgress* progress, std::uint32_t* status,
    device::CellRuleData data, device::ReactionData step, cudaStream_t stream);

}  // namespace microsimulator::cuda

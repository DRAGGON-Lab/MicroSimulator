#include <cmath>

#include "core/shared_constants.hpp"
#include "coupled_rates.cuh"
#include "microsimulator/rate_plan.hpp"

namespace microsimulator::cuda {
namespace {

using shared::pi;
constexpr std::uint32_t threads_per_block = 256;

__device__ float effective_surface_area(float length, float radius) {
  return 2.0F * pi * radius * (length + 2.0F * radius);
}

__device__ float evaluate_instruction(const RateInstructionGpu& instruction, const float* workspace,
                                      const float* species, const float* signals,
                                      const float* properties, float4 center, float4 geometry,
                                      float growth_rate, std::int32_t cell_type,
                                      float volume_change_rate) {
  switch (static_cast<RateOp>(instruction.operation)) {
    case RateOp::constant:
      return instruction.value;
    case RateOp::species:
      return species[instruction.first];
    case RateOp::property:
      return properties[instruction.first];
    case RateOp::position_x:
      return center.x;
    case RateOp::position_y:
      return center.y;
    case RateOp::position_z:
      return center.z;
    case RateOp::cell_length:
      return geometry.x;
    case RateOp::cell_radius:
      return geometry.y;
    case RateOp::growth_rate:
      return growth_rate;
    case RateOp::cell_type:
      return static_cast<float>(cell_type);
    case RateOp::cell_volume_change_rate:
      return volume_change_rate;
    case RateOp::cell_volume:
      return geometry.z;  // Material volume, independent of deformation.
    case RateOp::cell_surface_area:
      return effective_surface_area(geometry.x, geometry.y);
    case RateOp::add:
      return workspace[instruction.first] + workspace[instruction.second];
    case RateOp::subtract:
      return workspace[instruction.first] - workspace[instruction.second];
    case RateOp::multiply:
      return workspace[instruction.first] * workspace[instruction.second];
    case RateOp::divide:
      return workspace[instruction.first] / workspace[instruction.second];
    case RateOp::power:
      return powf(workspace[instruction.first], workspace[instruction.second]);
    case RateOp::minimum:
      return fminf(workspace[instruction.first], workspace[instruction.second]);
    case RateOp::maximum:
      return fmaxf(workspace[instruction.first], workspace[instruction.second]);
    case RateOp::negate:
      return -workspace[instruction.first];
    case RateOp::exponential:
      return expf(workspace[instruction.first]);
    case RateOp::logarithm:
      return logf(workspace[instruction.first]);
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
    case RateOp::signal:
      return signals[instruction.first];
    default:
      return nanf("");
  }
}

__global__ void advance_coupled_cells(
    float* species_levels, const float* properties, const float4* centers, const float4* geometry,
    const float* growth_rates, const std::int32_t* cell_types,
    const RateInstructionGpu* instructions, const std::uint32_t* species_outputs,
    const std::uint32_t* signal_outputs, float* workspace, const float* grid_levels,
    float* cell_readings, float* cell_signal_rates, std::uint32_t* error, CellWeightView view,
    float dt, std::uint32_t species_count, std::uint32_t property_count, std::uint32_t signal_count,
    std::uint32_t instruction_count, std::uint32_t cell_count) {
  const auto cell = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (cell >= cell_count) {
    return;
  }

  const auto species_offset = cell * species_count;
  const auto dilution = centers[cell].w;
  for (std::uint32_t species = 0; species < species_count; ++species) {
    species_levels[species_offset + species] *= dilution;
  }

  const auto signal_offset = cell * signal_count;
  auto* cell_signals = cell_readings + signal_offset;
  for (std::uint32_t signal = 0; signal < signal_count; ++signal) {
    cell_signals[signal] = cell_reading(view, grid_levels + signal * view.grid.shape.w, cell);
  }

  const auto workspace_offset = cell * instruction_count;
  auto* cell_workspace = workspace + workspace_offset;
  const auto* cell_species = species_levels + species_offset;
  for (std::uint32_t index = 0; index < instruction_count; ++index) {
    const auto value = evaluate_instruction(
        instructions[index], cell_workspace, cell_species, cell_signals,
        properties + cell * property_count, centers[cell], geometry[cell], growth_rates[cell],
        cell_types[cell], dt == 0.0f ? 0.0f : geometry[cell].w / dt);
    cell_workspace[index] = value;
    if (!isfinite(value)) {
      atomicOr(error, 1U);
    }
  }
  for (std::uint32_t species = 0; species < species_count; ++species) {
    const auto value =
        species_levels[species_offset + species] + dt * cell_workspace[species_outputs[species]];
    species_levels[species_offset + species] = value;
    if (!isfinite(value)) {
      atomicOr(error, 1U);
    }
  }
  for (std::uint32_t signal = 0; signal < signal_count; ++signal) {
    cell_signal_rates[signal_offset + signal] = cell_workspace[signal_outputs[signal]];
  }
}

// Evaluates a cell rule plan for one cell from the state as it stands: its
// species undiluted, its properties, and the signals it reads.
__global__ void evaluate_cell_rules(const float4* centers, const float4* geometry,
                                    const float* growth_rates, const std::int32_t* cell_types,
                                    const float* species, const float* properties,
                                    const float* grid_levels,
                                    const RateInstructionGpu* instructions,
                                    const std::uint32_t* outputs, float* samples, float* workspace,
                                    float* results, std::uint32_t* error, device::CellRuleData data,
                                    CellWeightView view) {
  const auto cell = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (cell >= data.cell_count) {
    return;
  }

  auto* cell_samples = samples + cell * data.signal_count;
  for (std::uint32_t signal = 0; signal < data.signal_count; ++signal) {
    cell_samples[signal] = cell_reading(view, grid_levels + signal * view.grid.shape.w, cell);
  }

  auto* cell_workspace = workspace + cell * data.instruction_count;
  const auto* cell_species = species + cell * data.species_count;
  const auto* cell_properties = properties + cell * data.property_count;
  for (std::uint32_t index = 0; index < data.instruction_count; ++index) {
    cell_workspace[index] = evaluate_instruction(
        instructions[index], cell_workspace, cell_species, cell_samples, cell_properties,
        centers[cell], geometry[cell], growth_rates[cell], cell_types[cell], 0.0F);
  }

  auto* cell_results = results + cell * data.output_count;
  for (std::uint32_t output = 0; output < data.output_count; ++output) {
    const auto value = cell_workspace[outputs[output]];
    cell_results[output] = value;
    if (!isfinite(value)) {
      atomicOr(error, 1U);
    }
  }
}

// A word of 32 random bits: the upper half of a number of SplitMix64's
// sequence, whose place in it is `index`.
__device__ std::uint32_t reaction_word(std::uint64_t stream, std::uint32_t index) {
  constexpr std::uint64_t golden = 0x9E3779B97F4A7C15ULL;
  auto value = stream + static_cast<std::uint64_t>(index) * golden + golden;
  value = (value ^ (value >> 30)) * 0xBF58476D1CE4E5B9ULL;
  value = (value ^ (value >> 27)) * 0x94D049BB133111EBULL;
  return static_cast<std::uint32_t>((value ^ (value >> 31)) >> 32);
}

// A draw from the exponential distribution of rate one, by von Neumann's
// comparison of uniform draws. `words` moves past the words it uses.
__device__ float reaction_wait(std::uint64_t stream, std::uint32_t& words) {
  for (float whole = 0.0F;; whole += 1.0F) {
    std::uint32_t first = reaction_word(stream, words++);
    std::uint32_t last = first;
    bool odd = true;
    for (;;) {
      std::uint32_t next = reaction_word(stream, words++);
      if (next >= last) {
        break;
      }
      last = next;
      odd = !odd;
    }
    if (odd) {
      return whole + (static_cast<float>(first) + 0.5F) * 0x1p-32F;
    }
  }
}

// The propensity of one reaction at a cell's counts: none where a count would
// fall below zero, or where the stated one is negative.
__device__ float reaction_rate(std::uint32_t reaction, float stated, const float* counts,
                               const std::uint32_t* change_ends,
                               const device::CountChange* changes) {
  std::uint32_t first = reaction == 0U ? 0U : change_ends[reaction - 1U];
  for (std::uint32_t index = first; index < change_ends[reaction]; ++index) {
    if (counts[changes[index].property] + changes[index].amount < 0.0F) {
      return 0.0F;
    }
  }
  return stated > 0.0F ? stated : 0.0F;
}

// Plays the reactions of one cell out, one at a time, until its step ends or
// it has played as many as one launch does. Its counts, the time left, and the
// words it has used carry over to the next launch.
__global__ void advance_reactions(const float4* centers, const float4* geometry,
                                  const float* growth_rates, const std::int32_t* cell_types,
                                  const float* species, float* properties, const float* grid_levels,
                                  const RateInstructionGpu* instructions,
                                  const std::uint32_t* outputs, float* samples, float* workspace,
                                  const std::uint32_t* change_ends,
                                  const device::CountChange* changes, const std::uint64_t* streams,
                                  device::ReactionProgress* progress, std::uint32_t* status,
                                  device::CellRuleData data, device::ReactionData step,
                                  CellWeightView view) {
  const auto cell = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (cell >= data.cell_count) {
    return;
  }
  float left = progress[cell].left;
  std::uint32_t words = progress[cell].words;
  if (!(left > 0.0F)) {
    return;
  }

  float* cell_samples = samples + cell * data.signal_count;
  for (std::uint32_t signal = 0; signal < data.signal_count; ++signal) {
    cell_samples[signal] = cell_reading(view, grid_levels + signal * view.grid.shape.w, cell);
  }
  float* cell_workspace = workspace + cell * data.instruction_count;
  const float* cell_species = species + cell * data.species_count;
  float* counts = properties + cell * data.property_count;
  std::uint64_t stream = streams[cell];
  std::uint32_t report = MS_REACTION_UNFINISHED;
  for (std::uint32_t played = 0; played < MS_REACTIONS_PER_LAUNCH; ++played) {
    for (std::uint32_t index = played == 0U ? 0U : step.first_changing;
         index < data.instruction_count; ++index) {
      cell_workspace[index] = evaluate_instruction(
          instructions[index], cell_workspace, cell_species, cell_samples, counts, centers[cell],
          geometry[cell], growth_rates[cell], cell_types[cell], 0.0F);
    }
    float total = 0.0F;
    bool finite = true;
    for (std::uint32_t reaction = 0; reaction < data.output_count; ++reaction) {
      float stated = cell_workspace[outputs[reaction]];
      finite = finite && isfinite(stated);
      total += reaction_rate(reaction, stated, counts, change_ends, changes);
    }
    if (!finite) {
      report = MS_REACTION_NOT_FINITE;
      break;
    }
    if (!(total > 0.0F)) {
      report = 0U;
      break;
    }
    if (!(total * step.dt <= shared::reactions_per_step)) {
      report = MS_REACTION_TOO_MANY;
      break;
    }
    left -= reaction_wait(stream, words) / total;
    if (!(left > 0.0F)) {
      report = 0U;
      break;
    }
    float drawn = static_cast<float>(reaction_word(stream, words++)) * 0x1p-32F * total;
    std::uint32_t chosen = 0;
    float sum = 0.0F;
    for (std::uint32_t reaction = 0; reaction < data.output_count && !(drawn < sum); ++reaction) {
      float rate =
          reaction_rate(reaction, cell_workspace[outputs[reaction]], counts, change_ends, changes);
      if (rate > 0.0F) {
        chosen = reaction;
        sum += rate;
      }
    }
    bool countable = true;
    for (std::uint32_t index = chosen == 0U ? 0U : change_ends[chosen - 1U];
         index < change_ends[chosen]; ++index) {
      std::uint32_t property = changes[index].property;
      counts[property] += changes[index].amount;
      countable = countable && counts[property] < shared::largest_molecule_count;
    }
    if (!countable) {
      report = MS_REACTION_TOO_LARGE;
      break;
    }
  }
  progress[cell].left = report == MS_REACTION_UNFINISHED ? left : 0.0F;
  progress[cell].words = words;
  if (report != 0U) {
    atomicOr(status, report);
  }
}

// The right-hand side of the implicit step: each level plus what the cells in
// reach of its site add over the step. A cell releases to each site by its
// weight, and takes from each by its weight and by what the site holds, so it
// asks nothing of a site that has nothing.
__global__ void advance_coupled_grid(const float* levels, float* output, CellWeightView view,
                                     const float* cell_readings, const float* cell_signal_rates,
                                     std::uint32_t* error, float dt, std::uint32_t signal_count,
                                     std::uint32_t level_count, const std::uint32_t* ends,
                                     const std::uint32_t* entries) {
  const auto index = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (index >= level_count) {
    return;
  }

  const auto signal = index / view.grid.shape.w;
  const auto site = index - signal * view.grid.shape.w;
  const auto coordinates = site_coordinates(view.grid, site);
  const auto current = levels[index];

  // No cell reaches an obstacle, so a site inside one keeps its level.
  float source = 0.0F;
  const auto inverse_voxel_volume = 1.0F / view.grid.spacing.w;
  const auto first = site == 0 ? 0U : ends[site - 1];
  const auto last = ends[site];
  for (auto entry = first; entry < last; ++entry) {
    const auto cell = entries[entry];
    const auto weight = site_weight(view, cell, coordinates);
    const auto rate = cell_signal_rates[cell * signal_count + signal];
    const auto reading = cell_readings[cell * signal_count + signal];
    const auto share = rate < 0.0F && reading > 0.0F ? current / reading : 1.0F;
    source += weight * share * rate * inverse_voxel_volume;
  }
  const auto candidate = current + dt * source;
  output[index] = candidate;
  if (!isfinite(candidate)) {
    atomicOr(error, 2U);
  }
}

}  // namespace

cudaError_t launch_advance_coupled(
    float* species_levels, const float* properties, const float4* centers, const float4* geometry,
    const float* growth_rates, const std::int32_t* cell_types,
    const RateInstructionGpu* instructions, const std::uint32_t* species_outputs,
    const std::uint32_t* signal_outputs, float* workspace, const float* grid_levels,
    float* grid_output, float* cell_readings, float* cell_signal_rates, std::uint32_t* error,
    const CellWeightView& view, float dt, std::uint32_t species_count, std::uint32_t property_count,
    std::uint32_t signal_count, std::uint32_t instruction_count, std::uint32_t cell_count,
    std::uint32_t level_count, const std::uint32_t* ends, const std::uint32_t* entries,
    cudaStream_t stream) {
  if (cell_count != 0) {
    const auto cell_blocks = ((cell_count - 1) / threads_per_block) + 1;
    advance_coupled_cells<<<cell_blocks, threads_per_block, 0, stream>>>(
        species_levels, properties, centers, geometry, growth_rates, cell_types, instructions,
        species_outputs, signal_outputs, workspace, grid_levels, cell_readings, cell_signal_rates,
        error, view, dt, species_count, property_count, signal_count, instruction_count,
        cell_count);
    const auto cell_error = cudaGetLastError();
    if (cell_error != cudaSuccess) {
      return cell_error;
    }
  }
  if (level_count == 0) {
    return cudaSuccess;
  }
  const auto grid_blocks = ((level_count - 1) / threads_per_block) + 1;
  advance_coupled_grid<<<grid_blocks, threads_per_block, 0, stream>>>(
      grid_levels, grid_output, view, cell_readings, cell_signal_rates, error, dt, signal_count,
      level_count, ends, entries);
  return cudaGetLastError();
}

cudaError_t launch_evaluate_cell_rules(
    const float4* centers, const float4* geometry, const float* growth_rates,
    const std::int32_t* cell_types, const float* species, const float* properties,
    const float* grid_levels, const RateInstructionGpu* instructions, const std::uint32_t* outputs,
    float* samples, float* workspace, float* results, std::uint32_t* error,
    device::CellRuleData data, const CellWeightView& view, cudaStream_t stream) {
  if (data.cell_count == 0) {
    return cudaSuccess;
  }
  const auto cell_blocks = ((data.cell_count - 1) / threads_per_block) + 1;
  evaluate_cell_rules<<<cell_blocks, threads_per_block, 0, stream>>>(
      centers, geometry, growth_rates, cell_types, species, properties, grid_levels, instructions,
      outputs, samples, workspace, results, error, data, view);
  return cudaGetLastError();
}

cudaError_t launch_advance_reactions(
    const float4* centers, const float4* geometry, const float* growth_rates,
    const std::int32_t* cell_types, const float* species, float* properties,
    const float* grid_levels, const RateInstructionGpu* instructions, const std::uint32_t* outputs,
    float* samples, float* workspace, const std::uint32_t* change_ends,
    const device::CountChange* changes, const std::uint64_t* streams,
    device::ReactionProgress* progress, std::uint32_t* status, device::CellRuleData data,
    device::ReactionData step, const CellWeightView& view, cudaStream_t stream) {
  if (data.cell_count == 0) {
    return cudaSuccess;
  }
  const auto cell_blocks = ((data.cell_count - 1) / threads_per_block) + 1;
  advance_reactions<<<cell_blocks, threads_per_block, 0, stream>>>(
      centers, geometry, growth_rates, cell_types, species, properties, grid_levels, instructions,
      outputs, samples, workspace, change_ends, changes, streams, progress, status, data, step,
      view);
  return cudaGetLastError();
}

}  // namespace microsimulator::cuda

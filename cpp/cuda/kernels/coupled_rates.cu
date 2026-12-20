#include <cmath>
#include <cub/device/device_scan.cuh>

#include "contributors.cuh"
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

__device__ float axis_coordinate(float position, float origin, float spacing,
                                 std::uint32_t dimension) {
  if (dimension == 1) {
    return 0.0F;
  }
  return fminf(fmaxf((position - origin) / spacing, 0.0F), static_cast<float>(dimension - 1));
}

__device__ float axis_site_weight(float coordinate, std::uint32_t dimension, std::uint32_t site) {
  if (dimension == 1) {
    return site == 0 ? 1.0F : 0.0F;
  }
  const auto lower = static_cast<std::uint32_t>(floorf(coordinate));
  if (lower == dimension - 1) {
    return site == lower ? 1.0F : 0.0F;
  }
  const auto fraction = coordinate - static_cast<float>(lower);
  if (site == lower) {
    return 1.0F - fraction;
  }
  if (site == lower + 1) {
    return fraction;
  }
  return 0.0F;
}

__device__ float cell_site_weight(float4 center, SignalGridShapeGpu shape, float4 origin,
                                  float4 spacing, std::uint32_t x, std::uint32_t y,
                                  std::uint32_t z) {
  const auto coordinate_x = axis_coordinate(center.x, origin.x, spacing.x, shape.x);
  const auto coordinate_y = axis_coordinate(center.y, origin.y, spacing.y, shape.y);
  const auto coordinate_z = axis_coordinate(center.z, origin.z, spacing.z, shape.z);
  return axis_site_weight(coordinate_x, shape.x, x) * axis_site_weight(coordinate_y, shape.y, y) *
         axis_site_weight(coordinate_z, shape.z, z);
}

__device__ unsigned stencil_component(float4 center, SignalGridShapeGpu shape, float4 origin,
                                      float4 spacing, const std::uint8_t* obstacles) {
  float cx = axis_coordinate(center.x, origin.x, spacing.x, shape.x);
  float cy = axis_coordinate(center.y, origin.y, spacing.y, shape.y);
  float cz = axis_coordinate(center.z, origin.z, spacing.z, shape.z);
  unsigned lx = (unsigned)floor(cx), ly = (unsigned)floor(cy), lz = (unsigned)floor(cz);
  unsigned fluid = 0, seed = 0;
  float best = 0;
  for (unsigned bit = 0; bit < 8; ++bit) {
    unsigned x = lx + (bit >> 2), y = ly + ((bit >> 1) & 1u), z = lz + (bit & 1u);
    if (x >= shape.x || y >= shape.y || z >= shape.z) continue;
    float w = axis_site_weight(cx, shape.x, x) * axis_site_weight(cy, shape.y, y) *
              axis_site_weight(cz, shape.z, z);
    if (w <= 0 || obstacles[site_index(shape, x, y, z)] != 0) continue;
    fluid |= 1u << bit;
    if (w > best) {
      best = w;
      seed = 1u << bit;
    }
  }
  unsigned connected = seed;
  for (unsigned pass = 0; pass < 8; ++pass) {
    for (unsigned bit = 0; bit < 8; ++bit) {
      if ((connected & (1u << bit)) == 0) continue;
      connected |= fluid & ((1u << (bit ^ 1u)) | (1u << (bit ^ 2u)) | (1u << (bit ^ 4u)));
    }
  }
  return connected;
}

__device__ float sample_signal(const float* levels, SignalGridShapeGpu shape, float4 origin,
                               float4 spacing, const std::uint8_t* obstacles, float4 center,
                               std::uint32_t signal) {
  const auto coordinate_x = axis_coordinate(center.x, origin.x, spacing.x, shape.x);
  const auto coordinate_y = axis_coordinate(center.y, origin.y, spacing.y, shape.y);
  const auto coordinate_z = axis_coordinate(center.z, origin.z, spacing.z, shape.z);
  const auto lower_x = static_cast<std::uint32_t>(floorf(coordinate_x));
  const auto lower_y = static_cast<std::uint32_t>(floorf(coordinate_y));
  const auto lower_z = static_cast<std::uint32_t>(floorf(coordinate_z));
  const auto count_x = shape.x == 1 || lower_x == shape.x - 1 ? 1U : 2U;
  const auto count_y = shape.y == 1 || lower_y == shape.y - 1 ? 1U : 2U;
  const auto count_z = shape.z == 1 || lower_z == shape.z - 1 ? 1U : 2U;
  float result = 0.0F;
  const auto component = stencil_component(center, shape, origin, spacing, obstacles);
  float fluid_weight = 0.0F;
  bool dropped = false;
  for (std::uint32_t dx = 0; dx < count_x; ++dx) {
    const auto x = lower_x + dx;
    const auto weight_x = axis_site_weight(coordinate_x, shape.x, x);
    for (std::uint32_t dy = 0; dy < count_y; ++dy) {
      const auto y = lower_y + dy;
      const auto weight_y = axis_site_weight(coordinate_y, shape.y, y);
      for (std::uint32_t dz = 0; dz < count_z; ++dz) {
        const auto z = lower_z + dz;
        const auto weight_z = axis_site_weight(coordinate_z, shape.z, z);
        const auto weight = weight_x * weight_y * weight_z;
        if ((component & (1u << ((dx << 2) | (dy << 1) | dz))) == 0u) {
          if (weight != 0.0F) {
            dropped = true;
          }
          continue;
        }
        fluid_weight += weight;
        result += weight * grid_level(levels, shape, signal, x, y, z);
      }
    }
  }
  // A stencil with no fluid corner is rejected by the host's coupled-step
  // validation before any kernel runs, so the fluid weight is positive here.
  if (dropped) {
    result /= fluid_weight;
  }
  return result;
}

__device__ float cell_scatter_weight(float4 center, SignalGridShapeGpu shape, float4 origin,
                                     float4 spacing, const std::uint8_t* obstacles, std::uint32_t x,
                                     std::uint32_t y, std::uint32_t z) {
  // The raw weight is zero when the cell lies on a lattice plane away from
  // this site, and it is pure arithmetic, so testing it first skips the
  // obstacle and connectivity work for a site the cell does not feed.
  const auto raw = cell_site_weight(center, shape, origin, spacing, x, y, z);
  if (raw == 0.0F) {
    return 0.0F;
  }
  if (obstacles[site_index(shape, x, y, z)] != 0) {
    return 0.0F;
  }
  const auto coordinate_x = axis_coordinate(center.x, origin.x, spacing.x, shape.x);
  const auto coordinate_y = axis_coordinate(center.y, origin.y, spacing.y, shape.y);
  const auto coordinate_z = axis_coordinate(center.z, origin.z, spacing.z, shape.z);
  const auto lower_x = static_cast<std::uint32_t>(floorf(coordinate_x));
  const auto lower_y = static_cast<std::uint32_t>(floorf(coordinate_y));
  const auto lower_z = static_cast<std::uint32_t>(floorf(coordinate_z));
  const auto count_x = shape.x == 1 || lower_x == shape.x - 1 ? 1U : 2U;
  const auto count_y = shape.y == 1 || lower_y == shape.y - 1 ? 1U : 2U;
  const auto count_z = shape.z == 1 || lower_z == shape.z - 1 ? 1U : 2U;
  const auto component = stencil_component(center, shape, origin, spacing, obstacles);
  float fluid_weight = 0.0F;
  unsigned target_bit = ((x - lower_x) << 2) | ((y - lower_y) << 1) | (z - lower_z);
  if ((component & (1u << target_bit)) == 0u) return 0.0f;
  bool dropped = false;
  for (std::uint32_t dx = 0; dx < count_x; ++dx) {
    const auto sx = lower_x + dx;
    const auto weight_x = axis_site_weight(coordinate_x, shape.x, sx);
    for (std::uint32_t dy = 0; dy < count_y; ++dy) {
      const auto sy = lower_y + dy;
      const auto weight_y = axis_site_weight(coordinate_y, shape.y, sy);
      for (std::uint32_t dz = 0; dz < count_z; ++dz) {
        const auto sz = lower_z + dz;
        const auto weight_z = axis_site_weight(coordinate_z, shape.z, sz);
        const auto weight = weight_x * weight_y * weight_z;
        if ((component & (1u << ((dx << 2) | (dy << 1) | dz))) == 0u) {
          if (weight != 0.0F) {
            dropped = true;
          }
          continue;
        }
        fluid_weight += weight;
      }
    }
  }
  // A stencil with no fluid corner is rejected by the host's coupled-step
  // validation before any kernel runs, so the fluid weight is positive here.
  return dropped ? raw / fluid_weight : raw;
}

// The lattice sites a cell's trilinear stencil covers: `x` is the flat index of
// its lower corner, and `y` holds one bit per axis (x: 4, y: 2, z: 1) set when
// the stencil spans a second site along that axis.
__device__ uint2 scatter_stencil(float4 center, SignalGridShapeGpu shape, float4 origin,
                                 float4 spacing) {
  const auto lower_x =
      static_cast<std::uint32_t>(floorf(axis_coordinate(center.x, origin.x, spacing.x, shape.x)));
  const auto lower_y =
      static_cast<std::uint32_t>(floorf(axis_coordinate(center.y, origin.y, spacing.y, shape.y)));
  const auto lower_z =
      static_cast<std::uint32_t>(floorf(axis_coordinate(center.z, origin.z, spacing.z, shape.z)));
  const auto span_x = shape.x == 1 || lower_x == shape.x - 1 ? 0U : 4U;
  const auto span_y = shape.y == 1 || lower_y == shape.y - 1 ? 0U : 2U;
  const auto span_z = shape.z == 1 || lower_z == shape.z - 1 ? 0U : 1U;
  return make_uint2(site_index(shape, lower_x, lower_y, lower_z), span_x | span_y | span_z);
}

__device__ bool stencil_covers(uint2 stencil, std::uint32_t corner) {
  return (corner & ~stencil.y) == 0U;
}

__device__ std::uint32_t stencil_site(uint2 stencil, SignalGridShapeGpu shape,
                                      std::uint32_t corner) {
  return stencil.x + (corner >> 2) * shape.y * shape.z + ((corner >> 1) & 1U) * shape.z +
         (corner & 1U);
}

// Cell-to-grid scatter runs as a gather: every site sums the cells whose
// stencil covers it, in ascending cell order. The kernels below build that
// per-site cell list. Stencils are computed once and stored, so counting and
// filling walk identical integer site lists.
__global__ void coupled_scatter_stencils(const float4* centers, uint2* stencils,
                                         SignalGridShapeGpu shape, float4 origin, float4 spacing,
                                         std::uint32_t cell_count) {
  const auto cell = blockIdx.x * blockDim.x + threadIdx.x;
  if (cell >= cell_count) {
    return;
  }
  stencils[cell] = scatter_stencil(centers[cell], shape, origin, spacing);
}

__global__ void coupled_scatter_count(const uint2* stencils, std::uint32_t* counts,
                                      SignalGridShapeGpu shape, std::uint32_t cell_count) {
  const auto cell = blockIdx.x * blockDim.x + threadIdx.x;
  if (cell >= cell_count) {
    return;
  }
  const auto stencil = stencils[cell];
  for (std::uint32_t corner = 0; corner < 8; ++corner) {
    if (stencil_covers(stencil, corner)) {
      atomicAdd(&counts[stencil_site(stencil, shape, corner)], 1U);
    }
  }
}

// `ends` is the inclusive prefix sum of the per-site counts; site s owns
// entries [ends[s - 1], ends[s]). Cursors start at zero.
__global__ void coupled_scatter_fill(const uint2* stencils, std::uint32_t* cursors,
                                     const std::uint32_t* ends, std::uint32_t* cells,
                                     SignalGridShapeGpu shape, std::uint32_t cell_count) {
  const auto cell = blockIdx.x * blockDim.x + threadIdx.x;
  if (cell >= cell_count) {
    return;
  }
  const auto stencil = stencils[cell];
  for (std::uint32_t corner = 0; corner < 8; ++corner) {
    if (!stencil_covers(stencil, corner)) {
      continue;
    }
    const auto site = stencil_site(stencil, shape, corner);
    const auto first = site == 0 ? 0U : ends[site - 1];
    const auto offset = atomicAdd(&cursors[site], 1U);
    cells[first + offset] = cell;
  }
}

// Restores the max-heap property below `root` in a site's list of `count`
// cell indices.
__device__ void scatter_sift_down(std::uint32_t* cells, std::uint32_t root, std::uint32_t count) {
  const auto value = cells[root];
  for (;;) {
    auto child = 2U * root + 1U;
    if (child >= count) {
      break;
    }
    if (child + 1U < count && cells[child + 1U] > cells[child]) {
      ++child;
    }
    if (cells[child] <= value) {
      break;
    }
    cells[root] = cells[child];
    root = child;
  }
  cells[root] = value;
}

// Filling claims slots in arrival order; sorting each site's list restores the
// ascending cell order that makes the per-site sum reproducible. Heapsort
// keeps a site shared by many cells at O(n log n) without scratch storage.
__global__ void coupled_scatter_sort(const std::uint32_t* ends, std::uint32_t* cells,
                                     std::uint32_t site_count) {
  const auto site = blockIdx.x * blockDim.x + threadIdx.x;
  if (site >= site_count) {
    return;
  }
  const auto first = site == 0 ? 0U : ends[site - 1];
  const auto count = ends[site] - first;
  if (count < 2U || count > run_size) {
    return;
  }
  auto* list = cells + first;
  for (auto root = count / 2U; root > 0U; --root) {
    scatter_sift_down(list, root - 1U, count);
  }
  for (auto last = count - 1U; last > 0U; --last) {
    const auto largest = list[0];
    list[0] = list[last];
    list[last] = largest;
    scatter_sift_down(list, 0U, last);
  }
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
    float* cell_signal_rates, const std::uint8_t* obstacles, std::uint32_t* error,
    SignalGridShapeGpu shape, float4 origin, float4 spacing, float dt, std::uint32_t species_count,
    std::uint32_t property_count, std::uint32_t signal_count, std::uint32_t instruction_count,
    std::uint32_t cell_count) {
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
  auto* cell_signals = cell_signal_rates + signal_offset;
  for (std::uint32_t signal = 0; signal < signal_count; ++signal) {
    cell_signals[signal] =
        sample_signal(grid_levels, shape, origin, spacing, obstacles, centers[cell], signal);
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
    cell_signals[signal] = cell_workspace[signal_outputs[signal]];
  }
}

// Evaluates a cell rule plan for one cell from the state as it stands: its
// species undiluted, its properties, and the signals at its center.
__global__ void evaluate_cell_rules(const float4* centers, const float4* geometry,
                                    const float* growth_rates, const std::int32_t* cell_types,
                                    const float* species, const float* properties,
                                    const float* grid_levels, const std::uint8_t* obstacles,
                                    const RateInstructionGpu* instructions,
                                    const std::uint32_t* outputs, float* samples, float* workspace,
                                    float* results, std::uint32_t* error,
                                    device::CellRuleData data) {
  const auto cell = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (cell >= data.cell_count) {
    return;
  }

  const SignalGridShapeGpu shape{data.shape.x, data.shape.y, data.shape.z, data.shape.sites};
  auto* cell_samples = samples + cell * data.signal_count;
  for (std::uint32_t signal = 0; signal < data.signal_count; ++signal) {
    cell_samples[signal] = sample_signal(grid_levels, shape, data.origin, data.spacing, obstacles,
                                         centers[cell], signal);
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
                                  const std::uint8_t* obstacles,
                                  const RateInstructionGpu* instructions,
                                  const std::uint32_t* outputs, float* samples, float* workspace,
                                  const std::uint32_t* change_ends,
                                  const device::CountChange* changes, const std::uint64_t* streams,
                                  device::ReactionProgress* progress, std::uint32_t* status,
                                  device::CellRuleData data, device::ReactionData step) {
  const auto cell = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (cell >= data.cell_count) {
    return;
  }
  float left = progress[cell].left;
  std::uint32_t words = progress[cell].words;
  if (!(left > 0.0F)) {
    return;
  }

  const SignalGridShapeGpu shape{data.shape.x, data.shape.y, data.shape.z, data.shape.sites};
  float* cell_samples = samples + cell * data.signal_count;
  for (std::uint32_t signal = 0; signal < data.signal_count; ++signal) {
    cell_samples[signal] = sample_signal(grid_levels, shape, data.origin, data.spacing, obstacles,
                                         centers[cell], signal);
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
// reach of its site add over the step.
__global__ void advance_coupled_grid(const float* levels, float* output, const float4* centers,
                                     const float* cell_signal_rates, const std::uint8_t* obstacles,
                                     std::uint32_t* error, SignalGridShapeGpu shape, float4 origin,
                                     float4 spacing, float dt, std::uint32_t signal_count,
                                     std::uint32_t level_count, const std::uint32_t* scatter_ends,
                                     const std::uint32_t* scatter_cells) {
  const auto index = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (index >= level_count) {
    return;
  }

  const auto signal = index / shape.sites;
  const auto site = index - signal * shape.sites;
  const auto x = site / (shape.y * shape.z);
  const auto yz = site - x * shape.y * shape.z;
  const auto y = yz / shape.z;
  const auto z = yz - y * shape.z;
  const auto current = levels[index];
  if (obstacles[site] != 0) {
    output[index] = current;
    return;
  }

  float source = 0.0F;
  const auto inverse_voxel_volume = 1.0F / (spacing.x * spacing.y * spacing.z);
  const auto first = site == 0 ? 0U : scatter_ends[site - 1];
  const auto last = scatter_ends[site];
  for (auto entry = first; entry < last; ++entry) {
    const auto cell = scatter_cells[entry];
    const auto weight =
        cell_scatter_weight(centers[cell], shape, origin, spacing, obstacles, x, y, z);
    source += weight * cell_signal_rates[cell * signal_count + signal] * inverse_voxel_volume;
  }
  const auto candidate = current + dt * source;
  output[index] = candidate;
  if (!isfinite(candidate)) {
    atomicOr(error, 2U);
  }
}

}  // namespace

cudaError_t launch_coupled_scatter_lists(const float4* centers, uint2* stencils,
                                         std::uint32_t* counts, std::uint32_t* cursors,
                                         CudaBuffer<unsigned char>& scan, std::uint32_t* merge,
                                         std::uint32_t* cells, SignalGridShapeGpu shape,
                                         float4 origin, float4 spacing, std::uint32_t cell_count,
                                         cudaStream_t stream, const std::uint32_t** ends) {
  const auto site_bytes = static_cast<std::size_t>(shape.sites) * sizeof(std::uint32_t);
  auto status = cudaMemsetAsync(counts, 0, site_bytes, stream);
  if (status != cudaSuccess) {
    return status;
  }
  status = cudaMemsetAsync(cursors, 0, site_bytes, stream);
  if (status != cudaSuccess) {
    return status;
  }

  const auto cell_blocks = ((cell_count - 1) / threads_per_block) + 1;
  const auto site_blocks = ((shape.sites - 1) / threads_per_block) + 1;
  coupled_scatter_stencils<<<cell_blocks, threads_per_block, 0, stream>>>(
      centers, stencils, shape, origin, spacing, cell_count);
  status = cudaGetLastError();
  if (status != cudaSuccess) {
    return status;
  }
  coupled_scatter_count<<<cell_blocks, threads_per_block, 0, stream>>>(stencils, counts, shape,
                                                                       cell_count);
  status = cudaGetLastError();
  if (status != cudaSuccess) {
    return status;
  }

  std::size_t bytes = 0;
  status = cub::DeviceScan::InclusiveSum(nullptr, bytes, counts, counts, shape.sites, stream);
  if (status != cudaSuccess) return status;
  scan.reserve(bytes, "coupled prefix scan");
  status = cub::DeviceScan::InclusiveSum(scan.data(), bytes, counts, counts, shape.sites, stream);
  if (status != cudaSuccess) return status;
  *ends = counts;
  coupled_scatter_fill<<<cell_blocks, threads_per_block, 0, stream>>>(stencils, cursors, *ends,
                                                                      cells, shape, cell_count);
  status = cudaGetLastError();
  if (status != cudaSuccess) {
    return status;
  }
  if (cell_count > run_size) {
    sort_long_lists<<<std::min(shape.sites, 256U), run_size, 0, stream>>>(*ends, shape.sites, cells,
                                                                          merge);
    status = cudaGetLastError();
    if (status != cudaSuccess) return status;
  }
  coupled_scatter_sort<<<site_blocks, threads_per_block, 0, stream>>>(*ends, cells, shape.sites);
  return cudaGetLastError();
}

cudaError_t launch_advance_coupled(
    float* species_levels, const float* properties, const float4* centers, const float4* geometry,
    const float* growth_rates, const std::int32_t* cell_types,
    const RateInstructionGpu* instructions, const std::uint32_t* species_outputs,
    const std::uint32_t* signal_outputs, float* workspace, const float* grid_levels,
    float* grid_output, const std::uint8_t* obstacles, float* cell_signal_rates,
    std::uint32_t* error, SignalGridShapeGpu shape, float4 origin, float4 spacing, float dt,
    std::uint32_t species_count, std::uint32_t property_count, std::uint32_t signal_count,
    std::uint32_t instruction_count, std::uint32_t cell_count, std::uint32_t level_count,
    const std::uint32_t* scatter_ends, const std::uint32_t* scatter_cells, cudaStream_t stream) {
  if (cell_count != 0) {
    const auto cell_blocks = ((cell_count - 1) / threads_per_block) + 1;
    advance_coupled_cells<<<cell_blocks, threads_per_block, 0, stream>>>(
        species_levels, properties, centers, geometry, growth_rates, cell_types, instructions,
        species_outputs, signal_outputs, workspace, grid_levels, cell_signal_rates, obstacles,
        error, shape, origin, spacing, dt, species_count, property_count, signal_count,
        instruction_count, cell_count);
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
      grid_levels, grid_output, centers, cell_signal_rates, obstacles, error, shape, origin,
      spacing, dt, signal_count, level_count, scatter_ends, scatter_cells);
  return cudaGetLastError();
}

cudaError_t launch_evaluate_cell_rules(const float4* centers, const float4* geometry,
                                       const float* growth_rates, const std::int32_t* cell_types,
                                       const float* species, const float* properties,
                                       const float* grid_levels, const std::uint8_t* obstacles,
                                       const RateInstructionGpu* instructions,
                                       const std::uint32_t* outputs, float* samples,
                                       float* workspace, float* results, std::uint32_t* error,
                                       device::CellRuleData data, cudaStream_t stream) {
  if (data.cell_count == 0) {
    return cudaSuccess;
  }
  const auto cell_blocks = ((data.cell_count - 1) / threads_per_block) + 1;
  evaluate_cell_rules<<<cell_blocks, threads_per_block, 0, stream>>>(
      centers, geometry, growth_rates, cell_types, species, properties, grid_levels, obstacles,
      instructions, outputs, samples, workspace, results, error, data);
  return cudaGetLastError();
}

cudaError_t launch_advance_reactions(
    const float4* centers, const float4* geometry, const float* growth_rates,
    const std::int32_t* cell_types, const float* species, float* properties,
    const float* grid_levels, const std::uint8_t* obstacles, const RateInstructionGpu* instructions,
    const std::uint32_t* outputs, float* samples, float* workspace,
    const std::uint32_t* change_ends, const device::CountChange* changes,
    const std::uint64_t* streams, device::ReactionProgress* progress, std::uint32_t* status,
    device::CellRuleData data, device::ReactionData step, cudaStream_t stream) {
  if (data.cell_count == 0) {
    return cudaSuccess;
  }
  const auto cell_blocks = ((data.cell_count - 1) / threads_per_block) + 1;
  advance_reactions<<<cell_blocks, threads_per_block, 0, stream>>>(
      centers, geometry, growth_rates, cell_types, species, properties, grid_levels, obstacles,
      instructions, outputs, samples, workspace, change_ends, changes, streams, progress, status,
      data, step);
  return cudaGetLastError();
}

}  // namespace microsimulator::cuda

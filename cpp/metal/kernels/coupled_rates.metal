float effective_surface_area(float length, float radius) {
  return 2.0f * pi * radius * (length + 2.0f * radius);
}

float evaluate_instruction(const RateInstruction instruction, device const float* workspace,
                           device const float* species, device const float* signals,
                           device const float* properties, float4 center, float4 geometry,
                           float growth_rate, int cell_type, float volume_change_rate) {
  switch (instruction.operation) {
    case rate_op_constant:
      return instruction.value;
    case rate_op_species:
      return species[instruction.first];
    case rate_op_property:
      return properties[instruction.first];
    case rate_op_position_x:
      return center.x;
    case rate_op_position_y:
      return center.y;
    case rate_op_position_z:
      return center.z;
    case rate_op_cell_length:
      return geometry.x;
    case rate_op_cell_radius:
      return geometry.y;
    case rate_op_growth_rate:
      return growth_rate;
    case rate_op_cell_type:
      return float(cell_type);
    case rate_op_cell_volume_change_rate:
      return volume_change_rate;
    case rate_op_cell_volume:
      return geometry.z;  // Material volume, independent of deformation.
    case rate_op_cell_surface_area:
      return effective_surface_area(geometry.x, geometry.y);
    case rate_op_add:
      return workspace[instruction.first] + workspace[instruction.second];
    case rate_op_subtract:
      return workspace[instruction.first] - workspace[instruction.second];
    case rate_op_multiply:
      return workspace[instruction.first] * workspace[instruction.second];
    case rate_op_divide:
      return workspace[instruction.first] / workspace[instruction.second];
    case rate_op_power:
      return pow(workspace[instruction.first], workspace[instruction.second]);
    case rate_op_minimum:
      return min(workspace[instruction.first], workspace[instruction.second]);
    case rate_op_maximum:
      return max(workspace[instruction.first], workspace[instruction.second]);
    case rate_op_negate:
      return -workspace[instruction.first];
    case rate_op_exponential:
      return exp(workspace[instruction.first]);
    case rate_op_logarithm:
      return log(workspace[instruction.first]);
    case rate_op_less:
      return workspace[instruction.first] < workspace[instruction.second] ? 1.0f : 0.0f;
    case rate_op_less_equal:
      return workspace[instruction.first] <= workspace[instruction.second] ? 1.0f : 0.0f;
    case rate_op_greater:
      return workspace[instruction.first] > workspace[instruction.second] ? 1.0f : 0.0f;
    case rate_op_greater_equal:
      return workspace[instruction.first] >= workspace[instruction.second] ? 1.0f : 0.0f;
    case rate_op_equal:
      return workspace[instruction.first] == workspace[instruction.second] ? 1.0f : 0.0f;
    case rate_op_select:
      return workspace[instruction.first] != 0.0f ? workspace[instruction.second]
                                                  : workspace[instruction.third];
    case rate_op_signal:
      return signals[instruction.first];
    default:
      return NAN;
  }
}

kernel void advance_coupled_cells(
    device float* species_levels [[buffer(0)]], device const float* properties [[buffer(1)]],
    device const float4* centers [[buffer(2)]], device const float4* geometry [[buffer(3)]],
    device const float* growth_rates [[buffer(4)]], device const int* cell_types [[buffer(5)]],
    device const RateInstruction* instructions [[buffer(6)]],
    device const uint* species_outputs [[buffer(7)]],
    device const uint* signal_outputs [[buffer(8)]], device float* workspace [[buffer(9)]],
    device const float* grid_levels [[buffer(10)]], device float* cell_signal_rates [[buffer(11)]],
    device atomic_uint* error [[buffer(12)]], constant CellWeightGrid& grid [[buffer(13)]],
    device const CellBox* boxes [[buffer(14)]], device const float* weights [[buffer(15)]],
    constant float& dt [[buffer(16)]], constant uint& species_count [[buffer(17)]],
    constant uint& signal_count [[buffer(18)]], constant uint& instruction_count [[buffer(19)]],
    constant uint& cell_count [[buffer(20)]], device float* cell_readings [[buffer(21)]],
    constant uint& property_count [[buffer(22)]], uint cell [[thread_position_in_grid]]) {
  if (cell >= cell_count) {
    return;
  }

  uint species_offset = cell * species_count;
  float dilution = centers[cell].w;
  for (uint species = 0; species < species_count; ++species) {
    species_levels[species_offset + species] *= dilution;
  }

  uint signal_offset = cell * signal_count;
  device float* cell_signals = cell_readings + signal_offset;
  for (uint signal = 0; signal < signal_count; ++signal) {
    cell_signals[signal] =
        cell_reading(grid, boxes, weights, grid_levels + signal * grid.shape.w, cell);
  }

  uint workspace_offset = cell * instruction_count;
  device float* cell_workspace = workspace + workspace_offset;
  device const float* cell_species = species_levels + species_offset;
  for (uint index = 0; index < instruction_count; ++index) {
    float value = evaluate_instruction(instructions[index], cell_workspace, cell_species,
                                       cell_signals, properties + cell * property_count,
                                       centers[cell], geometry[cell], growth_rates[cell],
                                       cell_types[cell], dt == 0.0f ? 0.0f : geometry[cell].w / dt);
    cell_workspace[index] = value;
    if (!isfinite(value)) {
      atomic_fetch_or_explicit(error, 1u, memory_order_relaxed);
    }
  }

  for (uint species = 0; species < species_count; ++species) {
    float value =
        species_levels[species_offset + species] + dt * cell_workspace[species_outputs[species]];
    species_levels[species_offset + species] = value;
    if (!isfinite(value)) {
      atomic_fetch_or_explicit(error, 1u, memory_order_relaxed);
    }
  }
  for (uint signal = 0; signal < signal_count; ++signal) {
    cell_signal_rates[signal_offset + signal] = cell_workspace[signal_outputs[signal]];
  }
}

// The right-hand side of the implicit step: each level plus what the cells in
// reach of its site add over the step. A cell releases to each site by its
// weight, and takes from each by its weight and by what the site holds, so it
// asks nothing of a site that has nothing.
kernel void advance_coupled_grid(
    device const float* levels [[buffer(0)]], device float* output [[buffer(1)]],
    device const CellBox* boxes [[buffer(2)]], device const float* weights [[buffer(3)]],
    device const float* cell_signal_rates [[buffer(4)]], device atomic_uint* error [[buffer(5)]],
    constant CellWeightGrid& grid [[buffer(6)]], constant float& dt [[buffer(7)]],
    constant uint& signal_count [[buffer(8)]], constant uint& level_count [[buffer(9)]],
    device const uint* ends [[buffer(10)]], device const uint* entries [[buffer(11)]],
    device const float* cell_readings [[buffer(12)]], uint index [[thread_position_in_grid]]) {
  if (index >= level_count) {
    return;
  }
  uint signal = index / grid.shape.w;
  uint site = index - signal * grid.shape.w;
  uint3 coordinates = site_coordinates(grid, site);
  float current = levels[index];

  // No cell reaches an obstacle, so a site inside one keeps its level.
  float source = 0.0f;
  float inverse_voxel_volume = 1.0f / grid.spacing.w;
  uint first = site == 0u ? 0u : ends[site - 1u];
  uint last = ends[site];
  for (uint entry = first; entry < last; ++entry) {
    uint cell = entries[entry];
    float weight = site_weight(grid, boxes, weights, cell, coordinates);
    float rate = cell_signal_rates[cell * signal_count + signal];
    float reading = cell_readings[cell * signal_count + signal];
    float share = rate < 0.0f && reading > 0.0f ? current / reading : 1.0f;
    source += weight * share * rate * inverse_voxel_volume;
  }
  float candidate = current + dt * source;
  output[index] = candidate;
  if (!isfinite(candidate)) {
    atomic_fetch_or_explicit(error, 2u, memory_order_relaxed);
  }
}

// Evaluates a cell rule plan for one cell from the state as it stands: its
// species undiluted, its properties, and the signals it reads.
kernel void evaluate_cell_rules(
    device const float4* centers [[buffer(0)]], device const float4* geometry [[buffer(1)]],
    device const float* growth_rates [[buffer(2)]], device const int* cell_types [[buffer(3)]],
    device const float* species [[buffer(4)]], device const float* properties [[buffer(5)]],
    device const float* grid_levels [[buffer(6)]],
    device const RateInstruction* instructions [[buffer(7)]],
    device const uint* outputs [[buffer(8)]], device float* samples [[buffer(9)]],
    device float* workspace [[buffer(10)]], device float* results [[buffer(11)]],
    device atomic_uint* error [[buffer(12)]], constant CellRuleData& data [[buffer(13)]],
    constant CellWeightGrid& grid [[buffer(14)]], device const CellBox* boxes [[buffer(15)]],
    device const float* weights [[buffer(16)]], uint cell [[thread_position_in_grid]]) {
  if (cell >= data.cell_count) {
    return;
  }

  device float* cell_samples = samples + cell * data.signal_count;
  for (uint signal = 0; signal < data.signal_count; ++signal) {
    cell_samples[signal] =
        cell_reading(grid, boxes, weights, grid_levels + signal * grid.shape.w, cell);
  }

  device float* cell_workspace = workspace + cell * data.instruction_count;
  device const float* cell_species = species + cell * data.species_count;
  device const float* cell_properties = properties + cell * data.property_count;
  for (uint index = 0; index < data.instruction_count; ++index) {
    cell_workspace[index] = evaluate_instruction(
        instructions[index], cell_workspace, cell_species, cell_samples, cell_properties,
        centers[cell], geometry[cell], growth_rates[cell], cell_types[cell], 0.0f);
  }

  device float* cell_results = results + cell * data.output_count;
  for (uint output = 0; output < data.output_count; ++output) {
    float value = cell_workspace[outputs[output]];
    cell_results[output] = value;
    if (!isfinite(value)) {
      atomic_fetch_or_explicit(error, 1u, memory_order_relaxed);
    }
  }
}

// A word of 32 random bits: the upper half of a number of SplitMix64's
// sequence, whose place in it is `index`.
uint reaction_word(ulong stream, uint index) {
  constexpr ulong golden = 0x9E3779B97F4A7C15ul;
  ulong value = stream + ulong(index) * golden + golden;
  value = (value ^ (value >> 30)) * 0xBF58476D1CE4E5B9ul;
  value = (value ^ (value >> 27)) * 0x94D049BB133111EBul;
  return uint((value ^ (value >> 31)) >> 32);
}

// A draw from the exponential distribution of rate one, by von Neumann's
// comparison of uniform draws. `words` moves past the words it uses.
float reaction_wait(ulong stream, thread uint& words) {
  for (float whole = 0.0f;; whole += 1.0f) {
    uint first = reaction_word(stream, words++);
    uint last = first;
    bool odd = true;
    for (;;) {
      uint next = reaction_word(stream, words++);
      if (next >= last) {
        break;
      }
      last = next;
      odd = !odd;
    }
    if (odd) {
      return whole + (float(first) + 0.5f) * 0x1p-32f;
    }
  }
}

// The propensity of one reaction at a cell's counts: none where a count would
// fall below zero, or where the stated one is negative.
float reaction_rate(uint reaction, float stated, device const float* counts,
                    device const uint* change_ends, device const CountChange* changes) {
  uint first = reaction == 0u ? 0u : change_ends[reaction - 1u];
  for (uint index = first; index < change_ends[reaction]; ++index) {
    if (counts[changes[index].property] + changes[index].amount < 0.0f) {
      return 0.0f;
    }
  }
  return stated > 0.0f ? stated : 0.0f;
}

// Plays the reactions of one cell out, one at a time, until its step ends or
// it has played as many as one launch does. Its counts, the time left, and the
// words it has used carry over to the next launch.
kernel void advance_reactions(
    device const float4* centers [[buffer(0)]], device const float4* geometry [[buffer(1)]],
    device const float* growth_rates [[buffer(2)]], device const int* cell_types [[buffer(3)]],
    device const float* species [[buffer(4)]], device float* properties [[buffer(5)]],
    device const float* grid_levels [[buffer(6)]],
    device const RateInstruction* instructions [[buffer(7)]],
    device const uint* outputs [[buffer(8)]], device float* samples [[buffer(9)]],
    device float* workspace [[buffer(10)]], device const uint* change_ends [[buffer(11)]],
    device const CountChange* changes [[buffer(12)]], device const ulong* streams [[buffer(13)]],
    device ReactionProgress* progress [[buffer(14)]], device atomic_uint* status [[buffer(15)]],
    constant CellRuleData& data [[buffer(16)]], constant ReactionData& step [[buffer(17)]],
    constant CellWeightGrid& grid [[buffer(18)]], device const CellBox* boxes [[buffer(19)]],
    device const float* weights [[buffer(20)]], uint cell [[thread_position_in_grid]]) {
  if (cell >= data.cell_count) {
    return;
  }
  float left = progress[cell].left;
  uint words = progress[cell].words;
  if (!(left > 0.0f)) {
    return;
  }

  device float* cell_samples = samples + cell * data.signal_count;
  for (uint signal = 0; signal < data.signal_count; ++signal) {
    cell_samples[signal] =
        cell_reading(grid, boxes, weights, grid_levels + signal * grid.shape.w, cell);
  }
  device float* cell_workspace = workspace + cell * data.instruction_count;
  device const float* cell_species = species + cell * data.species_count;
  device float* counts = properties + cell * data.property_count;
  ulong stream = streams[cell];
  uint report = MS_REACTION_UNFINISHED;
  for (uint played = 0; played < MS_REACTIONS_PER_LAUNCH; ++played) {
    for (uint index = played == 0u ? 0u : step.first_changing; index < data.instruction_count;
         ++index) {
      cell_workspace[index] = evaluate_instruction(
          instructions[index], cell_workspace, cell_species, cell_samples, counts, centers[cell],
          geometry[cell], growth_rates[cell], cell_types[cell], 0.0f);
    }
    float total = 0.0f;
    bool finite = true;
    for (uint reaction = 0; reaction < data.output_count; ++reaction) {
      float stated = cell_workspace[outputs[reaction]];
      finite = finite && isfinite(stated);
      total += reaction_rate(reaction, stated, counts, change_ends, changes);
    }
    if (!finite) {
      report = MS_REACTION_NOT_FINITE;
      break;
    }
    if (!(total > 0.0f)) {
      report = 0u;
      break;
    }
    if (!(total * step.dt <= reactions_per_step)) {
      report = MS_REACTION_TOO_MANY;
      break;
    }
    left -= reaction_wait(stream, words) / total;
    if (!(left > 0.0f)) {
      report = 0u;
      break;
    }
    float drawn = float(reaction_word(stream, words++)) * 0x1p-32f * total;
    uint chosen = 0;
    float sum = 0.0f;
    for (uint reaction = 0; reaction < data.output_count && !(drawn < sum); ++reaction) {
      float rate =
          reaction_rate(reaction, cell_workspace[outputs[reaction]], counts, change_ends, changes);
      if (rate > 0.0f) {
        chosen = reaction;
        sum += rate;
      }
    }
    bool countable = true;
    for (uint index = chosen == 0u ? 0u : change_ends[chosen - 1u]; index < change_ends[chosen];
         ++index) {
      uint property = changes[index].property;
      counts[property] += changes[index].amount;
      countable = countable && counts[property] < largest_molecule_count;
    }
    if (!countable) {
      report = MS_REACTION_TOO_LARGE;
      break;
    }
  }
  progress[cell].left = report == MS_REACTION_UNFINISHED ? left : 0.0f;
  progress[cell].words = words;
  if (report != 0u) {
    atomic_fetch_or_explicit(status, report, memory_order_relaxed);
  }
}

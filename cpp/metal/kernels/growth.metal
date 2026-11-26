kernel void advance_growth(device float* lengths [[buffer(0)]],
                           device const float* growth_rates [[buffer(1)]],
                           constant float& dt [[buffer(2)]], constant uint& count [[buffer(3)]],
                           device const float* radii [[buffer(4)]],
                           constant uint& biomass [[buffer(5)]],
                           uint index [[thread_position_in_grid]]) {
  if (index >= count) {
    return;
  }
  if (biomass) {
    const float x = growth_rates[index] * dt;
    const float gain =
        abs(x) < 0.03f ? x * (1.0f + x * (0.5f + x * (1.0f / 6.0f + x / 24.0f))) : exp(x) - 1.0f;
    lengths[index] += gain * (lengths[index] + 2.0f * radii[index]);
  } else {
    lengths[index] += growth_rates[index] * lengths[index] * dt;
  }
}

kernel void nutrient_line(device float* diagonal [[buffer(0)]], device float* rhs [[buffer(1)]],
                          device float* upper [[buffer(2)]], constant uint& count [[buffer(3)]],
                          constant float& diffusion [[buffer(4)]],
                          constant uint& bandwidth [[buffer(5)]]) {
  if (bandwidth)
    nutrient_band_eliminate(diagonal, rhs, upper, count, bandwidth);
  else
    nutrient_line_eliminate(diagonal, rhs, upper, count, diffusion);
}

kernel void footprint_sum(device const uint* offsets [[buffer(0)]],
                          device const uint* columns [[buffer(1)]],
                          device const float* weights [[buffer(2)]],
                          device const float* values [[buffer(3)]], device float* out [[buffer(4)]],
                          constant uint& rows [[buffer(5)]], uint row [[thread_position_in_grid]]) {
  if (row >= rows) return;
  float sum = 0;
  for (uint edge = offsets[row]; edge < offsets[row + 1]; ++edge)
    sum += weights[edge] * values[columns[edge]];
  out[row] = sum;
}

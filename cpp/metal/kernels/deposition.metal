// Biomass deposition, over the weights and the site lists of cell_tents.metal.

// Each cell's reading of the sampled fields: the mean of each under the
// weights the cell deposits with. `samples` holds each field's values over
// the sites in turn, and `sampled` each field's readings over the cells.
kernel void deposit_gather(device const CellBox* boxes [[buffer(0)]],
                           device const float* weights [[buffer(1)]],
                           device const float* samples [[buffer(2)]],
                           device float* sampled [[buffer(3)]],
                           constant CellWeightGrid& grid [[buffer(4)]],
                           constant uint& sample_count [[buffer(5)]],
                           uint cell [[thread_position_in_grid]]) {
  if (cell >= grid.cell_count) {
    return;
  }
  for (uint sample = 0u; sample < sample_count; ++sample) {
    sampled[sample * grid.cell_count + cell] =
        cell_reading(grid, boxes, weights, samples + sample * grid.shape.w, cell);
  }
}

// Each site's biomass per unit volume, and for each channel the channel's
// per-cell value times biomass per unit volume, over the site's cells in
// ascending order.
kernel void deposit_sites(
    device const uint* ends [[buffer(0)]], device const uint* entries [[buffer(1)]],
    device const CellBox* boxes [[buffer(2)]], device const float* weights [[buffer(3)]],
    device const float* biomass [[buffer(4)]], device const float* channels [[buffer(5)]],
    device float* density [[buffer(6)]], device float* channel_density [[buffer(7)]],
    constant CellWeightGrid& grid [[buffer(8)]], constant uint& channel_count [[buffer(9)]],
    uint site [[thread_position_in_grid]]) {
  if (site >= grid.shape.w) {
    return;
  }
  uint first = site == 0u ? 0u : ends[site - 1u];
  uint last = ends[site];
  uint3 coordinates = site_coordinates(grid, site);
  float mass = 0.0f;
  for (uint entry = first; entry < last; ++entry) {
    uint cell = entries[entry];
    mass += biomass[cell] * site_weight(grid, boxes, weights, cell, coordinates);
  }
  density[site] = mass / grid.spacing.w;
  for (uint channel = 0u; channel < channel_count; ++channel) {
    float amount = 0.0f;
    for (uint entry = first; entry < last; ++entry) {
      uint cell = entries[entry];
      float deposited = biomass[cell] * site_weight(grid, boxes, weights, cell, coordinates);
      amount += channels[channel * grid.cell_count + cell] * deposited;
    }
    channel_density[channel * grid.shape.w + site] = amount / grid.spacing.w;
  }
}

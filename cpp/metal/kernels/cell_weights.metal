// Reading the weights of cells, which cell_tents.metal computes.

// The flat index of the box site at `local`, which counts x-major and
// z-minor through the box as the grid counts its sites.
static uint box_site(constant CellWeightGrid& grid, CellBox box, uint local) {
  uint iz = local % box.extent.z;
  uint iy = (local / box.extent.z) % box.extent.y;
  uint ix = local / (box.extent.y * box.extent.z);
  return ((box.lower.x + ix) * grid.shape.y + box.lower.y + iy) * grid.shape.z + box.lower.z + iz;
}

// The grid coordinates of the site with a flat index.
static uint3 site_coordinates(constant CellWeightGrid& grid, uint site) {
  return uint3(site / (grid.shape.y * grid.shape.z), (site / grid.shape.z) % grid.shape.y,
               site % grid.shape.z);
}

// The weight that `cell` carries at the site at grid coordinates `site`,
// which its box contains.
static float site_weight(constant CellWeightGrid& grid, device const CellBox* boxes,
                         device const float* weights, uint cell, uint3 site) {
  CellBox box = boxes[cell];
  uint3 offset = site - box.lower.xyz;
  uint local = (offset.x * box.extent.y + offset.y) * box.extent.z + offset.z;
  return weights[cell * grid.box.w + local];
}

// What `cell` reads of a field over the sites: its sum under the weights.
static float cell_reading(constant CellWeightGrid& grid, device const CellBox* boxes,
                          device const float* weights, device const float* field, uint cell) {
  CellBox box = boxes[cell];
  device const float* block = weights + cell * grid.box.w;
  float sum = 0.0f;
  for (uint local = 0u; local < box.extent.w; ++local) {
    if (block[local] > 0.0f) {
      sum += block[local] * field[box_site(grid, box, local)];
    }
  }
  return sum;
}

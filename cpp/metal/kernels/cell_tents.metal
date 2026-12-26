// The weights of cells over a grid, and the cells that reach each site.
//
// The work runs in five passes over two index spaces:
//
//   1. weigh_cells (per cell): the cell's box and the weights of its
//      tent over the box, restricted to one connected fluid region.
//   2. count_site_cells (per cell): how many cells reach each site.
//   3. scan_blocks and scan_add of scan.metal (per site): the inclusive
//      prefix sum of the counts, which gives each site its range of
//      entries.
//   4. fill_site_cells (per cell): each cell enters itself in the range of
//      every site it reaches, in whatever order the cells arrive.
//   5. sort_site_cells (per site): each site sorts its cells into ascending
//      order.

// Integral of the unit tent, 1 - |u| on [-1, 1], from -1 up to `edge`.
static float tent_cdf(float edge) {
  if (edge <= -1.0f) {
    return 0.0f;
  }
  if (edge < 0.0f) {
    return 0.5f * (edge + 1.0f) * (edge + 1.0f);
  }
  if (edge < 1.0f) {
    return 1.0f - 0.5f * (1.0f - edge) * (1.0f - edge);
  }
  return 1.0f;
}

// The integral over site `index` of a tent of `radius` about `center`, along
// an axis whose sites are centered at origin + index * spacing.
static float axis_weight(uint index, float origin, float spacing, float center, float radius) {
  float lower = (origin + (float(index) - 0.5f) * spacing - center) / radius;
  float upper = (origin + (float(index) + 0.5f) * spacing - center) / radius;
  return tent_cdf(upper) - tent_cdf(lower);
}

// The box of sites that the tent of a cell centered at `center` reaches; a
// cell outside the sites' extent has an empty box.
static CellBox cell_box(constant CellWeightGrid& grid, float4 center) {
  float3 origin = grid.origin.xyz;
  float3 spacing = grid.spacing.xyz;
  float3 count = float3(grid.shape.xyz);
  float3 first = origin - 0.5f * spacing;
  float3 end = origin + (count - 0.5f) * spacing;
  bool inside = all(center.xyz >= first) && all(center.xyz < end);
  CellBox box;
  box.lower = uint4(0u);
  box.extent = uint4(0u);
  if (inside) {
    float3 radius = max(float3(center.w), grid.least_radius.xyz);
    int3 low = max(int3(floor((center.xyz - radius - origin) / spacing + 0.5f)), int3(0));
    int3 high = int3(ceil((center.xyz + radius - origin) / spacing + 0.5f));
    high = clamp(high, low, max(low, int3(grid.shape.xyz)));
    uint3 extent = min(uint3(high - low), grid.box.xyz);
    box.lower = uint4(uint3(low), 1u);
    box.extent = uint4(extent, extent.x * extent.y * extent.z);
  }
  return box;
}

// The box and weights of one cell, which sum to its share. Where the grid has
// obstacles, only the face-connected fluid region holding the strongest
// weight carries weight: corner contact is not fluid, and a cell does not
// reach through a wall. All weights are zero where the box holds no fluid.
kernel void weigh_cells(device const float4* centers [[buffer(0)]],
                        device const uchar* solid [[buffer(1)]],
                        device CellBox* boxes [[buffer(2)]], device float* weights [[buffer(3)]],
                        device const float* shares [[buffer(4)]],
                        constant CellWeightGrid& grid [[buffer(5)]],
                        uint cell [[thread_position_in_grid]]) {
  if (cell >= grid.cell_count) {
    return;
  }
  float4 center = centers[cell];
  CellBox box = cell_box(grid, center);
  boxes[cell] = box;
  if (box.lower.w == 0u) {
    return;
  }
  device float* block = weights + cell * grid.box.w;
  uint ex = box.extent.x;
  uint ey = box.extent.y;
  uint ez = box.extent.z;
  float3 radius = max(float3(center.w), grid.least_radius.xyz);
  float strongest = 0.0f;
  uint seed = 0u;
  for (uint ix = 0u; ix < ex; ++ix) {
    float wx = axis_weight(box.lower.x + ix, grid.origin.x, grid.spacing.x, center.x, radius.x);
    for (uint iy = 0u; iy < ey; ++iy) {
      float wxy =
          wx * axis_weight(box.lower.y + iy, grid.origin.y, grid.spacing.y, center.y, radius.y);
      for (uint iz = 0u; iz < ez; ++iz) {
        uint local = (ix * ey + iy) * ez + iz;
        float weight =
            wxy * axis_weight(box.lower.z + iz, grid.origin.z, grid.spacing.z, center.z, radius.z);
        if (grid.has_obstacles != 0u && solid[box_site(grid, box, local)] != 0u) {
          weight = 0.0f;
        }
        block[local] = weight;
        if (weight > strongest) {
          strongest = weight;
          seed = local;
        }
      }
    }
  }
  if (!(strongest > 0.0f)) {
    return;
  }
  if (grid.has_obstacles != 0u) {
    // A negative weight marks a site reached from the seed. Sweeps repeat
    // until one reaches no new site.
    uint plane = ey * ez;
    block[seed] = -block[seed];
    bool changed = true;
    while (changed) {
      changed = false;
      for (uint local = 0u; local < box.extent.w; ++local) {
        if (!(block[local] > 0.0f)) {
          continue;
        }
        uint ix = local / plane;
        uint iy = (local / ez) % ey;
        uint iz = local % ez;
        bool reached =
            (ix > 0u && block[local - plane] < 0.0f) ||
            (ix + 1u < ex && block[local + plane] < 0.0f) ||
            (iy > 0u && block[local - ez] < 0.0f) || (iy + 1u < ey && block[local + ez] < 0.0f) ||
            (iz > 0u && block[local - 1u] < 0.0f) || (iz + 1u < ez && block[local + 1u] < 0.0f);
        if (reached) {
          block[local] = -block[local];
          changed = true;
        }
      }
    }
    for (uint local = 0u; local < box.extent.w; ++local) {
      block[local] = block[local] < 0.0f ? -block[local] : 0.0f;
    }
  }
  float total = 0.0f;
  for (uint local = 0u; local < box.extent.w; ++local) {
    total += block[local];
  }
  for (uint local = 0u; local < box.extent.w; ++local) {
    block[local] *= shares[cell] / total;
  }
}

// Counts each cell once at every site where it carries weight.
kernel void count_site_cells(device const CellBox* boxes [[buffer(0)]],
                             device const float* weights [[buffer(1)]],
                             device atomic_uint* counts [[buffer(2)]],
                             constant CellWeightGrid& grid [[buffer(3)]],
                             uint cell [[thread_position_in_grid]]) {
  if (cell >= grid.cell_count) {
    return;
  }
  CellBox box = boxes[cell];
  device const float* block = weights + cell * grid.box.w;
  for (uint local = 0u; local < box.extent.w; ++local) {
    if (block[local] > 0.0f) {
      atomic_fetch_add_explicit(&counts[box_site(grid, box, local)], 1u, memory_order_relaxed);
    }
  }
}

// Enters each cell in the range of every site where it carries weight.
// `ends` is the inclusive prefix sum of the counts; site s owns entries
// [ends[s - 1], ends[s]). Cursors start at zero.
kernel void fill_site_cells(device const CellBox* boxes [[buffer(0)]],
                            device const float* weights [[buffer(1)]],
                            device const uint* ends [[buffer(2)]],
                            device atomic_uint* cursors [[buffer(3)]],
                            device uint* entries [[buffer(4)]],
                            constant CellWeightGrid& grid [[buffer(5)]],
                            uint cell [[thread_position_in_grid]]) {
  if (cell >= grid.cell_count) {
    return;
  }
  CellBox box = boxes[cell];
  device const float* block = weights + cell * grid.box.w;
  for (uint local = 0u; local < box.extent.w; ++local) {
    if (!(block[local] > 0.0f)) {
      continue;
    }
    uint site = box_site(grid, box, local);
    uint first = site == 0u ? 0u : ends[site - 1u];
    uint offset = atomic_fetch_add_explicit(&cursors[site], 1u, memory_order_relaxed);
    entries[first + offset] = cell;
  }
}

// Restores the max-heap property below `root` in a list of `count` cells.
static void sift_down(device uint* list, uint root, uint count) {
  uint value = list[root];
  for (;;) {
    uint child = 2u * root + 1u;
    if (child >= count) {
      break;
    }
    if (child + 1u < count && list[child + 1u] > list[child]) {
      ++child;
    }
    if (list[child] <= value) {
      break;
    }
    list[root] = list[child];
    root = child;
  }
  list[root] = value;
}

// Sorts each site's cells into ascending order, so that a sum over them gives
// the same result every time. Heapsort keeps a site that many cells reach at
// O(n log n) without scratch storage.
kernel void sort_site_cells(device const uint* ends [[buffer(0)]],
                            device uint* entries [[buffer(1)]],
                            constant CellWeightGrid& grid [[buffer(2)]],
                            uint site [[thread_position_in_grid]]) {
  if (site >= grid.shape.w) {
    return;
  }
  uint first = site == 0u ? 0u : ends[site - 1u];
  uint count = ends[site] - first;
  if (count < 2u) {
    return;
  }
  device uint* list = entries + first;
  for (uint root = count / 2u; root > 0u; --root) {
    sift_down(list, root - 1u, count);
  }
  for (uint last = count - 1u; last > 0u; --last) {
    uint largest = list[0];
    list[0] = list[last];
    list[last] = largest;
    sift_down(list, 0u, last);
  }
}

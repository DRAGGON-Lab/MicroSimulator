#pragma once

#include <cuda_runtime.h>

#include "cuda/device_types.cuh"

// Reading the weights of cells, which cuda_cell_weights.cu computes.
namespace microsimulator::cuda {

// Device pointers to a weighing, as the kernels that read it take them.
struct CellWeightView {
  device::CellWeightGrid grid;
  const device::CellBox* boxes;
  const float* weights;
};

// The flat index of the box site at `local`, which counts x-major and
// z-minor through the box as the grid counts its sites.
__device__ inline unsigned int box_site(const device::CellWeightGrid& grid,
                                        const device::CellBox& box, unsigned int local) {
  const unsigned int iz = local % box.extent.z;
  const unsigned int iy = (local / box.extent.z) % box.extent.y;
  const unsigned int ix = local / (box.extent.y * box.extent.z);
  return ((box.lower.x + ix) * grid.shape.y + box.lower.y + iy) * grid.shape.z + box.lower.z + iz;
}

// The grid coordinates of the site with a flat index.
__device__ inline uint3 site_coordinates(const device::CellWeightGrid& grid, unsigned int site) {
  return make_uint3(site / (grid.shape.y * grid.shape.z), (site / grid.shape.z) % grid.shape.y,
                    site % grid.shape.z);
}

// The weight that `cell` carries at the site at grid coordinates `site`,
// which its box contains.
__device__ inline float site_weight(const CellWeightView& view, unsigned int cell, uint3 site) {
  const auto box = view.boxes[cell];
  const unsigned int local =
      ((site.x - box.lower.x) * box.extent.y + (site.y - box.lower.y)) * box.extent.z +
      (site.z - box.lower.z);
  return view.weights[cell * view.grid.box.w + local];
}

// What `cell` reads of a field over the sites: its sum under the weights.
__device__ inline float cell_reading(const CellWeightView& view, const float* field,
                                     unsigned int cell) {
  const auto box = view.boxes[cell];
  const float* block = view.weights + cell * view.grid.box.w;
  float sum = 0.0f;
  for (unsigned int local = 0; local < box.extent.w; ++local) {
    if (block[local] > 0.0f) {
      sum += block[local] * field[box_site(view.grid, box, local)];
    }
  }
  return sum;
}

}  // namespace microsimulator::cuda

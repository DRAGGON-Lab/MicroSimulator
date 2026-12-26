#include <cuda_runtime.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <cub/device/device_scan.cuh>
#include <stdexcept>
#include <string>

#include "cuda_cell_weights.cuh"
#include "kernels/contributors.cuh"

namespace microsimulator::cuda {
namespace {

void check_cuda(cudaError_t result, const char* operation) {
  if (result != cudaSuccess) {
    throw std::runtime_error(std::string(operation) + ": " + cudaGetErrorString(result));
  }
}

constexpr unsigned int block_size = 256;

[[nodiscard]] unsigned int blocks(std::uint32_t count) {
  return (count + block_size - 1) / block_size;
}

__device__ unsigned int element_index() {
  return blockIdx.x * blockDim.x + threadIdx.x;
}

// Integral of the unit tent, 1 - |u| on [-1, 1], from -1 up to `edge`.
__device__ float tent_cdf(float edge) {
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
__device__ float axis_weight(unsigned int index, float origin, float spacing, float center,
                             float radius) {
  const float lower = (origin + (float(index) - 0.5f) * spacing - center) / radius;
  const float upper = (origin + (float(index) + 0.5f) * spacing - center) / radius;
  return tent_cdf(upper) - tent_cdf(lower);
}

// The radius of a cell's tent along each axis.
__device__ float3 tent_radii(const device::CellWeightGrid& grid, float4 center) {
  return make_float3(fmaxf(center.w, grid.least_radius.x), fmaxf(center.w, grid.least_radius.y),
                     fmaxf(center.w, grid.least_radius.z));
}

// The box of sites that the tent of a cell centered at `center` reaches; a
// cell outside the sites' extent has an empty box.
__device__ device::CellBox cell_box(const device::CellWeightGrid& grid, float4 center) {
  const float centers[3] = {center.x, center.y, center.z};
  const float origins[3] = {grid.origin.x, grid.origin.y, grid.origin.z};
  const float spacings[3] = {grid.spacing.x, grid.spacing.y, grid.spacing.z};
  const unsigned int counts[3] = {grid.shape.x, grid.shape.y, grid.shape.z};
  const unsigned int largest[3] = {grid.box.x, grid.box.y, grid.box.z};
  const float3 radius = tent_radii(grid, center);
  const float radii[3] = {radius.x, radius.y, radius.z};
  unsigned int lower[3] = {0, 0, 0};
  unsigned int extent[3] = {0, 0, 0};
  bool inside = true;
  for (int axis = 0; axis < 3; ++axis) {
    const float first = origins[axis] - spacings[axis] * 0.5f;
    const float end = origins[axis] + (float(counts[axis]) - 0.5f) * spacings[axis];
    inside = inside && centers[axis] >= first && centers[axis] < end;
  }
  if (inside) {
    for (int axis = 0; axis < 3; ++axis) {
      const int low = max(
          0, int(floorf((centers[axis] - radii[axis] - origins[axis]) / spacings[axis] + 0.5f)));
      int high = int(ceilf((centers[axis] + radii[axis] - origins[axis]) / spacings[axis] + 0.5f));
      high = min(high, max(low, int(counts[axis])));
      high = max(high, low);
      lower[axis] = unsigned(low);
      extent[axis] = min(unsigned(high - low), largest[axis]);
    }
  }
  device::CellBox box;
  box.lower = make_uint4(lower[0], lower[1], lower[2], inside ? 1u : 0u);
  box.extent = make_uint4(extent[0], extent[1], extent[2], extent[0] * extent[1] * extent[2]);
  return box;
}

// The box and weights of one cell, which sum to its share. Where the grid
// has obstacles, only the face-connected fluid region holding the strongest
// weight carries weight: corner contact is not fluid, and a cell does not
// reach through a wall. All weights are zero where the box holds no fluid.
__global__ void weigh_cells(device::CellWeightGrid grid, const float4* centers, const float* shares,
                            const unsigned char* solid, device::CellBox* boxes, float* weights) {
  const auto cell = element_index();
  if (cell >= grid.cell_count) {
    return;
  }
  const float4 center = centers[cell];
  const auto box = cell_box(grid, center);
  boxes[cell] = box;
  if (box.lower.w == 0) {
    return;
  }
  float* block = weights + cell * grid.box.w;
  const unsigned int ex = box.extent.x;
  const unsigned int ey = box.extent.y;
  const unsigned int ez = box.extent.z;
  const float3 radius = tent_radii(grid, center);
  float strongest = 0.0f;
  unsigned int seed = 0;
  for (unsigned int ix = 0; ix < ex; ++ix) {
    const float wx =
        axis_weight(box.lower.x + ix, grid.origin.x, grid.spacing.x, center.x, radius.x);
    for (unsigned int iy = 0; iy < ey; ++iy) {
      const float wxy =
          wx * axis_weight(box.lower.y + iy, grid.origin.y, grid.spacing.y, center.y, radius.y);
      for (unsigned int iz = 0; iz < ez; ++iz) {
        const unsigned int local = (ix * ey + iy) * ez + iz;
        float weight =
            wxy * axis_weight(box.lower.z + iz, grid.origin.z, grid.spacing.z, center.z, radius.z);
        if (grid.has_obstacles != 0 && solid[box_site(grid, box, local)] != 0) {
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
  if (grid.has_obstacles != 0) {
    // A negative weight marks a site reached from the seed. Sweeps repeat
    // until one reaches no new site.
    const unsigned int plane = ey * ez;
    block[seed] = -block[seed];
    bool changed = true;
    while (changed) {
      changed = false;
      for (unsigned int local = 0; local < box.extent.w; ++local) {
        if (!(block[local] > 0.0f)) {
          continue;
        }
        const unsigned int ix = local / plane;
        const unsigned int iy = (local / ez) % ey;
        const unsigned int iz = local % ez;
        const bool reached =
            (ix > 0 && block[local - plane] < 0.0f) ||
            (ix + 1 < ex && block[local + plane] < 0.0f) || (iy > 0 && block[local - ez] < 0.0f) ||
            (iy + 1 < ey && block[local + ez] < 0.0f) || (iz > 0 && block[local - 1] < 0.0f) ||
            (iz + 1 < ez && block[local + 1] < 0.0f);
        if (reached) {
          block[local] = -block[local];
          changed = true;
        }
      }
    }
    for (unsigned int local = 0; local < box.extent.w; ++local) {
      block[local] = block[local] < 0.0f ? -block[local] : 0.0f;
    }
  }
  float total = 0.0f;
  for (unsigned int local = 0; local < box.extent.w; ++local) {
    total += block[local];
  }
  for (unsigned int local = 0; local < box.extent.w; ++local) {
    block[local] *= shares[cell] / total;
  }
}

// Counts each cell once at every site where it carries weight.
__global__ void count_site_cells(device::CellWeightGrid grid, const device::CellBox* boxes,
                                 const float* weights, unsigned int* counts) {
  const auto cell = element_index();
  if (cell >= grid.cell_count) {
    return;
  }
  const auto box = boxes[cell];
  const float* block = weights + cell * grid.box.w;
  for (unsigned int local = 0; local < box.extent.w; ++local) {
    if (block[local] > 0.0f) {
      atomicAdd(&counts[box_site(grid, box, local)], 1u);
    }
  }
}

// Enters each cell in the range of every site where it carries weight.
// `ends` is the inclusive prefix sum of the counts; site s owns entries
// [ends[s - 1], ends[s]). Cursors start at zero.
__global__ void fill_site_cells(device::CellWeightGrid grid, const device::CellBox* boxes,
                                const float* weights, const unsigned int* ends,
                                unsigned int* cursors, unsigned int* entries) {
  const auto cell = element_index();
  if (cell >= grid.cell_count) {
    return;
  }
  const auto box = boxes[cell];
  const float* block = weights + cell * grid.box.w;
  for (unsigned int local = 0; local < box.extent.w; ++local) {
    if (!(block[local] > 0.0f)) {
      continue;
    }
    const unsigned int site = box_site(grid, box, local);
    const unsigned int first = site == 0 ? 0 : ends[site - 1];
    entries[first + atomicAdd(&cursors[site], 1u)] = cell;
  }
}

// Restores the max-heap property below `root` in a list of `count` cells.
__device__ void sift_down(unsigned int* list, unsigned int root, unsigned int count) {
  const unsigned int value = list[root];
  for (;;) {
    unsigned int child = 2 * root + 1;
    if (child >= count) {
      break;
    }
    if (child + 1 < count && list[child + 1] > list[child]) {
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
__global__ void sort_site_cells(device::CellWeightGrid grid, const unsigned int* ends,
                                unsigned int* entries) {
  const auto site = element_index();
  if (site >= grid.shape.w) {
    return;
  }
  const unsigned int first = site == 0 ? 0 : ends[site - 1];
  const unsigned int count = ends[site] - first;
  if (count < 2 || count > run_size) {
    return;
  }
  unsigned int* list = entries + first;
  for (unsigned int root = count / 2; root > 0; --root) {
    sift_down(list, root - 1, count);
  }
  for (unsigned int last = count - 1; last > 0; --last) {
    const unsigned int largest = list[0];
    list[0] = list[last];
    list[last] = largest;
    sift_down(list, 0, last);
  }
}

}  // namespace

void CellWeights::launch_weights(const detail::CellWeightPlan& plan, const float4* centers,
                                 const float* shares, const std::uint8_t* solid,
                                 cudaStream_t stream) {
  static_assert(sizeof(grid_) == sizeof(plan.grid));
  std::memcpy(&grid_, &plan.grid, sizeof(grid_));
  boxes_.reserve(std::max<std::size_t>(grid_.cell_count, 1), "cell boxes");
  weights_.reserve(std::max<std::size_t>(plan.weight_count(), 1), "cell weights");
  if (grid_.cell_count == 0) {
    return;
  }
  weigh_cells<<<blocks(grid_.cell_count), block_size, 0, stream>>>(grid_, centers, shares, solid,
                                                                   boxes_.data(), weights_.data());
  check_cuda(cudaGetLastError(), "failed to launch the CUDA cell-weight kernel");
}

void CellWeights::launch_site_cells(cudaStream_t stream) {
  const auto sites = grid_.shape.w;
  // Each cell enters at most every site of its box.
  const auto most =
      std::max<std::size_t>(static_cast<std::size_t>(grid_.cell_count) * grid_.box.w, 1);
  counts_.reserve(sites, "cell counts by site");
  cursors_.reserve(sites, "cell cursors by site");
  entries_.reserve(most, "cells by site");
  check_cuda(cudaMemsetAsync(counts_.data(), 0, sites * sizeof(std::uint32_t), stream),
             "failed to clear the CUDA cell counts");
  check_cuda(cudaMemsetAsync(cursors_.data(), 0, sites * sizeof(std::uint32_t), stream),
             "failed to clear the CUDA cell cursors");
  if (grid_.cell_count == 0) {
    return;
  }
  count_site_cells<<<blocks(grid_.cell_count), block_size, 0, stream>>>(
      grid_, boxes_.data(), weights_.data(), counts_.data());
  check_cuda(cudaGetLastError(), "failed to launch the CUDA cell-count kernel");

  std::size_t bytes = 0;
  check_cuda(
      cub::DeviceScan::InclusiveSum(nullptr, bytes, counts_.data(), counts_.data(), sites, stream),
      "failed to size a CUDA scan");
  scan_.reserve(std::max<std::size_t>(bytes, 1), "cell count scan");
  check_cuda(cub::DeviceScan::InclusiveSum(scan_.data(), bytes, counts_.data(), counts_.data(),
                                           sites, stream),
             "failed to run a CUDA scan");

  fill_site_cells<<<blocks(grid_.cell_count), block_size, 0, stream>>>(
      grid_, boxes_.data(), weights_.data(), counts_.data(), cursors_.data(), entries_.data());
  check_cuda(cudaGetLastError(), "failed to launch the CUDA cell-fill kernel");
  if (grid_.cell_count > run_size) {
    merge_.reserve(most, "cell list merge");
    sort_long_lists<<<std::min<unsigned>(sites, 256), run_size, 0, stream>>>(
        counts_.data(), sites, entries_.data(), merge_.data());
    check_cuda(cudaGetLastError(), "failed to sort the CUDA cell lists");
  }
  sort_site_cells<<<blocks(sites), block_size, 0, stream>>>(grid_, counts_.data(), entries_.data());
  check_cuda(cudaGetLastError(), "failed to launch the CUDA cell-sort kernel");
}

}  // namespace microsimulator::cuda

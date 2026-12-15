#include <cuda_runtime.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <cub/device/device_scan.cuh>
#include <limits>
#include <memory>
#include <span>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "core/cell_contact_plan.hpp"
#include "core/deposition_plan.hpp"
#include "core/drift_probe.hpp"
#include "core/external_contact_plan.hpp"
#include "core/flow_drift_plan.hpp"
#include "cuda_buffer.cuh"
#include "cuda_cell_kernels.cuh"
#include "cuda_drift_probe.hpp"
#include "cuda_packed_inputs.cuh"
#include "device_types.cuh"
#include "kernels/cell_contacts.cuh"
#include "kernels/contributors.cuh"
#include "kernels/external_contacts.cuh"
#include "kernels/flow_drift.cuh"

namespace microsimulator::cuda {
namespace {

namespace kernels = microsimulator::cuda::device;

void check_cuda(cudaError_t result, const char* operation) {
  if (result != cudaSuccess) {
    throw std::runtime_error(std::string(operation) + ": " + cudaGetErrorString(result));
  }
}

// The same bytes as a host-side shared structure, in its CUDA spelling.
template <typename Device, typename Host>
[[nodiscard]] Device as_device(const Host& value) {
  static_assert(sizeof(Device) == sizeof(Host));
  Device result;
  std::memcpy(&result, &value, sizeof(result));
  return result;
}

// A device array of at least one element.
template <typename T>
class DeviceArray {
 public:
  DeviceArray() = default;
  DeviceArray(std::size_t count, const char* description) {
    resize(count, description);
  }
  void resize(std::size_t count, const char* description) {
    storage_.reserve(std::max<std::size_t>(count, 1), description);
    count_ = count;
  }
  T* data() noexcept {
    return storage_.data();
  }
  template <typename Host>
  void upload(const std::vector<Host>& values, cudaStream_t stream, const char* operation) {
    static_assert(sizeof(Host) == sizeof(T));
    check_cuda(cudaMemcpyAsync(data(), values.data(), values.size() * sizeof(T),
                               cudaMemcpyHostToDevice, stream),
               operation);
  }

  void zero(cudaStream_t stream, const char* operation) {
    check_cuda(cudaMemsetAsync(data(), 0, count_ * sizeof(T), stream), operation);
  }

  template <typename Host>
  [[nodiscard]] std::vector<Host> download(std::size_t count, cudaStream_t stream,
                                           const char* operation) {
    static_assert(sizeof(Host) == sizeof(T));
    std::vector<Host> result(count);
    check_cuda(
        cudaMemcpyAsync(result.data(), data(), count * sizeof(T), cudaMemcpyDeviceToHost, stream),
        operation);
    check_cuda(cudaStreamSynchronize(stream), operation);
    return result;
  }

 private:
  CudaBuffer<T> storage_;
  std::size_t count_{0};
};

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

// The conserved biomass of a cell whose center holds its length in w.
__device__ float cell_biomass(float4 center, float radius) {
  return shared::pi * radius * radius * (center.w + 2.0f * radius);
}

// The box of sites that the tent of a cell centered at `center` reaches; a
// cell outside the sites' extent has an empty box.
__device__ kernels::DepositBox cell_box(const kernels::DepositGrid& grid, float4 center) {
  const float centers[3] = {center.x, center.y, center.z};
  const float origins[3] = {grid.origin.x, grid.origin.y, grid.origin.z};
  const float spacings[3] = {grid.spacing.x, grid.spacing.y, grid.spacing.z};
  const unsigned int counts[3] = {grid.shape.x, grid.shape.y, grid.shape.z};
  const unsigned int largest[3] = {grid.box.x, grid.box.y, grid.box.z};
  const float radius = grid.origin.w;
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
      const int low =
          max(0, int(floorf((centers[axis] - radius - origins[axis]) / spacings[axis] + 0.5f)));
      int high = int(ceilf((centers[axis] + radius - origins[axis]) / spacings[axis] + 0.5f));
      high = min(high, max(low, int(counts[axis])));
      high = max(high, low);
      lower[axis] = unsigned(low);
      extent[axis] = min(unsigned(high - low), largest[axis]);
    }
  }
  kernels::DepositBox box;
  box.lower = make_uint4(lower[0], lower[1], lower[2], inside ? 1u : 0u);
  box.extent = make_uint4(extent[0], extent[1], extent[2], extent[0] * extent[1] * extent[2]);
  return box;
}

// The flat index of the box site at `local`, which counts x-major and
// z-minor through the box as the grid counts its sites.
__device__ unsigned int box_site(const kernels::DepositGrid& grid, const kernels::DepositBox& box,
                                 unsigned int local) {
  const unsigned int iz = local % box.extent.z;
  const unsigned int iy = (local / box.extent.z) % box.extent.y;
  const unsigned int ix = local / (box.extent.y * box.extent.z);
  return ((box.lower.x + ix) * grid.shape.y + box.lower.y + iy) * grid.shape.z + box.lower.z + iz;
}

// The box and weights of one cell, which sum to one. Where the grid has
// obstacles, only the face-connected fluid region holding the strongest
// weight carries weight: corner contact is not fluid, and biomass does not
// reach through a wall. Status is one when no fluid site carries weight.
__global__ void deposit_weights(kernels::DepositGrid grid, const float4* centers,
                                const unsigned char* solid, kernels::DepositBox* boxes,
                                float* weights, unsigned int* status) {
  const auto cell = element_index();
  if (cell >= grid.cell_count) {
    return;
  }
  const float4 center = centers[cell];
  const auto box = cell_box(grid, center);
  boxes[cell] = box;
  status[cell] = 0;
  if (box.lower.w == 0) {
    return;
  }
  float* block = weights + cell * grid.box.w;
  const unsigned int ex = box.extent.x;
  const unsigned int ey = box.extent.y;
  const unsigned int ez = box.extent.z;
  const float radius = grid.origin.w;
  float strongest = 0.0f;
  unsigned int seed = 0;
  for (unsigned int ix = 0; ix < ex; ++ix) {
    const float wx = axis_weight(box.lower.x + ix, grid.origin.x, grid.spacing.x, center.x, radius);
    for (unsigned int iy = 0; iy < ey; ++iy) {
      const float wxy =
          wx * axis_weight(box.lower.y + iy, grid.origin.y, grid.spacing.y, center.y, radius);
      for (unsigned int iz = 0; iz < ez; ++iz) {
        const unsigned int local = (ix * ey + iy) * ez + iz;
        float weight =
            wxy * axis_weight(box.lower.z + iz, grid.origin.z, grid.spacing.z, center.z, radius);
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
    status[cell] = 1;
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
    block[local] /= total;
  }
}

// Each cell's reading of the sampled fields: the mean of each under the
// weights the cell deposits with. `samples` holds each field's values over
// the sites in turn, and `sampled` each field's readings over the cells.
__global__ void deposit_gather(kernels::DepositGrid grid, const kernels::DepositBox* boxes,
                               const float* weights, const float* samples, float* sampled) {
  const auto cell = element_index();
  if (cell >= grid.cell_count) {
    return;
  }
  const auto box = boxes[cell];
  const float* block = weights + cell * grid.box.w;
  for (unsigned int sample = 0; sample < grid.sample_count; ++sample) {
    float sum = 0.0f;
    for (unsigned int local = 0; local < box.extent.w; ++local) {
      if (block[local] > 0.0f) {
        sum += block[local] * samples[sample * grid.shape.w + box_site(grid, box, local)];
      }
    }
    sampled[sample * grid.cell_count + cell] = sum;
  }
}

// Counts each cell once at every site where it carries weight.
__global__ void deposit_count(kernels::DepositGrid grid, const kernels::DepositBox* boxes,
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
__global__ void deposit_fill(kernels::DepositGrid grid, const kernels::DepositBox* boxes,
                             const float* weights, const unsigned int* ends, unsigned int* cursors,
                             unsigned int* entries) {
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

// The weight that `cell` carries at the site at grid coordinates (x, y, z),
// which its box contains.
__device__ float site_weight(const kernels::DepositGrid& grid, const kernels::DepositBox* boxes,
                             const float* weights, unsigned int cell, unsigned int x,
                             unsigned int y, unsigned int z) {
  const auto box = boxes[cell];
  const unsigned int local =
      ((x - box.lower.x) * box.extent.y + (y - box.lower.y)) * box.extent.z + (z - box.lower.z);
  return weights[cell * grid.box.w + local];
}

// Each site's biomass per unit volume, and for each channel the channel's
// per-cell value times biomass per unit volume, over the site's cells in
// ascending order. Heapsort keeps a site that many cells reach at
// O(n log n) without scratch storage.
__global__ void deposit_sites(kernels::DepositGrid grid, const unsigned int* ends,
                              unsigned int* entries, const kernels::DepositBox* boxes,
                              const float* weights, const float4* centers, const float* radii,
                              const float* channels, float* density, float* channel_density) {
  const auto site = element_index();
  if (site >= grid.shape.w) {
    return;
  }
  const unsigned int first = site == 0 ? 0 : ends[site - 1];
  const unsigned int count = ends[site] - first;
  unsigned int* list = entries + first;
  if (count > 1 && count <= run_size) {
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
  const unsigned int z = site % grid.shape.z;
  const unsigned int y = (site / grid.shape.z) % grid.shape.y;
  const unsigned int x = site / (grid.shape.y * grid.shape.z);
  float mass = 0.0f;
  for (unsigned int entry = 0; entry < count; ++entry) {
    const unsigned int cell = list[entry];
    mass +=
        cell_biomass(centers[cell], radii[cell]) * site_weight(grid, boxes, weights, cell, x, y, z);
  }
  density[site] = mass / grid.spacing.w;
  for (unsigned int channel = 0; channel < grid.channel_count; ++channel) {
    float amount = 0.0f;
    for (unsigned int entry = 0; entry < count; ++entry) {
      const unsigned int cell = list[entry];
      const float deposited = cell_biomass(centers[cell], radii[cell]) *
                              site_weight(grid, boxes, weights, cell, x, y, z);
      amount += channels[channel * grid.cell_count + cell] * deposited;
    }
    channel_density[channel * grid.shape.w + site] = amount / grid.spacing.w;
  }
}

__device__ unsigned nearest_site(float position, float origin, float spacing, unsigned count) {
  const float index = roundf((position - origin) / spacing);
  return static_cast<unsigned>(fminf(fmaxf(index, 0.0F), static_cast<float>(count - 1)));
}

// Gather in deposit_gather order, rounding each face mean as site_velocity does.
__global__ void sample_environment(kernels::DepositGrid grid, const kernels::DepositBox* boxes,
                                   const float* weights, const float4* centers,
                                   const float* fractions, EnvironmentBuffers env,
                                   const unsigned* status) {
  const unsigned cell = element_index();
  if (cell >= grid.cell_count) return;
  if (status[cell]) {
    atomicOr(env.error, EnvironmentBuffers::no_support);
    env.velocity[cell] = {};
    env.crowding[cell] = 0.0F;
    return;
  }
  const auto box = boxes[cell];
  const auto ny = grid.shape.y, nz = grid.shape.z;
  float4 velocity{};
  for (unsigned local = 0; local < box.extent.w; ++local) {
    const float weight = weights[cell * grid.box.w + local];
    if (!(weight > 0)) continue;
    const auto site = box_site(grid, box, local);
    const size_t x = site;
    const size_t y = x + (site / (ny * nz)) * static_cast<size_t>(nz);
    const size_t z = x + site / nz;
    velocity.x += weight * (0.5F * (env.x_faces[x] + env.x_faces[x + ny * nz]));
    velocity.y += weight * (0.5F * (env.y_faces[y] + env.y_faces[y + nz]));
    velocity.z += weight * (0.5F * (env.z_faces[z] + env.z_faces[z + 1]));
  }
  env.velocity[cell] = velocity;
  float crowding = 0.0F;
  if (env.hindrance != 0.0F) {
    const auto p = centers[cell];
    const auto i = nearest_site(p.x, grid.origin.x, grid.spacing.x, grid.shape.x);
    const auto j = nearest_site(p.y, grid.origin.y, grid.spacing.y, ny);
    const auto k = nearest_site(p.z, grid.origin.z, grid.spacing.z, nz);
    const float value = fractions[(i * ny + j) * nz + k];
    const float fraction = env.max_fraction < value ? env.max_fraction : value;
    const float open = 1.0F - fraction;
    crowding = env.hindrance * fraction / (open * open * open);
    if (!isfinite(crowding) || crowding < 0.0F) {
      atomicOr(env.error, EnvironmentBuffers::invalid_crowding);
      crowding = 0.0F;
    }
  }
  env.crowding[cell] = crowding;
}

__global__ void cell_bounds_kernel(kernels::CellContactData data, const float4* centers,
                                   const float4* axes, float4* lower, float4* upper) {
  const auto cell = element_index();
  if (cell < data.cell_count) {
    kernels::cell_bounds(cell, data, centers, axes, lower, upper);
  }
}

__global__ void cell_width_leaf_kernel(unsigned int count, const float4* lower, const float4* upper,
                                       float4* output) {
  const auto index = element_index();
  if (index < (count + 1) / 2) {
    kernels::cell_width_leaf(index, count, lower, upper, output);
  }
}

__global__ void cell_width_pair_kernel(unsigned int count, const float4* input, float4* output) {
  const auto index = element_index();
  if (index < (count + 1) / 2) {
    kernels::cell_width_pair(index, count, input, output);
  }
}

__global__ void cell_grid_place_kernel(kernels::CellContactData data, const float4* lower,
                                       const float4* upper, const float4* widest,
                                       uint4* coordinates, unsigned int* bucket_counts) {
  const auto cell = element_index();
  if (cell < data.cell_count) {
    kernels::cell_grid_place(cell, data, lower, upper, widest, coordinates, bucket_counts);
  }
}

__global__ void cell_grid_fill_kernel(kernels::CellContactData data, const uint4* coordinates,
                                      const unsigned int* bucket_ends, unsigned int* bucket_cursors,
                                      unsigned int* members) {
  const auto cell = element_index();
  if (cell < data.cell_count) {
    kernels::cell_grid_fill(cell, coordinates, bucket_ends, bucket_cursors, members);
  }
}

__global__ void cell_candidate_count_kernel(kernels::CellContactData data,
                                            const unsigned long long* ids, const float4* lower,
                                            const float4* upper, const uint4* coordinates,
                                            const unsigned int* bucket_ends,
                                            const unsigned int* members, uint2* candidates,
                                            unsigned int* counts) {
  const auto cell = element_index();
  if (cell < data.cell_count) {
    counts[cell] = kernels::cell_candidate_count(cell, data, ids, lower, upper, coordinates,
                                                 bucket_ends, members, candidates);
  }
}

__global__ void cell_candidate_fill_kernel(kernels::CellContactData data,
                                           const unsigned long long* ids, const float4* lower,
                                           const float4* upper, const uint4* coordinates,
                                           const unsigned int* bucket_ends,
                                           const unsigned int* members, const unsigned int* ends,
                                           uint2* candidates) {
  const auto cell = element_index();
  if (cell < data.cell_count) {
    kernels::cell_candidate_fill(cell, data, ids, lower, upper, coordinates, bucket_ends, members,
                                 ends, candidates);
  }
}

__global__ void cell_pair_count_kernel(kernels::CellContactData data, unsigned int total,
                                       const float4* centers, const float4* axes,
                                       const uint2* candidates, unsigned int* counts) {
  const auto candidate = element_index();
  if (candidate < total) {
    counts[candidate] = kernels::cell_pair_count(candidate, total, data, centers, axes, candidates);
  }
}

__global__ void cell_pair_fill_kernel(kernels::CellContactData data, unsigned int total,
                                      const float4* centers, const float4* axes,
                                      const uint2* candidates, const unsigned int* ends,
                                      kernels::CellContactRecord* records) {
  const auto candidate = element_index();
  if (candidate < total) {
    kernels::cell_pair_fill(candidate, total, data, centers, axes, candidates, ends, records);
  }
}

__global__ void external_count(kernels::ExternalContactData data, const float4* centers,
                               const float4* axes, const kernels::ExternalConstraint* constraints,
                               unsigned int* counts) {
  const auto pair = element_index();
  if (pair < data.cell_count * data.constraint_count) {
    counts[pair] = kernels::external_pair_count(pair, data, centers, axes, constraints);
  }
}

__global__ void external_fill(kernels::ExternalContactData data, const float4* centers,
                              const float4* axes, const kernels::ExternalConstraint* constraints,
                              const unsigned int* ends, kernels::ExternalContactRecord* records) {
  const auto pair = element_index();
  if (pair < data.cell_count * data.constraint_count) {
    kernels::external_pair_fill(pair, data, centers, axes, constraints, ends, records);
  }
}

__global__ void drift_rates(kernels::FlowDriftData data, const float4* centers, const float4* axes,
                            const unsigned char* fixed_cells, const unsigned char* solid,
                            const float* x_faces, const float* y_faces, const float* z_faces,
                            float* rates, unsigned int* status) {
  const auto cell = element_index();
  if (cell < data.cell_count) {
    status[cell] = kernels::flow_drift_rates_cell(cell, data, centers, axes, fixed_cells, solid,
                                                  x_faces, y_faces, z_faces, rates);
  }
}

__global__ void drift_advance(kernels::FlowDriftData data, const float4* centers,
                              const float4* axes, const unsigned char* fixed_cells,
                              const unsigned char* solid, const float* x_faces,
                              const float* y_faces, const float* z_faces, float4* moved_centers,
                              float4* moved_axes, unsigned int* status) {
  const auto cell = element_index();
  if (cell < data.cell_count) {
    status[cell] =
        kernels::flow_drift_advance_cell(cell, data, centers, axes, fixed_cells, solid, x_faces,
                                         y_faces, z_faces, moved_centers, moved_axes);
  }
}

void check_launch(const char* operation) {
  check_cuda(cudaGetLastError(), operation);
}

// Replaces the `count` values at `values` with their inclusive prefix sum
// and returns `values`.
unsigned int* encode_scan(DeviceArray<unsigned char>& storage, unsigned int* values,
                          std::uint32_t count, cudaStream_t stream) {
  if (count == 0) {
    return values;
  }
  std::size_t bytes = 0;
  check_cuda(cub::DeviceScan::InclusiveSum(nullptr, bytes, values, values, count, stream),
             "failed to size a CUDA scan");
  storage.resize(bytes, "failed to allocate CUDA scan storage");
  check_cuda(cub::DeviceScan::InclusiveSum(storage.data(), bytes, values, values, count, stream),
             "failed to run a CUDA scan");

  return values;
}

[[nodiscard]] std::uint32_t last_value(const unsigned int* ends, std::uint32_t count,
                                       cudaStream_t stream) {
  unsigned int total = 0;
  check_cuda(
      cudaMemcpyAsync(&total, ends + (count - 1), sizeof(total), cudaMemcpyDeviceToHost, stream),
      "failed to download a CUDA scan total");
  check_cuda(cudaStreamSynchronize(stream), "failed to download a CUDA scan total");
  return total;
}

}  // namespace

namespace {
// A drift's cells, and its grid's obstacles and velocity field, on the device.
struct DriftInputs {
  void prepare(const detail::FlowDriftPlan& plan, cudaStream_t stream) {
    centers.resize(plan.centers.size(), "failed to allocate CUDA drift centers");
    axes.resize(plan.axes.size(), "failed to allocate CUDA drift axes");
    fixed.resize(plan.fixed.size(), "failed to allocate CUDA drift fixed flags");
    solid.resize(plan.solid.size(), "failed to allocate CUDA drift obstacles");
    x_faces.resize(plan.field->x_faces.size(), "failed to allocate CUDA drift x faces");
    y_faces.resize(plan.field->y_faces.size(), "failed to allocate CUDA drift y faces");
    z_faces.resize(plan.field->z_faces.size(), "failed to allocate CUDA drift z faces");
    status.resize(plan.centers.size(), "failed to allocate CUDA drift status");
    centers.upload(plan.centers, stream, "failed to upload CUDA drift centers");
    axes.upload(plan.axes, stream, "failed to upload CUDA drift axes");
    fixed.upload(plan.fixed, stream, "failed to upload CUDA drift fixed flags");
    solid.upload(plan.solid, stream, "failed to upload CUDA drift obstacles");
    x_faces.upload(plan.field->x_faces, stream, "failed to upload CUDA drift x faces");
    y_faces.upload(plan.field->y_faces, stream, "failed to upload CUDA drift y faces");
    z_faces.upload(plan.field->z_faces, stream, "failed to upload CUDA drift z faces");
    status.zero(stream, "failed to clear CUDA drift status");
  }

  DeviceArray<float4> centers;
  DeviceArray<float4> axes;
  DeviceArray<unsigned char> fixed;
  DeviceArray<unsigned char> solid;
  DeviceArray<float> x_faces;
  DeviceArray<float> y_faces;
  DeviceArray<float> z_faces;
  DeviceArray<unsigned int> status;
};

}  // namespace
struct CellKernelState::Impl {
  DriftInputs inputs;
  DeviceArray<unsigned char> scan;
  struct ContactsState {
    DeviceArray<float4> centers;
    DeviceArray<float4> axes;
    DeviceArray<unsigned long long> ids;
    DeviceArray<float4> lower;
    DeviceArray<float4> upper;
    DeviceArray<float4> width_a;
    DeviceArray<float4> width_b;
    DeviceArray<uint4> coordinates;
    DeviceArray<unsigned int> bucket_counts;
    DeviceArray<unsigned int> bucket_cursors;
    DeviceArray<unsigned int> members;
    DeviceArray<unsigned int> candidate_counts;
    DeviceArray<uint2> unused;
    DeviceArray<uint2> candidates;
    DeviceArray<unsigned int> pair_counts;
    DeviceArray<kernels::CellContactRecord> records;
  } contacts;
  struct DepositState {
    PackedInputs inputs;
    CudaBuffer<std::uint32_t> output;
    std::vector<std::uint32_t> readback;
    DeviceArray<kernels::DepositBox> boxes;
    DeviceArray<float> weights;
    DeviceArray<unsigned int> counts;
    DeviceArray<unsigned int> cursors;
    DeviceArray<unsigned int> entries, merge;
  } deposit;
  struct ExternalState {
    DeviceArray<float4> centers;
    DeviceArray<float4> axes;
    DeviceArray<kernels::ExternalConstraint> packed;
    DeviceArray<unsigned int> counts;
    DeviceArray<kernels::ExternalContactRecord> records;
  } external;
  struct RatesState {
    DeviceArray<float> rates;
  } rates;
  struct MovesState {
    DeviceArray<float4> moved_centers;
    DeviceArray<float4> moved_axes;
  } moves;
};
CellKernelState::CellKernelState() : impl_(std::make_unique<Impl>()) {
}
CellKernelState::~CellKernelState() = default;

ContactGraph cell_contacts(CellKernelState& storage, const WorldState& state,
                           const ContactParameters& parameters, cudaStream_t stream) {
  auto plan = detail::plan_cell_contacts(state, parameters);
  const auto cells = plan.data.cell_count;
  if (cells < 2) {
    return detail::finish_cell_contacts(plan, {});
  }
  const auto buckets = plan.data.bucket_count;
  auto& centers = storage.impl().contacts.centers;
  centers.resize(cells, "failed to allocate CUDA cell centers");
  auto& axes = storage.impl().contacts.axes;
  axes.resize(cells, "failed to allocate CUDA cell axes");
  auto& ids = storage.impl().contacts.ids;
  ids.resize(cells, "failed to allocate CUDA cell ids");
  auto& lower = storage.impl().contacts.lower;
  lower.resize(cells, "failed to allocate CUDA cell boxes");
  auto& upper = storage.impl().contacts.upper;
  upper.resize(cells, "failed to allocate CUDA cell boxes");
  auto& width_a = storage.impl().contacts.width_a;
  width_a.resize(cells, "failed to allocate CUDA box widths");
  auto& width_b = storage.impl().contacts.width_b;
  width_b.resize(cells, "failed to allocate CUDA box widths");
  auto& coordinates = storage.impl().contacts.coordinates;
  coordinates.resize(cells, "failed to allocate CUDA grid boxes");
  auto& bucket_counts = storage.impl().contacts.bucket_counts;
  bucket_counts.resize(buckets, "failed to allocate CUDA bucket counts");
  auto& bucket_cursors = storage.impl().contacts.bucket_cursors;
  bucket_cursors.resize(buckets, "failed to allocate CUDA bucket cursors");
  auto& members = storage.impl().contacts.members;
  members.resize(cells, "failed to allocate CUDA grid members");
  auto& candidate_counts = storage.impl().contacts.candidate_counts;
  candidate_counts.resize(cells, "failed to allocate CUDA candidate counts");
  centers.upload(plan.centers, stream, "failed to upload CUDA cell centers");
  axes.upload(plan.axes, stream, "failed to upload CUDA cell axes");
  ids.upload(plan.ids, stream, "failed to upload CUDA cell ids");
  bucket_counts.zero(stream, "failed to clear CUDA bucket counts");
  bucket_cursors.zero(stream, "failed to clear CUDA bucket cursors");

  auto data = as_device<kernels::CellContactData>(plan.data);
  cell_bounds_kernel<<<blocks(cells), block_size, 0, stream>>>(data, centers.data(), axes.data(),
                                                               lower.data(), upper.data());
  check_launch("failed to launch the CUDA cell-bounds kernel");
  auto width_count = cells;
  cell_width_leaf_kernel<<<blocks((width_count + 1) / 2), block_size, 0, stream>>>(
      width_count, lower.data(), upper.data(), width_a.data());
  check_launch("failed to launch the CUDA box-width kernel");
  width_count = (width_count + 1) / 2;
  float4* widest = width_a.data();
  float4* spare = width_b.data();
  while (width_count > 1) {
    cell_width_pair_kernel<<<blocks((width_count + 1) / 2), block_size, 0, stream>>>(width_count,
                                                                                     widest, spare);
    check_launch("failed to launch the CUDA box-width kernel");
    width_count = (width_count + 1) / 2;
    std::swap(widest, spare);
  }
  cell_grid_place_kernel<<<blocks(cells), block_size, 0, stream>>>(
      data, lower.data(), upper.data(), widest, coordinates.data(), bucket_counts.data());
  check_launch("failed to launch the CUDA grid-place kernel");
  const auto* bucket_ends = encode_scan(storage.impl().scan, bucket_counts.data(), buckets, stream);
  cell_grid_fill_kernel<<<blocks(cells), block_size, 0, stream>>>(
      data, coordinates.data(), bucket_ends, bucket_cursors.data(), members.data());
  check_launch("failed to launch the CUDA grid-fill kernel");

  auto& unused = storage.impl().contacts.unused;
  unused.resize(1, "failed to allocate CUDA candidates");
  cell_candidate_count_kernel<<<blocks(cells), block_size, 0, stream>>>(
      data, ids.data(), lower.data(), upper.data(), coordinates.data(), bucket_ends, members.data(),
      unused.data(), candidate_counts.data());
  check_launch("failed to launch the CUDA candidate-count kernel");
  const auto* candidate_ends =
      encode_scan(storage.impl().scan, candidate_counts.data(), cells, stream);
  const auto candidate_total = last_value(candidate_ends, cells, stream);
  if (candidate_total == 0) {
    return detail::finish_cell_contacts(plan, {});
  }
  plan.data.candidate_capacity = candidate_total;
  data = as_device<kernels::CellContactData>(plan.data);
  auto& candidates = storage.impl().contacts.candidates;
  candidates.resize(candidate_total, "failed to allocate CUDA candidates");
  cell_candidate_fill_kernel<<<blocks(cells), block_size, 0, stream>>>(
      data, ids.data(), lower.data(), upper.data(), coordinates.data(), bucket_ends, members.data(),
      candidate_ends, candidates.data());
  check_launch("failed to launch the CUDA candidate-fill kernel");

  auto& pair_counts = storage.impl().contacts.pair_counts;
  pair_counts.resize(candidate_total, "failed to allocate CUDA contact counts");
  cell_pair_count_kernel<<<blocks(candidate_total), block_size, 0, stream>>>(
      data, candidate_total, centers.data(), axes.data(), candidates.data(), pair_counts.data());
  check_launch("failed to launch the CUDA cell-pair-count kernel");
  const auto* contact_ends =
      encode_scan(storage.impl().scan, pair_counts.data(), candidate_total, stream);
  const auto contact_total = last_value(contact_ends, candidate_total, stream);
  plan.data.contact_capacity = contact_total;
  data = as_device<kernels::CellContactData>(plan.data);
  auto& records = storage.impl().contacts.records;
  records.resize(contact_total, "failed to allocate CUDA cell contacts");
  cell_pair_fill_kernel<<<blocks(candidate_total), block_size, 0, stream>>>(
      data, candidate_total, centers.data(), axes.data(), candidates.data(), contact_ends,
      records.data());
  check_launch("failed to launch the CUDA cell-pair-fill kernel");
  const auto host_records = records.download<microsimulator::device::CellContactRecord>(
      contact_total, stream, "failed to download CUDA cell contacts");
  return detail::finish_cell_contacts(plan, host_records);
}

BiomassDeposit deposit_biomass(CellKernelState& storage, const SignalGridSpec& spec,
                               const DepositCells& cells,
                               const BiomassDepositParameters& parameters, cudaStream_t stream,
                               const EnvironmentBuffers* environment, DepositTarget* target) {
  const auto plan = detail::plan_deposit(spec, cells, parameters);
  const auto grid = as_device<kernels::DepositGrid>(plan.grid);
  const auto cell_count = plan.cell_count();
  const auto site_count = plan.site_count();
  const auto channel_values = static_cast<std::size_t>(grid.channel_count) * site_count;
  const auto sampled_values = static_cast<std::size_t>(grid.sample_count) * cell_count;

  const DrainOnFailure drain{stream};
  const auto [centers, radii, channels, samples, solid] =
      storage.impl().deposit.inputs.upload<float4, float, float, float, unsigned char>(
          stream, plan.centers, plan.radii, plan.channels, plan.samples, plan.solid);
  // Status, density, channels and gathered samples share a single readback.
  // All four arrays contain 32-bit words. Check status before publishing any floats.
  static_assert(sizeof(float) == sizeof(std::uint32_t));
  auto& deposit = storage.impl().deposit;
  const auto base = static_cast<std::size_t>(cell_count) + site_count;
  if (channel_values > SIZE_MAX - base || sampled_values > SIZE_MAX - base - channel_values)
    throw std::overflow_error("CUDA deposition output size overflow");
  const auto words = base + (target ? 0 : channel_values) + sampled_values;
  deposit.output.reserve(words, "deposit output");
  if (!environment && !target) deposit.readback.resize(words);
  auto* status = deposit.output.data();
  auto* density = reinterpret_cast<float*>(status + cell_count);
  auto* channel_density = target ? target->channels : density + site_count;
  auto* sampled = density + site_count + (target ? 0 : channel_values);
  auto& boxes = storage.impl().deposit.boxes;
  boxes.resize(plan.centers.size(), "failed to allocate CUDA deposit boxes");
  auto& weights = storage.impl().deposit.weights;
  weights.resize(plan.weight_count(), "failed to allocate CUDA deposit weights");
  auto& counts = storage.impl().deposit.counts;
  counts.resize(site_count, "failed to allocate CUDA deposit counts");
  auto& cursors = storage.impl().deposit.cursors;
  cursors.resize(site_count, "failed to allocate CUDA deposit cursors");
  // Each cell enters at most every site of its box.
  auto& entries = storage.impl().deposit.entries;
  entries.resize(plan.weight_count(), "failed to allocate CUDA deposit entries");
  check_cuda(cudaMemsetAsync(status, 0, cell_count * sizeof(*status), stream),
             "failed to clear CUDA deposit status");
  counts.zero(stream, "failed to clear CUDA deposit counts");
  cursors.zero(stream, "failed to clear CUDA deposit cursors");

  if (cell_count > 0) {
    deposit_weights<<<blocks(cell_count), block_size, 0, stream>>>(
        grid, centers, solid, boxes.data(), weights.data(), status);
    check_launch("failed to launch the CUDA deposit-weights kernel");
    if (sampled_values != 0) {
      deposit_gather<<<blocks(cell_count), block_size, 0, stream>>>(
          grid, boxes.data(), weights.data(), samples, sampled);
      check_launch("failed to launch the CUDA deposit-gather kernel");
    }
    deposit_count<<<blocks(cell_count), block_size, 0, stream>>>(grid, boxes.data(), weights.data(),
                                                                 counts.data());
    check_launch("failed to launch the CUDA deposit-count kernel");
  }
  unsigned int* ends = encode_scan(storage.impl().scan, counts.data(), site_count, stream);
  if (cell_count > 0) {
    deposit_fill<<<blocks(cell_count), block_size, 0, stream>>>(
        grid, boxes.data(), weights.data(), ends, cursors.data(), entries.data());
    check_launch("failed to launch the CUDA deposit-fill kernel");
  }
  if (cell_count > run_size) {
    auto& merge = storage.impl().deposit.merge;
    merge.resize(plan.weight_count(), "CUDA deposit merge");
    sort_long_lists<<<std::min<unsigned>(site_count, 256), run_size, 0, stream>>>(
        ends, site_count, entries.data(), merge.data());
    check_launch("failed to sort CUDA deposit contributors");
  }
  deposit_sites<<<blocks(site_count), block_size, 0, stream>>>(
      grid, ends, entries.data(), boxes.data(), weights.data(), centers, radii, channels, density,
      channel_density);
  check_launch("failed to launch the CUDA deposit-sites kernel");

  if (target) {
    target->status = status;
    return {};
  }
  if (environment) {
    sample_environment<<<blocks(cell_count), block_size, 0, stream>>>(
        grid, boxes.data(), weights.data(), centers, channel_density, *environment, status);
    check_launch("failed to sample the CUDA contact environment");
    // The contact bounds read on this stream completes the packed upload.
    return {};
  }
  check_cuda(cudaMemcpyAsync(deposit.readback.data(), status, words * sizeof(*status),
                             cudaMemcpyDeviceToHost, stream),
             "failed to read CUDA deposition");
  check_cuda(cudaStreamSynchronize(stream), "CUDA deposition failed");
  const auto* data = deposit.readback.data();
  detail::check_deposit_status({data, cell_count});
  BiomassDeposit result;
  result.channel_count = grid.channel_count;
  auto unpack = [&](std::vector<float>& out, std::size_t offset, std::size_t count) {
    out.resize(count);
    if (count) std::memcpy(out.data(), data + offset, count * sizeof(float));
  };
  unpack(result.density, cell_count, site_count);
  unpack(result.channels, base, channel_values);
  unpack(result.sampled, base + channel_values, sampled_values);
  return result;
}

ExternalContactGraph external_contacts(CellKernelState& storage, const WorldState& state,
                                       const ConstraintSet& constraints,
                                       const ConstraintContactParameters& parameters,
                                       bool every_face, cudaStream_t stream) {
  const auto plan = detail::plan_external_contacts(state, constraints, parameters, every_face);
  const auto pairs = plan.pair_count();
  if (pairs == 0) {
    return ExternalContactGraph(plan.data.cell_count, {});
  }
  const auto data = as_device<kernels::ExternalContactData>(plan.data);
  const auto pair_count = static_cast<std::uint32_t>(pairs);
  auto& centers = storage.impl().external.centers;
  centers.resize(plan.centers.size(), "failed to allocate CUDA contact centers");
  auto& axes = storage.impl().external.axes;
  axes.resize(plan.axes.size(), "failed to allocate CUDA contact axes");
  auto& packed = storage.impl().external.packed;
  packed.resize(plan.constraints.size(), "failed to allocate CUDA constraints");
  auto& counts = storage.impl().external.counts;
  counts.resize(pairs, "failed to allocate CUDA contact counts");
  // A pair makes at most shared::external_pair_capacity contacts.
  auto& records = storage.impl().external.records;
  records.resize(pairs * 12, "failed to allocate CUDA contact records");
  centers.upload(plan.centers, stream, "failed to upload CUDA contact centers");
  axes.upload(plan.axes, stream, "failed to upload CUDA contact axes");
  packed.upload(plan.constraints, stream, "failed to upload CUDA constraints");
  external_count<<<blocks(pair_count), block_size, 0, stream>>>(data, centers.data(), axes.data(),
                                                                packed.data(), counts.data());
  check_launch("failed to launch the CUDA external-count kernel");
  unsigned int* ends = encode_scan(storage.impl().scan, counts.data(), pair_count, stream);
  external_fill<<<blocks(pair_count), block_size, 0, stream>>>(data, centers.data(), axes.data(),
                                                               packed.data(), ends, records.data());
  check_launch("failed to launch the CUDA external-fill kernel");
  unsigned int total = 0;
  check_cuda(cudaMemcpyAsync(&total, ends + (pair_count - 1), sizeof(total), cudaMemcpyDeviceToHost,
                             stream),
             "failed to download the CUDA contact count");
  const auto host_records = records.download<microsimulator::device::ExternalContactRecord>(
      total, stream, "failed to download CUDA contact records");
  return detail::finish_external_contacts(plan, host_records);
}

std::vector<std::array<float, 6>> flow_drift_rates(CellKernelState& storage,
                                                   const WorldState& state, const SignalGrid& grid,
                                                   float dt, cudaStream_t stream) {
  const auto plan = detail::plan_flow_drift(state, grid, dt, 0.0F);
  const auto cells = plan.data.cell_count;
  const auto data = as_device<kernels::FlowDriftData>(plan.data);
  auto& inputs = storage.impl().inputs;
  inputs.prepare(plan, stream);
  auto& rates = storage.impl().rates.rates;
  rates.resize(6 * plan.centers.size(), "failed to allocate CUDA drift rates");
  if (cells > 0) {
    drift_rates<<<blocks(cells), block_size, 0, stream>>>(
        data, inputs.centers.data(), inputs.axes.data(), inputs.fixed.data(), inputs.solid.data(),
        inputs.x_faces.data(), inputs.y_faces.data(), inputs.z_faces.data(), rates.data(),
        inputs.status.data());
    check_launch("failed to launch the CUDA drift-rates kernel");
  }
  detail::check_flow_drift_status(
      inputs.status.download<std::uint32_t>(cells, stream, "failed to download CUDA drift status"));
  const auto host_rates = rates.download<float>(6 * static_cast<std::size_t>(cells), stream,
                                                "failed to download CUDA drift rates");
  return detail::unpack_flow_drift_rates(host_rates, cells);
}

void advance_flow_drift(CellKernelState& storage, WorldState& state, const SignalGrid& grid,
                        float dt, const FlowDriftParameters& parameters, cudaStream_t stream) {
  const auto plan = detail::plan_flow_drift(state, grid, dt, parameters.max_rotation_radians);
  const auto cells = plan.data.cell_count;
  const auto data = as_device<kernels::FlowDriftData>(plan.data);
  auto& inputs = storage.impl().inputs;
  inputs.prepare(plan, stream);
  auto& moved_centers = storage.impl().moves.moved_centers;
  moved_centers.resize(plan.centers.size(), "failed to allocate CUDA drift centers");
  auto& moved_axes = storage.impl().moves.moved_axes;
  moved_axes.resize(plan.axes.size(), "failed to allocate CUDA drift axes");
  if (cells > 0) {
    drift_advance<<<blocks(cells), block_size, 0, stream>>>(
        data, inputs.centers.data(), inputs.axes.data(), inputs.fixed.data(), inputs.solid.data(),
        inputs.x_faces.data(), inputs.y_faces.data(), inputs.z_faces.data(), moved_centers.data(),
        moved_axes.data(), inputs.status.data());
    check_launch("failed to launch the CUDA drift-advance kernel");
  }
  detail::check_flow_drift_status(
      inputs.status.download<std::uint32_t>(cells, stream, "failed to download CUDA drift status"));
  const auto centers = moved_centers.download<microsimulator::device::float4>(
      cells, stream, "failed to download CUDA drift centers");
  const auto axes = moved_axes.download<microsimulator::device::float4>(
      cells, stream, "failed to download CUDA drift axes");
  detail::apply_flow_drift_moves(state, centers, axes);
}

detail::ProbeOutputs probe_drift_kernel(std::uint32_t device_index,
                                        const detail::KernelProbe& probe) {
  if (probe.kernel != "drift_rates") {
    throw detail::unknown_probe_kernel("CUDA", probe.kernel);
  }
  check_cuda(cudaSetDevice(static_cast<int>(device_index)), "failed to select the CUDA device");
  cudaStream_t stream = nullptr;
  check_cuda(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking),
             "failed to create a CUDA probe stream");
  const std::unique_ptr<CUstream_st, decltype(&cudaStreamDestroy)> owned(stream,
                                                                         &cudaStreamDestroy);
  SignalGridVelocityField field;
  const auto plan = detail::drift_probe_plan(probe, field);
  const auto cells = plan.data.cell_count;
  const auto data = as_device<kernels::FlowDriftData>(plan.data);
  DriftInputs inputs;
  inputs.prepare(plan, stream);
  DeviceArray<float> rates(6 * plan.centers.size(), "failed to allocate CUDA drift rates");
  if (cells > 0) {
    drift_rates<<<blocks(cells), block_size, 0, stream>>>(
        data, inputs.centers.data(), inputs.axes.data(), inputs.fixed.data(), inputs.solid.data(),
        inputs.x_faces.data(), inputs.y_faces.data(), inputs.z_faces.data(), rates.data(),
        inputs.status.data());
    check_launch("failed to launch the CUDA drift-rates probe");
  }
  detail::DriftRatesProbe outputs;
  outputs.status =
      inputs.status.download<std::uint32_t>(cells, stream, "failed to download CUDA drift status");
  outputs.rates = rates.download<float>(6 * static_cast<std::size_t>(cells), stream,
                                        "failed to download CUDA drift rates");
  return detail::drift_rates_outputs(outputs);
}

}  // namespace microsimulator::cuda

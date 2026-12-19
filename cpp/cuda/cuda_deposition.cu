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

#include "core/deposition_plan.hpp"
#include "cuda_buffer.cuh"
#include "cuda_deposition.cuh"
#include "cuda_packed_inputs.cuh"
#include "device_types.cuh"
#include "kernels/contributors.cuh"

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

}  // namespace

struct DepositionState::Impl {
  DeviceArray<unsigned char> scan;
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
};
DepositionState::DepositionState() : impl_(std::make_unique<Impl>()) {
}
DepositionState::~DepositionState() = default;

BiomassDeposit deposit_biomass(DepositionState& storage, const SignalGridSpec& spec,
                               const DepositCells& cells,
                               const BiomassDepositParameters& parameters, cudaStream_t stream) {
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
  const auto words = base + channel_values + sampled_values;
  deposit.output.reserve(words, "deposit output");
  deposit.readback.resize(words);
  auto* status = deposit.output.data();
  auto* density = reinterpret_cast<float*>(status + cell_count);
  auto* channel_density = density + site_count;
  auto* sampled = channel_density + channel_values;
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

}  // namespace microsimulator::cuda

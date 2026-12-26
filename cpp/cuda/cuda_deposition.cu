#include <cuda_runtime.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>

#include "core/deposition_plan.hpp"
#include "cuda_deposition.cuh"
#include "device_types.cuh"
#include "kernels/cell_weights.cuh"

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

// Each cell's reading of the sampled fields: the mean of each under the
// weights the cell deposits with. `samples` holds each field's values over
// the sites in turn, and `sampled` each field's readings over the cells.
__global__ void deposit_gather(CellWeightView view, unsigned int sample_count, const float* samples,
                               float* sampled) {
  const auto cell = element_index();
  if (cell >= view.grid.cell_count) {
    return;
  }
  for (unsigned int sample = 0; sample < sample_count; ++sample) {
    sampled[sample * view.grid.cell_count + cell] =
        cell_reading(view, samples + sample * view.grid.shape.w, cell);
  }
}

// Each site's biomass per unit volume, and for each channel the channel's
// per-cell value times biomass per unit volume, over the site's cells in
// ascending order.
__global__ void deposit_sites(CellWeightView view, unsigned int channel_count,
                              const unsigned int* ends, const unsigned int* entries,
                              const float* biomass, const float* channels, float* density,
                              float* channel_density) {
  const auto site = element_index();
  if (site >= view.grid.shape.w) {
    return;
  }
  const unsigned int first = site == 0 ? 0 : ends[site - 1];
  const unsigned int last = ends[site];
  const auto coordinates = site_coordinates(view.grid, site);
  float mass = 0.0f;
  for (unsigned int entry = first; entry < last; ++entry) {
    const unsigned int cell = entries[entry];
    mass += biomass[cell] * site_weight(view, cell, coordinates);
  }
  density[site] = mass / view.grid.spacing.w;
  for (unsigned int channel = 0; channel < channel_count; ++channel) {
    float amount = 0.0f;
    for (unsigned int entry = first; entry < last; ++entry) {
      const unsigned int cell = entries[entry];
      const float deposited = biomass[cell] * site_weight(view, cell, coordinates);
      amount += channels[channel * view.grid.cell_count + cell] * deposited;
    }
    channel_density[channel * view.grid.shape.w + site] = amount / view.grid.spacing.w;
  }
}

}  // namespace

BiomassDeposit deposit_biomass(DepositionState& storage, CellWeights& weights,
                               const SignalGridSpec& spec, const DepositCells& cells,
                               const BiomassDepositParameters& parameters, cudaStream_t stream) {
  const auto plan = detail::plan_deposit(spec, cells, parameters);
  const auto cell_count = plan.cell_count();
  const auto site_count = plan.site_count();
  const auto channel_values = static_cast<std::size_t>(plan.channel_count) * site_count;
  const auto sampled_values = static_cast<std::size_t>(plan.sample_count) * cell_count;

  const DrainOnFailure drain{stream};
  const auto [centers, shares, biomass, channels, samples, solid] =
      storage.inputs.upload<float4, float, float, float, float, unsigned char>(
          stream, plan.cells.centers, plan.cells.shares, plan.biomass, plan.channels, plan.samples,
          plan.solid);
  // Density, channels and gathered samples share a single readback.
  const std::size_t base = site_count;
  if (channel_values > SIZE_MAX - base || sampled_values > SIZE_MAX - base - channel_values)
    throw std::overflow_error("CUDA deposition output size overflow");
  const auto words = base + channel_values + sampled_values;
  storage.output.reserve(words, "deposit output");
  storage.readback.resize(words);
  auto* density = storage.output.data();
  auto* channel_density = density + site_count;
  auto* sampled = channel_density + channel_values;

  weights.launch_weights(plan.cells, centers, shares, solid, stream);
  if (sampled_values != 0) {
    deposit_gather<<<blocks(cell_count), block_size, 0, stream>>>(weights.view(), plan.sample_count,
                                                                  samples, sampled);
    check_cuda(cudaGetLastError(), "failed to launch the CUDA deposit-gather kernel");
  }
  weights.launch_site_cells(stream);
  deposit_sites<<<blocks(site_count), block_size, 0, stream>>>(
      weights.view(), plan.channel_count, weights.site_ends(), weights.site_cells(), biomass,
      channels, density, channel_density);
  check_cuda(cudaGetLastError(), "failed to launch the CUDA deposit-sites kernel");

  check_cuda(cudaMemcpyAsync(storage.readback.data(), density, words * sizeof(*density),
                             cudaMemcpyDeviceToHost, stream),
             "failed to read CUDA deposition");
  check_cuda(cudaStreamSynchronize(stream), "CUDA deposition failed");
  const auto* data = storage.readback.data();
  BiomassDeposit result;
  result.channel_count = plan.channel_count;
  auto unpack = [&](std::vector<float>& out, std::size_t offset, std::size_t count) {
    out.resize(count);
    if (count) std::memcpy(out.data(), data + offset, count * sizeof(float));
  };
  unpack(result.density, 0, site_count);
  unpack(result.channels, base, channel_values);
  unpack(result.sampled, base + channel_values, sampled_values);
  return result;
}

}  // namespace microsimulator::cuda

#pragma once

#include <cuda_runtime_api.h>

#include <cstdint>

#include "core/cell_weights.hpp"
#include "cuda_buffer.cuh"
#include "device_types.cuh"
#include "kernels/cell_weights.cuh"

namespace microsimulator::cuda {

// The kernels that weigh cells against a grid's sites, and the storage of one
// weighing at a time. What a launch reads of it holds until the next weighing
// is launched.
class CellWeights {
 public:
  // Launches the boxes and weights of a plan's cells, whose centers are at
  // `centers` on the device and shares at `shares`. `solid` holds one flag per
  // site of a grid with obstacles.
  void launch_weights(const detail::CellWeightPlan& plan, const float4* centers,
                      const float* shares, const std::uint8_t* solid, cudaStream_t stream);

  // Launches the list of cells that reach each site, in ascending order, from
  // the weights just launched.
  void launch_site_cells(cudaStream_t stream);

  [[nodiscard]] CellWeightView view() const noexcept {
    return {grid_, boxes_.data(), weights_.data()};
  }
  // Each site's inclusive end in `site_cells`: site s owns the entries
  // [ends[s - 1], ends[s]).
  [[nodiscard]] const std::uint32_t* site_ends() const noexcept {
    return counts_.data();
  }
  [[nodiscard]] const std::uint32_t* site_cells() const noexcept {
    return entries_.data();
  }

 private:
  device::CellWeightGrid grid_{};
  CudaBuffer<device::CellBox> boxes_;
  CudaBuffer<float> weights_;
  CudaBuffer<std::uint32_t> counts_;
  CudaBuffer<std::uint32_t> cursors_;
  CudaBuffer<std::uint32_t> entries_;
  CudaBuffer<std::uint32_t> merge_;
  CudaBuffer<unsigned char> scan_;
};

}  // namespace microsimulator::cuda

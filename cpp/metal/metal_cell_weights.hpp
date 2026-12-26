#pragma once

#import <Metal/Metal.h>

#include "core/cell_weights.hpp"
#include "metal_support.hpp"

namespace microsimulator::metal {

// The Metal kernels of one device that weigh cells against a grid's sites, and
// the storage of one weighing at a time. What an encoder reads of it holds
// until the next weighing is encoded.
class CellWeights {
 public:
  explicit CellWeights(id<MTLDevice> device);

  // Encodes the boxes and weights of a plan's cells. `solid` holds one flag
  // per site of a grid with obstacles.
  void encode_weights(id<MTLComputeCommandEncoder> encoder, const detail::CellWeightPlan& plan,
                      id<MTLBuffer> solid);

  // Encodes the list of cells that reach each site, in ascending order, from
  // the weights just encoded.
  void encode_site_cells(id<MTLComputeCommandEncoder> encoder);

  [[nodiscard]] const device::CellWeightGrid& grid() const noexcept {
    return grid_;
  }
  [[nodiscard]] id<MTLBuffer> boxes() const noexcept {
    return boxes_;
  }
  [[nodiscard]] id<MTLBuffer> weights() const noexcept {
    return weights_;
  }
  // Each site's inclusive end in `site_cells`: site s owns the entries
  // [ends[s - 1], ends[s]).
  [[nodiscard]] id<MTLBuffer> site_ends() const noexcept {
    return counts_;
  }
  [[nodiscard]] id<MTLBuffer> site_cells() const noexcept {
    return entries_;
  }

 private:
  id<MTLDevice> device_;
  id<MTLComputePipelineState> weigh_;
  id<MTLComputePipelineState> count_;
  id<MTLComputePipelineState> scan_blocks_;
  id<MTLComputePipelineState> scan_add_;
  id<MTLComputePipelineState> fill_;
  id<MTLComputePipelineState> sort_;
  device::CellWeightGrid grid_{};
  Buffer centers_, shares_, boxes_, weights_, counts_, scan_totals_, cursors_, entries_;
};

}  // namespace microsimulator::metal

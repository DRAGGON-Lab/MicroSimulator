#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "metal_cell_weights.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>

#include "microsimulator/metal/cell_weights_source.hpp"

namespace microsimulator::metal {
namespace {

// Encodes the inclusive prefix sum of the `count` values at `offset` in
// `values`, in place. Each threadgroup scans a block and records its total at
// `totals_offset` in `totals`; the totals are scanned the same way, and each
// block then adds the totals before it.
void encode_scan(id<MTLComputeCommandEncoder> encoder, id<MTLComputePipelineState> blocks,
                 id<MTLComputePipelineState> add, id<MTLBuffer> values, NSUInteger offset,
                 std::uint32_t count, id<MTLBuffer> totals, NSUInteger totals_offset) {
  if (count == 0) {
    return;
  }
  const auto width = std::min<NSUInteger>(blocks.maxTotalThreadsPerThreadgroup, 1024);
  const auto groups = static_cast<std::uint32_t>((count + width - 1) / width);
  [encoder setComputePipelineState:blocks];
  [encoder setBuffer:values offset:offset atIndex:0];
  [encoder setBuffer:totals offset:totals_offset atIndex:1];
  [encoder setBytes:&count length:sizeof(count) atIndex:2];
  [encoder dispatchThreadgroups:MTLSizeMake(groups, 1, 1)
          threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
  [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
  if (groups == 1) {
    return;
  }
  const auto next = totals_offset + groups * sizeof(std::uint32_t);
  encode_scan(encoder, blocks, add, totals, totals_offset, groups, totals, next);
  [encoder setComputePipelineState:add];
  [encoder setBuffer:values offset:offset atIndex:0];
  [encoder setBuffer:totals offset:totals_offset atIndex:1];
  [encoder setBytes:&count length:sizeof(count) atIndex:2];
  [encoder dispatchThreadgroups:MTLSizeMake(groups, 1, 1)
          threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
  [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
}

// The bytes of block totals that scanning `count` values needs at every
// level, for blocks of at least 32 values.
[[nodiscard]] std::size_t scan_totals_bytes(std::uint32_t count) {
  std::size_t total = 1;
  while (count > 1) {
    count = (count + 31) / 32;
    total += count;
  }
  return total * sizeof(std::uint32_t);
}

}  // namespace

CellWeights::CellWeights(id<MTLDevice> device) : device_(device) {
  id<MTLLibrary> library =
      compile_library(device, cell_weights_source, "cell weights", safe_math_options());
  weigh_ = make_pipeline(device, library, @"weigh_cells");
  count_ = make_pipeline(device, library, @"count_site_cells");
  scan_blocks_ = make_pipeline(device, library, @"scan_blocks");
  scan_add_ = make_pipeline(device, library, @"scan_add");
  fill_ = make_pipeline(device, library, @"fill_site_cells");
  sort_ = make_pipeline(device, library, @"sort_site_cells");
}

void CellWeights::encode_weights(id<MTLComputeCommandEncoder> encoder,
                                 const detail::CellWeightPlan& plan, id<MTLBuffer> solid) {
  grid_ = plan.grid;
  centers_.write(device_, plan.centers, "weighed cell centers");
  shares_.write(device_, plan.shares, "weighed cell shares");
  boxes_.reserve(device_, grid_.cell_count * sizeof(device::CellBox), "cell boxes");
  weights_.reserve(device_, plan.weight_count() * sizeof(float), "cell weights");

  [encoder setBuffer:centers_ offset:0 atIndex:0];
  [encoder setBuffer:solid offset:0 atIndex:1];
  [encoder setBuffer:boxes_ offset:0 atIndex:2];
  [encoder setBuffer:weights_ offset:0 atIndex:3];
  [encoder setBuffer:shares_ offset:0 atIndex:4];
  [encoder setBytes:&grid_ length:sizeof(grid_) atIndex:5];
  dispatch(encoder, weigh_, grid_.cell_count);
}

void CellWeights::encode_site_cells(id<MTLComputeCommandEncoder> encoder) {
  const auto site_count = grid_.shape.w;
  const auto site_bytes = static_cast<std::size_t>(site_count) * sizeof(std::uint32_t);
  counts_.zero(device_, site_bytes, "cell counts by site");
  cursors_.zero(device_, site_bytes, "cell cursors by site");
  scan_totals_.reserve(device_, scan_totals_bytes(site_count), "cell count scan");
  // Each cell enters at most every site of its box.
  entries_.reserve(device_,
                   static_cast<std::size_t>(grid_.cell_count) * grid_.box.w * sizeof(std::uint32_t),
                   "cells by site");

  [encoder setBuffer:boxes_ offset:0 atIndex:0];
  [encoder setBuffer:weights_ offset:0 atIndex:1];
  [encoder setBuffer:counts_ offset:0 atIndex:2];
  [encoder setBytes:&grid_ length:sizeof(grid_) atIndex:3];
  dispatch(encoder, count_, grid_.cell_count);

  encode_scan(encoder, scan_blocks_, scan_add_, counts_, 0, site_count, scan_totals_, 0);

  [encoder setBuffer:boxes_ offset:0 atIndex:0];
  [encoder setBuffer:weights_ offset:0 atIndex:1];
  [encoder setBuffer:counts_ offset:0 atIndex:2];
  [encoder setBuffer:cursors_ offset:0 atIndex:3];
  [encoder setBuffer:entries_ offset:0 atIndex:4];
  [encoder setBytes:&grid_ length:sizeof(grid_) atIndex:5];
  dispatch(encoder, fill_, grid_.cell_count);

  [encoder setBuffer:counts_ offset:0 atIndex:0];
  [encoder setBuffer:entries_ offset:0 atIndex:1];
  [encoder setBytes:&grid_ length:sizeof(grid_) atIndex:2];
  dispatch(encoder, sort_, site_count);
}

}  // namespace microsimulator::metal

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "metal_deposition.hpp"
#include "metal_support.hpp"

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "core/deposition_plan.hpp"
#include "core/device_types.hpp"
#include "microsimulator/metal/deposition_source.hpp"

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

struct Deposition::Impl {
  id<MTLDevice> device;
  id<MTLCommandQueue> queue;
  id<MTLComputePipelineState> weights;
  id<MTLComputePipelineState> gather;
  id<MTLComputePipelineState> count;
  id<MTLComputePipelineState> scan_blocks;
  id<MTLComputePipelineState> scan_add;
  id<MTLComputePipelineState> fill;
  id<MTLComputePipelineState> sites;

  Buffer centers, radii, channels, solid, boxes, cell_weights, status, counts, scan_totals, cursors,
      entries, density, channel_density, samples, sampled;

  // Encodes the inclusive prefix sum of the `count` values in `values`, in
  // place, with `totals` holding the block totals, and returns `values`.
  id<MTLBuffer> encode_scan(id<MTLComputeCommandEncoder> encoder, id<MTLBuffer> values,
                            id<MTLBuffer> totals, std::uint32_t count) const {
    microsimulator::metal::encode_scan(encoder, scan_blocks, scan_add, values, 0, count, totals, 0);
    return values;
  }
};

Deposition::Deposition(id<MTLDevice> device, id<MTLCommandQueue> queue)
    : impl_(std::make_unique<Impl>()) {
  @autoreleasepool {
    auto& impl = *impl_;
    impl.device = device;
    impl.queue = queue;
    id<MTLLibrary> library =
        compile_library(device, deposition_source, "deposition", safe_math_options());
    impl.weights = make_pipeline(impl.device, library, @"deposit_weights");
    impl.gather = make_pipeline(impl.device, library, @"deposit_gather");
    impl.count = make_pipeline(impl.device, library, @"deposit_count");
    impl.scan_blocks = make_pipeline(impl.device, library, @"scan_blocks");
    impl.scan_add = make_pipeline(impl.device, library, @"scan_add");
    impl.fill = make_pipeline(impl.device, library, @"deposit_fill");
    impl.sites = make_pipeline(impl.device, library, @"deposit_sites");
  }
}

Deposition::~Deposition() = default;

BiomassDeposit Deposition::deposit(const SignalGridSpec& spec, const DepositCells& cells,
                                   const BiomassDepositParameters& parameters) {
  const auto plan = detail::plan_deposit(spec, cells, parameters);
  const auto cell_count = plan.cell_count();
  const auto site_count = plan.site_count();
  const auto channel_values = static_cast<std::size_t>(plan.grid.channel_count) * site_count;
  const auto sampled_values = static_cast<std::size_t>(plan.grid.sample_count) * cell_count;
  auto& impl = *impl_;
  @autoreleasepool {
    impl.centers.write(impl.device, plan.centers, "deposit centers");
    impl.radii.write(impl.device, plan.radii, "deposit radii");
    impl.channels.write(impl.device, plan.channels, "deposit channels");
    impl.samples.write(impl.device, plan.samples, "deposit samples");
    impl.sampled.reserve(impl.device, std::max<std::size_t>(sampled_values, 1) * sizeof(float),
                         "deposit sampled values");
    impl.solid.write(impl.device, plan.solid, "deposit obstacles");
    impl.boxes.reserve(impl.device, plan.centers.size() * sizeof(device::DepositBox),
                       "deposit boxes");
    impl.cell_weights.reserve(impl.device, plan.weight_count() * sizeof(float), "deposit weights");
    impl.status.zero(impl.device, cell_count * sizeof(std::uint32_t), "deposit status");
    const auto site_bytes = static_cast<std::size_t>(site_count) * sizeof(std::uint32_t);
    impl.counts.zero(impl.device, site_bytes, "deposit counts");
    impl.cursors.zero(impl.device, site_bytes, "deposit cursors");
    impl.scan_totals.reserve(
        impl.device,
        scan_totals_bytes(static_cast<std::uint32_t>(site_bytes / sizeof(std::uint32_t))),
        "deposit scan");
    // Each cell enters at most every site of its box.
    impl.entries.reserve(impl.device, plan.weight_count() * sizeof(std::uint32_t),
                         "deposit entries");
    impl.density.reserve(impl.device, site_count * sizeof(float), "deposit density");
    impl.channel_density.reserve(impl.device, channel_values * sizeof(float),
                                 "deposit channel density");

    id<MTLCommandBuffer> command = [impl.queue commandBuffer];
    id<MTLComputeCommandEncoder> encoder = [command computeCommandEncoder];
    if (command == nil || encoder == nil) {
      throw std::runtime_error("failed to create a Metal deposition command");
    }
    const auto& grid = plan.grid;

    [encoder setBuffer:impl.centers offset:0 atIndex:0];
    [encoder setBuffer:impl.solid offset:0 atIndex:1];
    [encoder setBuffer:impl.boxes offset:0 atIndex:2];
    [encoder setBuffer:impl.cell_weights offset:0 atIndex:3];
    [encoder setBuffer:impl.status offset:0 atIndex:4];
    [encoder setBytes:&grid length:sizeof(grid) atIndex:5];
    dispatch(encoder, impl.weights, cell_count);

    if (sampled_values != 0) {
      [encoder setBuffer:impl.boxes offset:0 atIndex:0];
      [encoder setBuffer:impl.cell_weights offset:0 atIndex:1];
      [encoder setBuffer:impl.samples offset:0 atIndex:2];
      [encoder setBuffer:impl.sampled offset:0 atIndex:3];
      [encoder setBytes:&grid length:sizeof(grid) atIndex:4];
      dispatch(encoder, impl.gather, cell_count);
    }

    [encoder setBuffer:impl.boxes offset:0 atIndex:0];
    [encoder setBuffer:impl.cell_weights offset:0 atIndex:1];
    [encoder setBuffer:impl.counts offset:0 atIndex:2];
    [encoder setBytes:&grid length:sizeof(grid) atIndex:3];
    dispatch(encoder, impl.count, cell_count);

    id<MTLBuffer> ends = impl.encode_scan(encoder, impl.counts, impl.scan_totals, site_count);

    [encoder setBuffer:impl.boxes offset:0 atIndex:0];
    [encoder setBuffer:impl.cell_weights offset:0 atIndex:1];
    [encoder setBuffer:ends offset:0 atIndex:2];
    [encoder setBuffer:impl.cursors offset:0 atIndex:3];
    [encoder setBuffer:impl.entries offset:0 atIndex:4];
    [encoder setBytes:&grid length:sizeof(grid) atIndex:5];
    dispatch(encoder, impl.fill, cell_count);

    [encoder setBuffer:ends offset:0 atIndex:0];
    [encoder setBuffer:impl.entries offset:0 atIndex:1];
    [encoder setBuffer:impl.boxes offset:0 atIndex:2];
    [encoder setBuffer:impl.cell_weights offset:0 atIndex:3];
    [encoder setBuffer:impl.centers offset:0 atIndex:4];
    [encoder setBuffer:impl.radii offset:0 atIndex:5];
    [encoder setBuffer:impl.channels offset:0 atIndex:6];
    [encoder setBuffer:impl.density offset:0 atIndex:7];
    [encoder setBuffer:impl.channel_density offset:0 atIndex:8];
    [encoder setBytes:&grid length:sizeof(grid) atIndex:9];
    dispatch(encoder, impl.sites, site_count);

    [encoder endEncoding];
    wait_for_command(command, "Metal deposition command failed");
  }
  detail::check_deposit_status(impl.status.read<std::uint32_t>(cell_count));
  BiomassDeposit result;
  result.density = impl.density.read<float>(site_count);
  result.channel_count = plan.grid.channel_count;
  result.channels = impl.channel_density.read<float>(channel_values);
  if (sampled_values != 0) {
    result.sampled = impl.sampled.read<float>(sampled_values);
  }
  return result;
}

}  // namespace microsimulator::metal

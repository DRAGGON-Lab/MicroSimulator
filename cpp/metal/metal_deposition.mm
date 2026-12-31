#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "metal_deposition.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <stdexcept>

#include "core/deposition_plan.hpp"
#include "microsimulator/metal/deposition_source.hpp"

namespace microsimulator::metal {

Deposition::Deposition(id<MTLDevice> device, id<MTLCommandQueue> queue)
    : device_(device), queue_(queue) {
  id<MTLLibrary> library =
      compile_library(device, deposition_source, "deposition", safe_math_options());
  gather_ = make_pipeline(device, library, @"deposit_gather");
  sites_ = make_pipeline(device, library, @"deposit_sites");
}

BiomassDeposit Deposition::deposit(CellWeights& weights, const SignalGridSpec& spec,
                                   const DepositCells& cells,
                                   const BiomassDepositParameters& parameters) {
  const auto plan = detail::plan_deposit(spec, cells, parameters);
  const auto cell_count = plan.cell_count();
  const auto site_count = plan.site_count();
  const auto channel_values = static_cast<std::size_t>(plan.channel_count) * site_count;
  const auto sampled_values = static_cast<std::size_t>(plan.sample_count) * cell_count;
  @autoreleasepool {
    biomass_.write(device_, plan.biomass, "deposit biomass");
    channels_.write(device_, plan.channels, "deposit channels");
    samples_.write(device_, plan.samples, "deposit samples");
    sampled_.reserve(device_, sampled_values * sizeof(float), "deposit sampled values");
    solid_.write(device_, plan.solid, "deposit obstacles");
    density_.reserve(device_, site_count * sizeof(float), "deposit density");
    channel_density_.reserve(device_, channel_values * sizeof(float), "deposit channel density");

    id<MTLCommandBuffer> command = [queue_ commandBuffer];
    id<MTLComputeCommandEncoder> encoder = [command computeCommandEncoder];
    if (command == nil || encoder == nil) {
      throw std::runtime_error("failed to create a Metal deposition command");
    }
    weights.encode_weights(encoder, plan.cells, solid_);
    const auto& grid = weights.grid();

    if (sampled_values != 0) {
      [encoder setBuffer:weights.boxes() offset:0 atIndex:0];
      [encoder setBuffer:weights.weights() offset:0 atIndex:1];
      [encoder setBuffer:samples_ offset:0 atIndex:2];
      [encoder setBuffer:sampled_ offset:0 atIndex:3];
      [encoder setBytes:&grid length:sizeof(grid) atIndex:4];
      [encoder setBytes:&plan.sample_count length:sizeof(plan.sample_count) atIndex:5];
      dispatch(encoder, gather_, cell_count);
    }

    weights.encode_site_cells(encoder);
    [encoder setBuffer:weights.site_ends() offset:0 atIndex:0];
    [encoder setBuffer:weights.site_cells() offset:0 atIndex:1];
    [encoder setBuffer:weights.boxes() offset:0 atIndex:2];
    [encoder setBuffer:weights.weights() offset:0 atIndex:3];
    [encoder setBuffer:biomass_ offset:0 atIndex:4];
    [encoder setBuffer:channels_ offset:0 atIndex:5];
    [encoder setBuffer:density_ offset:0 atIndex:6];
    [encoder setBuffer:channel_density_ offset:0 atIndex:7];
    [encoder setBytes:&grid length:sizeof(grid) atIndex:8];
    [encoder setBytes:&plan.channel_count length:sizeof(plan.channel_count) atIndex:9];
    dispatch(encoder, sites_, site_count);

    [encoder endEncoding];
    wait_for_command(command, "Metal deposition command failed");
  }
  BiomassDeposit result;
  result.density = density_.read<float>(site_count);
  result.channel_count = plan.channel_count;
  result.channels = channel_density_.read<float>(channel_values);
  if (sampled_values != 0) {
    result.sampled = sampled_.read<float>(sampled_values);
  }
  return result;
}

}  // namespace microsimulator::metal

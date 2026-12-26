#pragma once

#import <Metal/Metal.h>

#include "metal_cell_weights.hpp"
#include "metal_support.hpp"
#include "microsimulator/deposition.hpp"
#include "microsimulator/signals.hpp"

namespace microsimulator::metal {

// The Metal kernels of one device that deposit biomass on a grid.
class Deposition {
 public:
  Deposition(id<MTLDevice> device, id<MTLCommandQueue> queue);

  [[nodiscard]] BiomassDeposit deposit(CellWeights& weights, const SignalGridSpec& spec,
                                       const DepositCells& cells,
                                       const BiomassDepositParameters& parameters);

 private:
  id<MTLDevice> device_;
  id<MTLCommandQueue> queue_;
  id<MTLComputePipelineState> gather_;
  id<MTLComputePipelineState> sites_;
  Buffer biomass_, channels_, solid_, density_, channel_density_, samples_, sampled_;
};

}  // namespace microsimulator::metal

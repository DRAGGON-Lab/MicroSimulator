#pragma once

#include <cuda_runtime_api.h>

#include <vector>

#include "cuda_buffer.cuh"
#include "cuda_cell_weights.cuh"
#include "cuda_packed_inputs.cuh"
#include "microsimulator/deposition.hpp"
#include "microsimulator/signals.hpp"

namespace microsimulator::cuda {

// The storage a deposit reuses from call to call.
struct DepositionState {
  PackedInputs inputs;
  CudaBuffer<float> output;
  std::vector<float> readback;
};

[[nodiscard]] BiomassDeposit deposit_biomass(DepositionState& storage, CellWeights& weights,
                                             const SignalGridSpec& spec, const DepositCells& cells,
                                             const BiomassDepositParameters& parameters,
                                             cudaStream_t stream);

}  // namespace microsimulator::cuda

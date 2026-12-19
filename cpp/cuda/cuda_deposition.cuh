#pragma once

#include <cuda_runtime_api.h>

#include <array>
#include <memory>
#include <vector>

#include "microsimulator/deposition.hpp"
#include "microsimulator/signals.hpp"

namespace microsimulator::cuda {
class DepositionState {
 public:
  struct Impl;
  DepositionState();
  ~DepositionState();
  Impl& impl() noexcept {
    return *impl_;
  }

 private:
  std::unique_ptr<Impl> impl_;
};

[[nodiscard]] BiomassDeposit deposit_biomass(DepositionState& storage, const SignalGridSpec& spec,
                                             const DepositCells& cells,
                                             const BiomassDepositParameters& parameters,
                                             cudaStream_t stream);

}  // namespace microsimulator::cuda

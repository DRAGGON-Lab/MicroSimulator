#pragma once

#include <array>
#include <memory>
#include <span>
#include <vector>

#include "microsimulator/deposition.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::detail {

// Checkpoints need the unscaled four channels, even if the grid has since
// received a different velocity field.
struct ResidentDeposit {
  virtual ~ResidentDeposit() = default;
  virtual std::vector<float> channels() const = 0;
};

// Optional backend operation for a scheduled axis solve. A null result
// leaves the grid unchanged and selects the ordinary deposit/solve path.
struct DepositFlowProvider {
  virtual ~DepositFlowProvider() = default;
  virtual std::shared_ptr<const ResidentDeposit> deposit_and_refresh(
      SignalGrid& grid, std::span<const float> mobility,
      const DepthAveragedFlowParameters& parameters, const DepositCells& cells, float radius,
      std::array<double, 3>& received) = 0;
};

}  // namespace microsimulator::detail

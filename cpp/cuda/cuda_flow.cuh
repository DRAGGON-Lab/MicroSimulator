#pragma once

#include <cuda_runtime_api.h>

#include <memory>
#include <span>
#include <vector>

#include "core/flow_deposit.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::cuda {
class CellKernelState;
class DepthFlowState {
 public:
  struct Impl;
  DepthFlowState();
  ~DepthFlowState();
  // Only return a device view for an exact match to the last reconstructed field.
  const float* resident_field(const SignalGrid& grid) const;
  std::shared_ptr<const detail::ResidentDeposit> deposit_and_refresh(
      SignalGrid& grid, std::span<const float> mobility,
      const DepthAveragedFlowParameters& parameters, const DepositCells& cells, float radius,
      std::array<double, 3>& received, CellKernelState& storage, cudaStream_t stream);
  bool refresh(SignalGrid& grid, std::span<const float> mobility,
               const DepthAveragedFlowParameters& parameters, std::array<double, 3>& received,
               cudaStream_t stream);
  Impl& impl() noexcept {
    return *impl_;
  }

 private:
  std::unique_ptr<Impl> impl_;
};

[[nodiscard]] DepthAveragedFlowResult solve_depth_averaged_flow(
    DepthFlowState& storage, const SignalGridSpec& spec, std::span<const float> mobility,
    const DepthAveragedFlowParameters& parameters, cudaStream_t stream);

[[nodiscard]] DepthAveragedPortFlowResult solve_depth_averaged_port_flow(
    DepthFlowState& storage, const SignalGridSpec& spec, std::span<const FlowPort> ports,
    std::span<const float> mobility, const DepthAveragedPortFlowParameters& parameters,
    cudaStream_t stream);

// What the device keeps of a resolved block system between solves: the
// masks, the hierarchies and the vectors of its solves. Solves of one
// operator share them. It is released while its device is current.
class ResolvedFlowState {
 public:
  struct Impl;

  ResolvedFlowState();
  ~ResolvedFlowState();
  ResolvedFlowState(const ResolvedFlowState&) = delete;
  ResolvedFlowState& operator=(const ResolvedFlowState&) = delete;

  [[nodiscard]] Impl& impl() noexcept {
    return *impl_;
  }

 private:
  std::unique_ptr<Impl> impl_;
};

[[nodiscard]] ResolvedFlowResult solve_resolved_flow(ResolvedFlowState& state,
                                                     const SignalGridSpec& spec,
                                                     std::span<const float> drag,
                                                     const ResolvedFlowParameters& parameters,
                                                     cudaStream_t stream);

[[nodiscard]] ResolvedPortFlowResult solve_resolved_port_flow(
    ResolvedFlowState& state, const SignalGridSpec& spec, std::span<const FlowPort> ports,
    std::span<const float> drag, const ResolvedPortFlowParameters& parameters, cudaStream_t stream);

[[nodiscard]] InertialFlowResult advance_inertial_flow(
    ResolvedFlowState& state, const SignalGridSpec& spec, std::span<const FlowPort> ports,
    std::span<const float> drag, const FlowState& flow, const InertialFlowParameters& parameters,
    cudaStream_t stream);

[[nodiscard]] std::vector<float> wall_shear_stress(const SignalGridSpec& spec, float viscosity,
                                                   cudaStream_t stream);

}  // namespace microsimulator::cuda

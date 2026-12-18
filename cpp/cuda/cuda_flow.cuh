#pragma once

#include <cuda_runtime_api.h>

#include <memory>
#include <span>
#include <vector>

#include "microsimulator/flow.hpp"

namespace microsimulator::cuda {
class DepthFlowState {
 public:
  struct Impl;
  DepthFlowState();
  ~DepthFlowState();
  Impl& impl() noexcept {
    return *impl_;
  }

 private:
  std::unique_ptr<Impl> impl_;
};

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

// The flow driven through ports, with what the device keeps of each solver's
// systems between solves.
[[nodiscard]] FlowResult solve_flow(DepthFlowState& depth, ResolvedFlowState& resolved,
                                    const SignalGridSpec& spec, std::span<const FlowPort> ports,
                                    const FlowParameters& parameters, cudaStream_t stream);

[[nodiscard]] std::vector<float> wall_shear_stress(const SignalGridSpec& spec, float viscosity,
                                                   cudaStream_t stream);

}  // namespace microsimulator::cuda

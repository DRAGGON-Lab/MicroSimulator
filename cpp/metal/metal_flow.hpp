#pragma once

#include <cstdint>
#include <memory>
#include <span>
#include <vector>

#include "microsimulator/flow.hpp"

namespace microsimulator::metal {

class FlowSolver {
 public:
  explicit FlowSolver(std::uint32_t device_index);
  ~FlowSolver();

  FlowSolver(const FlowSolver&) = delete;
  FlowSolver& operator=(const FlowSolver&) = delete;

  [[nodiscard]] DepthAveragedFlowResult solve_depth_averaged(
      const SignalGridSpec& spec, std::span<const float> mobility,
      const DepthAveragedFlowParameters& parameters);
  [[nodiscard]] DepthAveragedPortFlowResult solve_depth_averaged_ports(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> mobility,
      const DepthAveragedPortFlowParameters& parameters);
  [[nodiscard]] ResolvedFlowResult solve_resolved(const SignalGridSpec& spec,
                                                  std::span<const float> drag,
                                                  const ResolvedFlowParameters& parameters);
  [[nodiscard]] ResolvedPortFlowResult solve_resolved_ports(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
      const ResolvedPortFlowParameters& parameters);
  [[nodiscard]] InertialFlowResult advance_inertial(const SignalGridSpec& spec,
                                                    std::span<const FlowPort> ports,
                                                    std::span<const float> drag,
                                                    const FlowState& state,
                                                    const InertialFlowParameters& parameters);
  [[nodiscard]] std::vector<float> wall_shear_stress(const SignalGridSpec& spec, float viscosity);
  // The kernel resolved_flow_momentum on the given buffers, one value a face
  // of the grid of `spec`: the momentum operator of the resolved block system,
  // as the conformance tests hold it to its specification.
  [[nodiscard]] std::vector<float> apply_resolved_momentum(const SignalGridSpec& spec,
                                                           std::span<const float> input,
                                                           std::span<const std::uint8_t> active,
                                                           std::span<const std::uint8_t> exists,
                                                           std::span<const float> face_drag);

 private:
  struct Impl;
  std::unique_ptr<Impl> impl_;
};

}  // namespace microsimulator::metal

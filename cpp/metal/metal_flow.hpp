#pragma once

#include <cstdint>
#include <memory>
#include <span>
#include <vector>

#include "core/kernel_probe.hpp"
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
  // A flow kernel run by its name on the inputs of `probe`, as the
  // conformance tests hold it to its specification.
  [[nodiscard]] detail::ProbeOutputs probe(const detail::KernelProbe& probe);

 private:
  struct Impl;
  std::unique_ptr<Impl> impl_;
};

}  // namespace microsimulator::metal

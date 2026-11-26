#pragma once

#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>

#include "microsimulator/constraints.hpp"
#include "microsimulator/contact_dynamics.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/coupled_rates.hpp"
#include "microsimulator/flow.hpp"
#include "microsimulator/mechanics.hpp"
#include "microsimulator/nutrient_growth.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/species.hpp"
#include "microsimulator/types.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {

class ComputeBackend {
 public:
  virtual ~ComputeBackend() = default;

  [[nodiscard]] virtual BackendInfo info() const = 0;
  [[nodiscard]] virtual bool supports(BackendFeature feature) const noexcept = 0;
  virtual void advance_growth(WorldState& state, float dt, GrowthLaw law) = 0;
  virtual std::vector<float> footprint_sum(const FootprintMatrix& matrix,
                                           const std::vector<float>& values) = 0;
  virtual std::vector<float> solve_nutrient_diffusion(std::vector<float> diagonal,
                                                      std::vector<float> rhs, float diffusion,
                                                      std::vector<float> edges = {},
                                                      unsigned bandwidth = 0) = 0;
  virtual void advance_species(WorldState& state, const SpeciesRatePlan& plan,
                               std::span<const float> previous_lengths, float dt) = 0;
  [[nodiscard]] virtual SignalSolveReport advance_signal_grid(SignalGrid& grid, float dt) = 0;
  [[nodiscard]] virtual SignalSolveReport advance_coupled(WorldState& state, SignalGrid& grid,
                                                          const CoupledRatePlan& plan,
                                                          std::span<const float> previous_lengths,
                                                          float dt) = 0;
  [[nodiscard]] virtual ContactGraph find_cell_contacts(const WorldState& state,
                                                        const ContactParameters& parameters) = 0;
  [[nodiscard]] virtual ExternalContactGraph find_external_contacts(
      const WorldState& state, const ConstraintSet& constraints,
      const ConstraintContactParameters& parameters) = 0;
  // Solves one substep's contact system from the given multipliers.
  [[nodiscard]] virtual ContactSolveResult solve_contact_forces(
      const ContactSystem& system, std::span<const float> initial_multipliers,
      const ContactSolveParameters& parameters) = 0;
  [[nodiscard]] virtual DepthAveragedFlowResult solve_depth_averaged_flow(
      const SignalGridSpec& spec, std::span<const float> mobility,
      const DepthAveragedFlowParameters& parameters) = 0;
  [[nodiscard]] virtual DepthAveragedPortFlowResult solve_depth_averaged_port_flow(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> mobility,
      const DepthAveragedPortFlowParameters& parameters) = 0;
  [[nodiscard]] virtual ResolvedFlowResult solve_resolved_flow(
      const SignalGridSpec& spec, std::span<const float> drag,
      const ResolvedFlowParameters& parameters) = 0;
  [[nodiscard]] virtual ResolvedPortFlowResult solve_resolved_port_flow(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
      const ResolvedPortFlowParameters& parameters) = 0;
};

[[nodiscard]] std::unique_ptr<ComputeBackend> make_cpu_backend(std::uint32_t device_index = 0);
[[nodiscard]] std::unique_ptr<ComputeBackend> make_metal_backend(std::uint32_t device_index = 0);
[[nodiscard]] std::unique_ptr<ComputeBackend> make_cuda_backend(std::uint32_t device_index = 0);
[[nodiscard]] std::size_t metal_backend_device_count() noexcept;
[[nodiscard]] std::size_t cuda_backend_device_count() noexcept;
[[nodiscard]] std::size_t backend_device_count(BackendKind kind) noexcept;
[[nodiscard]] bool backend_available(BackendKind kind, std::uint32_t device_index = 0) noexcept;

}  // namespace microsimulator

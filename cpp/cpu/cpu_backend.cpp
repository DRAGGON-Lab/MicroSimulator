#include <memory>
#include <stdexcept>

#include "microsimulator/backend.hpp"
#include "shared/nutrient_line.h"

namespace microsimulator {
namespace {

class CpuBackend final : public ComputeBackend {
 public:
  [[nodiscard]] BackendInfo info() const override {
    return {
        .kind = BackendKind::cpu,
        .name = "cpu-reference",
        .device = "host",
        .device_index = 0,
        .native = true,
    };
  }

  [[nodiscard]] bool supports(BackendFeature feature) const noexcept override {
    return feature == BackendFeature::growth || feature == BackendFeature::species ||
           feature == BackendFeature::cell_contacts ||
           feature == BackendFeature::external_constraints || feature == BackendFeature::signals ||
           feature == BackendFeature::coupled_rates ||
           feature == BackendFeature::depth_averaged_flow ||
           feature == BackendFeature::resolved_flow || feature == BackendFeature::contact_dynamics;
  }

  std::vector<float> footprint_sum(const FootprintMatrix& matrix,
                                   const std::vector<float>& values) override {
    std::vector<float> result(matrix.offsets.size() - 1);
    for (std::size_t row = 0; row < result.size(); ++row) {
      for (auto edge = matrix.offsets[row]; edge < matrix.offsets[row + 1]; ++edge) {
        result[row] += matrix.weights[edge] * values[matrix.columns[edge]];
      }
    }
    return result;
  }

  std::vector<float> solve_nutrient_diffusion(std::vector<float> diagonal, std::vector<float> rhs,
                                              float diffusion, std::vector<float> edges,
                                              unsigned bandwidth) override {
    if (bandwidth) {
      nutrient_band_eliminate(diagonal.data(), rhs.data(), edges.data(),
                              static_cast<unsigned>(rhs.size()), bandwidth);
      return rhs;
    }
    std::vector<float> upper(rhs.size());
    nutrient_line_eliminate(diagonal.data(), rhs.data(), upper.data(),
                            static_cast<unsigned>(rhs.size()), diffusion);
    return rhs;
  }
  void advance_growth(WorldState& state, float dt, GrowthLaw law) override {
    state.advance_growth(dt, law);
  }

  void advance_species(WorldState& state, const SpeciesRatePlan& plan,
                       std::span<const float> previous_lengths, float dt) override {
    advance_species_cpu(state, plan, previous_lengths, dt);
  }

  SignalSolveReport advance_signal_grid(SignalGrid& grid, float dt) override {
    return advance_signal_grid_cpu(grid, dt);
  }

  SignalSolveReport advance_coupled(WorldState& state, SignalGrid& grid,
                                    const CoupledRatePlan& plan,
                                    std::span<const float> previous_lengths, float dt) override {
    return advance_coupled_cpu(state, grid, plan, previous_lengths, dt);
  }

  [[nodiscard]] ContactGraph find_cell_contacts(const WorldState& state,
                                                const ContactParameters& parameters) override {
    return find_cell_contacts_cpu(state, parameters);
  }

  [[nodiscard]] ExternalContactGraph find_external_contacts(
      const WorldState& state, const ConstraintSet& constraints,
      const ConstraintContactParameters& parameters) override {
    return find_external_contacts_cpu(state, constraints, parameters);
  }

  [[nodiscard]] ContactSolveResult solve_contact_forces(
      const ContactSystem& system, std::span<const float> initial_multipliers,
      const ContactSolveParameters& parameters) override {
    return solve_contact_system_cpu(system, initial_multipliers, parameters);
  }

  [[nodiscard]] DepthAveragedFlowResult solve_depth_averaged_flow(
      const SignalGridSpec& spec, std::span<const float> mobility,
      const DepthAveragedFlowParameters& parameters) override {
    return solve_depth_averaged_flow_cpu(spec, mobility, parameters);
  }

  [[nodiscard]] DepthAveragedPortFlowResult solve_depth_averaged_port_flow(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> mobility,
      const DepthAveragedPortFlowParameters& parameters) override {
    return solve_depth_averaged_port_flow_cpu(spec, ports, mobility, parameters);
  }

  [[nodiscard]] ResolvedFlowResult solve_resolved_flow(
      const SignalGridSpec& spec, std::span<const float> drag,
      const ResolvedFlowParameters& parameters) override {
    return solve_resolved_flow_cpu(spec, drag, parameters);
  }

  [[nodiscard]] ResolvedPortFlowResult solve_resolved_port_flow(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
      const ResolvedPortFlowParameters& parameters) override {
    return solve_resolved_port_flow_cpu(spec, ports, drag, parameters);
  }
};

}  // namespace

std::unique_ptr<ComputeBackend> make_cpu_backend(std::uint32_t device_index) {
  if (device_index != 0) {
    throw std::out_of_range("CPU backend exposes only device index 0");
  }
  return std::make_unique<CpuBackend>();
}

}  // namespace microsimulator

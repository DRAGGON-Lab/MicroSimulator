#include <memory>
#include <stdexcept>
#include <type_traits>

#include "cpu/cpu_contact_step.hpp"
#include "cpu/cpu_deposition.hpp"
#include "microsimulator/backend.hpp"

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

  std::optional<SignalSolveReport> advance_rates(WorldState& state, SignalGrid* grid,
                                                 std::span<const FluidContact> contacts,
                                                 const RatePlan& plan,
                                                 std::span<const float> previous_lengths,
                                                 std::span<const float> increments,
                                                 float dt) override {
    return advance_rates_cpu(state, grid, contacts, plan, previous_lengths, increments, dt);
  }

  std::optional<SignalSolveReport> advance_matrix_rates(WorldState& state, SignalGrid& grid,
                                                        std::span<const FluidContact> contacts,
                                                        const RatePlan& plan,
                                                        std::span<const float> previous_lengths,
                                                        std::span<const float> increments, float dt,
                                                        detail::MatrixState& matrix) override {
    return advance_rates_cpu(state, &grid, contacts, plan, previous_lengths, increments, dt,
                             &matrix);
  }

  [[nodiscard]] std::vector<float> evaluate_cell_rules(const WorldState& state,
                                                       const SignalGrid* grid,
                                                       std::span<const FluidContact> contacts,
                                                       const CellRulePlan& plan) override {
    return evaluate_cell_rules_cpu(state, grid, contacts, plan);
  }

  void advance_reactions(WorldState& state, const SignalGrid* grid,
                         std::span<const FluidContact> contacts, const ReactionPlan& plan,
                         std::span<const std::uint64_t> streams, float dt) override {
    advance_reactions_cpu(state, grid, contacts, plan, streams, dt);
  }

  [[nodiscard]] detail::ContactStepDevice& contact_step_device() override {
    if (!step_device_) {
      step_device_ = make_cpu_contact_step_device();
    }
    return *step_device_;
  }

  [[nodiscard]] FlowResult solve_flow(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                                      const FlowParameters& parameters) override {
    return solve_flow_cpu(spec, ports, parameters);
  }

  [[nodiscard]] BiomassDeposit deposit_biomass(
      const SignalGridSpec& spec, const DepositCells& cells,
      const BiomassDepositParameters& parameters) override {
    return deposit_biomass_cpu(spec, cells, parameters);
  }

 private:
  std::unique_ptr<detail::ContactStepDevice> step_device_;
};

// A backend that leaves out any provider method is abstract.
static_assert(!std::is_abstract_v<CpuBackend>, "the CPU backend must implement every provider");

}  // namespace

std::unique_ptr<ComputeBackend> make_cpu_backend(std::uint32_t device_index) {
  if (device_index != 0) {
    throw std::out_of_range("CPU backend exposes only device index 0");
  }
  return std::make_unique<CpuBackend>();
}

}  // namespace microsimulator

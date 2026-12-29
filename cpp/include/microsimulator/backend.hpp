#pragma once

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <stdexcept>
#include <vector>

#include "microsimulator/cell_rules.hpp"
#include "microsimulator/constraints.hpp"
#include "microsimulator/contact_dynamics.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/deposition.hpp"
#include "microsimulator/flow.hpp"
#include "microsimulator/rate_plan.hpp"
#include "microsimulator/reactions.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/types.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {

namespace detail {
class ContactStepDevice;
}  // namespace detail

// The compute a backend provides. Each backend is a final class deriving from
// this one, and every standard stage is pure virtual, so a backend that leaves any of
// them out does not compile. Every stage that visits cells, sites, faces, or
// contacts during a step is a method here, so that the CPU, CUDA, and Metal
// backends each implement all of them.
class ComputeBackend {
 public:
  virtual ~ComputeBackend() = default;

  [[nodiscard]] virtual BackendInfo info() const = 0;

  // The storage and stages of contact dynamics substeps on this backend's
  // device, which keep a step's geometry, contacts, and rows there, and which
  // find the contacts of a state between steps. The backend owns it, and one
  // step or query uses it at a time.
  [[nodiscard]] virtual detail::ContactStepDevice& contact_step_device() = 0;

  // Moves every cell's species by the plan, and the grid, when there is one,
  // by its implicit step with what the cells release under the plan.
  // `contacts` holds each cell's touch with the fluid, and is empty when the
  // plan has no signals. So it is below for a plan that reads none.
  [[nodiscard]] virtual std::optional<SignalSolveReport> advance_rates(
      WorldState& state, SignalGrid* grid, std::span<const FluidContact> contacts,
      const RatePlan& plan, std::span<const float> previous_lengths,
      std::span<const float> increments, float dt) = 0;

  // Experimental surface exchange has no fallback to ordinary secretion.
  virtual std::optional<SignalSolveReport> advance_matrix_rates(
      WorldState&, SignalGrid&, std::span<const FluidContact>, const RatePlan&,
      std::span<const float>, std::span<const float>, float, detail::MatrixState&) {
    throw std::logic_error("EPS exchange requires the CPU backend");
  }

  // Every output of the plan for every cell, cell by cell, from the state as
  // it stands. `grid` is null when the simulation has no signal grid.
  [[nodiscard]] virtual std::vector<float> evaluate_cell_rules(
      const WorldState& state, const SignalGrid* grid, std::span<const FluidContact> contacts,
      const CellRulePlan& plan) = 0;

  // Plays every cell's reactions out over `dt`, one at a time, while all but
  // the counts holds still. Each cell draws its random numbers from its own
  // stream. A step that throws changes nothing. `grid` is null when the
  // simulation has no signal grid.
  virtual void advance_reactions(WorldState& state, const SignalGrid* grid,
                                 std::span<const FluidContact> contacts, const ReactionPlan& plan,
                                 std::span<const std::uint64_t> streams, float dt) = 0;

  // The flow driven through ports, by the solver the parameters name.
  [[nodiscard]] virtual FlowResult solve_flow(const SignalGridSpec& spec,
                                              std::span<const FlowPort> ports,
                                              const FlowParameters& parameters) = 0;

  // The biomass the cells hold at each site of the grid.
  [[nodiscard]] virtual BiomassDeposit deposit_biomass(
      const SignalGridSpec& spec, const DepositCells& cells,
      const BiomassDepositParameters& parameters) = 0;
};

// The backend of the given kind on the given device. Throws when this build
// does not include it.
[[nodiscard]] std::unique_ptr<ComputeBackend> make_compute_backend(BackendKind kind,
                                                                   std::uint32_t device_index = 0);
[[nodiscard]] std::unique_ptr<ComputeBackend> make_cpu_backend(std::uint32_t device_index = 0);
[[nodiscard]] std::unique_ptr<ComputeBackend> make_metal_backend(std::uint32_t device_index = 0);
[[nodiscard]] std::unique_ptr<ComputeBackend> make_cuda_backend(std::uint32_t device_index = 0);
[[nodiscard]] std::size_t metal_backend_device_count() noexcept;
[[nodiscard]] std::size_t cuda_backend_device_count() noexcept;
[[nodiscard]] std::size_t backend_device_count(BackendKind kind) noexcept;
[[nodiscard]] bool backend_available(BackendKind kind, std::uint32_t device_index = 0) noexcept;

}  // namespace microsimulator

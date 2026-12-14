#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

#include "microsimulator/backend.hpp"
#include "microsimulator/checkpoint.hpp"

namespace microsimulator {

namespace detail {
class ContactTransaction;
struct SimulationAccess;
}  // namespace detail

struct SimulationOptions {
  Backend backend{};
  // Cells the simulation holds before its storage grows.
  std::size_t reserved_capacity{0};
  std::size_t species_count{0};
  std::size_t property_count{0};
};

class Simulation {
 public:
  explicit Simulation(const SimulationOptions& options = {});
  explicit Simulation(const SimulationCheckpoint& checkpoint, Backend backend = {});

  [[nodiscard]] BackendInfo backend_info() const;
  [[nodiscard]] bool supports(BackendFeature feature) const noexcept;
  [[nodiscard]] double time() const noexcept;
  [[nodiscard]] std::size_t cell_count() const noexcept;
  [[nodiscard]] std::size_t species_count() const noexcept;
  [[nodiscard]] std::size_t property_count() const noexcept;
  [[nodiscard]] std::size_t signal_count() const noexcept;
  [[nodiscard]] bool has_signal_grid() const noexcept;
  [[nodiscard]] std::optional<SignalSolveReport> last_signal_solve_report() const noexcept;
  [[nodiscard]] bool has_coupled_rate_plan() const noexcept;

  CellId add_cell(const CellInit& cell);
  void remove_cell(CellId id);
  void apply_flow_drift(float dt, const FlowDriftParameters& parameters = FlowDriftParameters{});
  ConstraintId add_plane_constraint(const PlaneConstraintInit& plane);
  ConstraintId add_sphere_constraint(const SphereConstraintInit& sphere);
  ConstraintId add_box_constraint(const BoxConstraintInit& box);
  ConstraintId add_cylinder_constraint(const CylinderConstraintInit& cylinder);
  void set_cell_geometry(CellId id, Vec3 position, Vec3 direction, float length);
  void set_cell_attributes(CellId id, float growth_rate, std::int32_t cell_type);
  void set_cell_fixed(CellId id, bool fixed);
  void set_species(CellId id, std::span<const float> levels);
  void set_properties(CellId id, std::span<const float> values);
  void set_property(CellId id, std::size_t property, float value);
  void set_cell_type(CellId id, std::int32_t cell_type);
  // Replaces every cell's growth rate, by slot.
  void set_growth_rates(std::span<const float> growth_rates);
  void set_species_rate_plan(const SpeciesRatePlan& plan);
  void set_coupled_rate_plan(const CoupledRatePlan& plan);
  void clear_coupled_rate_plan() noexcept;
  void configure_signal_grid(const SignalGridSpec& spec, std::vector<float> levels = {});
  void set_signal_levels(std::span<const float> levels);
  void set_velocity_field(std::optional<SignalGridVelocityField> field);
  void set_signal_reaction(std::optional<SignalGridAffineReaction> reaction);
  void set_signal_boundary_values(GridFace face, std::span<const float> values);
  void set_signal_boundary_patch_values(GridFace face, std::size_t patch,
                                        std::span<const float> values);
  std::pair<CellId, CellId> divide(CellId parent_id, float first_fraction);
  std::pair<CellId, CellId> divide_equal(CellId parent_id);
  void step(float dt);
  // Advances growth and contact together: cells elongate, push each other
  // and the constraints apart, and slow under the load that puts on them.
  // Species, coupled, and signal updates then see the elongation that
  // happened. The activation margins of the contact parameters are replaced
  // by the candidate margin of the dynamics parameters.
  ContactDynamicsResult step(
      float dt, const ContactDynamicsParameters& dynamics_parameters,
      const ContactParameters& contact_parameters = ContactParameters{},
      const ConstraintContactParameters& constraint_parameters = ConstraintContactParameters{});
  // Every output of a cell rule plan for every cell, cell by cell, from the
  // state as it stands, on the selected backend.
  [[nodiscard]] std::vector<float> evaluate_cell_rules(const CellRulePlan& plan);
  [[nodiscard]] ContactGraph find_cell_contacts(
      const ContactParameters& parameters = ContactParameters{});
  [[nodiscard]] ExternalContactGraph find_external_contacts(
      const ConstraintContactParameters& parameters = ConstraintContactParameters{});
  // Solves a contact system on the selected backend. The system stands on
  // its own; it need not describe this simulation's cells.
  [[nodiscard]] ContactSolveResult solve_contact_system(
      const ContactSystem& system, std::span<const float> initial_multipliers,
      const ContactSolveParameters& parameters = ContactSolveParameters{});
  [[nodiscard]] DepthAveragedFlowResult solve_depth_averaged_flow(
      const SignalGridSpec& spec, std::span<const float> mobility = {},
      const DepthAveragedFlowParameters& parameters = DepthAveragedFlowParameters{});
  // Solves the depth-averaged flow driven through ports: openings in the
  // grid's faces that each carry a stated mean speed or hold a pressure.
  [[nodiscard]] DepthAveragedPortFlowResult solve_depth_averaged_port_flow(
      const SignalGridSpec& spec, std::span<const FlowPort> ports,
      std::span<const float> mobility = {},
      const DepthAveragedPortFlowParameters& parameters = DepthAveragedPortFlowParameters{});
  [[nodiscard]] ResolvedFlowResult solve_resolved_flow(
      const SignalGridSpec& spec, std::span<const float> drag = {},
      const ResolvedFlowParameters& parameters = ResolvedFlowParameters{});
  // Solves the resolved Stokes-Brinkman flow driven through ports.
  [[nodiscard]] ResolvedPortFlowResult solve_resolved_port_flow(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag = {},
      const ResolvedPortFlowParameters& parameters = ResolvedPortFlowParameters{});
  // Advances a flow with inertia through ports from `state`, on the selected
  // backend. The grid and state stand on their own; they need not be this
  // simulation's.
  [[nodiscard]] InertialFlowResult advance_inertial_flow(const SignalGridSpec& spec,
                                                         std::span<const FlowPort> ports,
                                                         std::span<const float> drag,
                                                         const FlowState& state,
                                                         const InertialFlowParameters& parameters);
  // The largest shear stress a wall exerts on the fluid of each site of a
  // grid, in Pa, from the grid's velocity field on the selected backend.
  [[nodiscard]] std::vector<float> wall_shear_stress(const SignalGridSpec& spec, float viscosity);
  // Deposits cells' biomass on a grid on the selected backend. The cells and
  // grid stand on their own; they need not be this simulation's.
  [[nodiscard]] BiomassDeposit deposit_biomass(
      const SignalGridSpec& spec, const DepositCells& cells,
      const BiomassDepositParameters& parameters = BiomassDepositParameters{});

  // The cells' state, column by column and by slot. The spans are valid
  // until the simulation next changes.
  [[nodiscard]] const WorldState& world() const noexcept;
  [[nodiscard]] const ConstraintSet& constraints() const noexcept;
  // The signal grid, or nullptr when the simulation has none.
  [[nodiscard]] const SignalGrid* signal_grid() const noexcept;
  [[nodiscard]] CellSnapshot cell(CellId id) const;
  [[nodiscard]] std::vector<CellSnapshot> cells() const;
  // The link groups that tie cells to surfaces, ordered by cell and pole.
  [[nodiscard]] std::vector<Link> links() const;
  // Replaces the link groups. No pole of a cell holds more than one.
  void set_links(std::vector<Link> links);
  [[nodiscard]] std::optional<CellId> lineage_parent(CellId id) const noexcept;
  [[nodiscard]] std::vector<float> signal_levels() const;
  [[nodiscard]] std::vector<float> sample_signals(Vec3 position) const;
  [[nodiscard]] SimulationCheckpoint checkpoint() const;
  void validate() const;

 private:
  friend class Model;
  friend struct detail::SimulationAccess;
  struct ContactDynamicsRequest {
    const ContactDynamicsParameters& dynamics;
    const ContactParameters& contacts;
    const ConstraintContactParameters& constraints;
    bool environment_ready{};
    bool forces_only{};
  };
  ContactDynamicsResult advance(float dt, const ContactDynamicsRequest* dynamics);
  // The velocity then angular velocity the flow gives each cell over a move
  // of length `dt`, by slot. Fixed cells do not drift.
  [[nodiscard]] std::vector<std::array<float, 6>> flow_drift_rates(float dt) const;

  // A caller can keep the WorldState reference and request fresh spans
  // after a step. Once exposed, keep its columns current.
  void materialize_geometry() const noexcept;
  mutable WorldState state_;
  mutable detail::ContactTransaction* pending_geometry_{};
  mutable bool world_exposed_{};
  ConstraintSet constraints_;
  std::unique_ptr<ComputeBackend> backend_;
  SpeciesRatePlan species_rate_plan_;
  std::optional<SignalGrid> signal_grid_;
  std::optional<SignalSolveReport> last_signal_solve_report_;
  std::optional<CoupledRatePlan> coupled_rate_plan_;
  double time_{0.0};
};

namespace detail {

// For internal consumers that copy values immediately. The reference must
// not escape the current read operation.
struct SimulationAccess {
  static const WorldState& read(const Simulation& simulation) noexcept {
    simulation.materialize_geometry();
    return simulation.state_;
  }
};

}  // namespace detail
}  // namespace microsimulator

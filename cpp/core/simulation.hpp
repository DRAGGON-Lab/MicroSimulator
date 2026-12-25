#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <utility>
#include <vector>

#include "microsimulator/backend.hpp"
#include "microsimulator/checkpoint.hpp"

namespace microsimulator {

struct SimulationOptions {
  Backend backend{};
  // Cells the simulation holds before its storage grows.
  std::size_t reserved_capacity{0};
  std::size_t species_count{0};
  std::size_t property_count{0};
};

namespace detail {
class SimulationStep;
}

class Simulation {
 public:
  explicit Simulation(const SimulationOptions& options = {});
  explicit Simulation(const SimulationCheckpoint& checkpoint, Backend backend = {});

  [[nodiscard]] BackendInfo backend_info() const;
  [[nodiscard]] double time() const noexcept;
  [[nodiscard]] std::size_t cell_count() const noexcept;
  [[nodiscard]] std::size_t species_count() const noexcept;
  [[nodiscard]] std::size_t property_count() const noexcept;
  [[nodiscard]] std::size_t signal_count() const noexcept;
  [[nodiscard]] bool has_signal_grid() const noexcept;
  [[nodiscard]] std::optional<SignalSolveReport> last_signal_solve_report() const noexcept;

  CellId add_cell(const CellInit& cell);
  void remove_cell(CellId id);
  ConstraintId add_plane_constraint(const PlaneConstraintInit& plane);
  ConstraintId add_sphere_constraint(const SphereConstraintInit& sphere);
  ConstraintId add_box_constraint(const BoxConstraintInit& box);
  ConstraintId add_cylinder_constraint(const CylinderConstraintInit& cylinder);
  void set_cell_geometry(CellId id, Vec3 position, Vec3 direction, float length);
  void set_cell_fixed(CellId id, bool fixed);
  void set_species(CellId id, std::span<const float> levels);
  void set_properties(CellId id, std::span<const float> values);
  void set_property(CellId id, std::size_t property, float value);
  void set_cell_type(CellId id, std::int32_t cell_type);
  // Replaces every cell's growth rate, by slot.
  void set_growth_rates(std::span<const float> growth_rates);
  // The plan that moves species, and cells' exchange with the grid when it
  // has signals. A grid whose plan has none moves by transport alone.
  void set_rate_plan(const RatePlan& plan);
  void configure_signal_grid(const SignalGridSpec& spec, std::vector<float> levels = {});
  void set_signal_levels(std::span<const float> levels);
  void set_velocity_field(std::optional<SignalGridVelocityField> field);
  void set_signal_reaction(std::optional<SignalGridAffineReaction> reaction);
  void set_diffusion_share(std::vector<float> share);
  void set_signal_boundary_values(GridFace face, std::span<const float> values);
  void set_signal_boundary_patch_values(GridFace face, std::size_t patch,
                                        std::span<const float> values);
  // Divides a cell into two daughters end to end. The first, at the parent's
  // lower end, takes `first_fraction` of the centerline the two new caps
  // leave, and the second takes the rest. `joined` daughters stay together
  // as cells of a chain.
  std::pair<CellId, CellId> divide(CellId parent_id, float first_fraction = 0.5F,
                                   bool joined = false);
  void step(float dt);
  // Advances growth and contact together: cells elongate, push each other
  // and the constraints apart, and slow under the load that puts on them.
  // Species, coupled, and signal updates then see the elongation that
  // happened.
  ContactDynamicsResult step(float dt, const ContactDynamicsParameters& parameters);
  // Every output of a cell rule plan for every cell, cell by cell, from the
  // state as it stands, on the selected backend.
  [[nodiscard]] std::vector<float> evaluate_cell_rules(const CellRulePlan& plan);
  // Plays every cell's reactions out over `dt` on the selected backend, with
  // one stream of random numbers per cell. A step that throws changes
  // nothing.
  void advance_reactions(const ReactionPlan& plan, std::span<const std::uint64_t> streams,
                         float dt);
  [[nodiscard]] ContactGraph find_cell_contacts(
      const ContactParameters& parameters = ContactParameters{});
  [[nodiscard]] ExternalContactGraph find_external_contacts(
      const ConstraintContactParameters& parameters = ConstraintContactParameters{});
  // Each cell's touch with the fluid of the signal grid, by slot: one in open
  // fluid, falling to none where a cell's center lies its radius deep in a
  // wall that blocks signals. Empty without a grid.
  [[nodiscard]] std::vector<FluidContact> fluid_contacts() const;
  // How many cells have their center inside a wall that blocks signals.
  [[nodiscard]] std::size_t cells_in_walls() const;
  // How much room the constraints leave each of these spheres of one radius,
  // from one for a sphere that overlaps none of them down to zero for one
  // whose center has reached a surface.
  [[nodiscard]] std::vector<float> room_between_walls(std::span<const Vec3> centers, float radius);
  // Solves the flow driven through ports: openings in the grid's faces that
  // each carry a stated mean speed or hold a pressure.
  [[nodiscard]] FlowResult solve_flow(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                                      const FlowParameters& parameters = FlowParameters{});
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
  // The joints that hold the cells of chains together, ordered by `cell`.
  [[nodiscard]] std::vector<Joint> joints() const;
  [[nodiscard]] std::optional<CellId> lineage_parent(CellId id) const noexcept;
  [[nodiscard]] std::vector<float> signal_levels() const;
  [[nodiscard]] std::vector<float> sample_signals(Vec3 position) const;
  [[nodiscard]] SimulationCheckpoint checkpoint() const;
  void validate() const;

 private:
  friend class detail::SimulationStep;

  ContactDynamicsResult advance(float dt, const ContactDynamicsParameters* dynamics);

  WorldState state_;
  ConstraintSet constraints_;
  std::unique_ptr<ComputeBackend> backend_;
  std::optional<SignalGrid> signal_grid_;
  RatePlan rate_plan_;
  std::optional<SignalSolveReport> last_signal_solve_report_;
  double time_{0.0};
};

}  // namespace microsimulator

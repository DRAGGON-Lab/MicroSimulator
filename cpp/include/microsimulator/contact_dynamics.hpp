#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>
#include <vector>

#include "microsimulator/types.hpp"

namespace microsimulator {

// How a cell's elongation responds to the axial compressive load its contacts
// put on it.
enum class GrowthLoadLaw : std::uint8_t {
  // Elongation ignores load.
  none,
  // Elongation is scaled by exp(-sensitivity * load).
  exponential,
  // Elongation is unscaled up to `free_load`, falls linearly, and stops at
  // `stall_load`.
  linear,
};

struct GrowthLoadResponse {
  GrowthLoadLaw law{GrowthLoadLaw::none};
  float sensitivity{0.0F};
  float free_load{0.0F};
  float stall_load{1.0F};
};

void validate_growth_load_response(const GrowthLoadResponse& response);

// The factor in [0, 1] that scales a cell's positive elongation under `load`.
[[nodiscard]] float growth_load_factor(const GrowthLoadResponse& response, float load);

// The most links a pole can hold. The draws of a cell's two poles are numbered
// apart by more than this.
inline constexpr std::uint32_t max_adhesion_sites = 65'535;

// How cells stick to the surfaces they touch. A pole of a cell that comes
// within reach of a wall binds links to it, one free site at a time, and each
// link lets go at a rate that rises with the force it carries. The links of a
// pole act together as one spring that holds the end of the cell's centerline
// where it was when the first of them bound.
struct Adhesion {
  // The most force one link carries, in pN. A group pulled that hard gives
  // way, and lets go of all its links at the end of the step. Zero is no
  // adhesion.
  float strength{0.0F};
  // The force of one link per unit of its stretch, in pN/µm.
  float stiffness{100.0F};
  // How far the surface of a pole may be from a wall and still bind to it.
  float reach{0.05F};
  // The rate at which a free site of a pole within reach binds, per unit
  // time.
  float binding_rate{0.0F};
  // The rate at which a link that carries no force lets go, per unit time.
  float unbinding_rate{0.0F};
  // The force that multiplies a link's rate of letting go by e, in pN, as
  // Bell's law has it. Zero is a rate that does not depend on force.
  float force_scale{0.0F};
  // The links a pole can hold, at most `max_adhesion_sites`.
  std::uint32_t sites{1};
  // What the draws of binding and letting go are made from, with the time
  // of the step and the cell each concerns.
  std::uint64_t seed{0};

  [[nodiscard]] bool operator==(const Adhesion&) const = default;
};

void validate_adhesion(const Adhesion& adhesion);

struct ContactDynamicsParameters {
  // The friction of a surface on a cell it presses on: a force per unit
  // speed, per unit of the cell's length, and per unit of the force the
  // surface presses with, so its unit is T/µm² for model time T. A wall
  // presses on a cell that overlaps it, with the wall stiffness times the
  // overlap, and each place it does rubs half the cell's length. A cell
  // squeezed between a floor and a roof closer together than its width is
  // rubbed by both, and resists rotation as a rod rubbed along its length
  // does. A cell that no wall presses on is resisted by the fluid alone.
  float surface_friction{0.0F};
  // How cells stick to the surfaces they touch.
  Adhesion adhesion{};
  // The axial load that would press a cell's length to nothing if its length
  // went on yielding in proportion, in pN: the stiffness of the cell's wall
  // times its cross-section. A cell under an axial load F is shorter than
  // its length at rest by the fraction F over this. Infinity is a cell whose
  // length does not yield.
  float axial_stiffness{1.0e6F};
  // The viscosity of the fluid, which drags on every cell as it does on a
  // spheroid of the cell's length and width. With lengths in µm and forces
  // in pN it is in pN·T/µm² for model time T. The default is water at 20 °C
  // with time in minutes.
  float viscosity{1.0e-3F / 60.0F};
  // What the cells around each cell add to the fluid's drag on a sphere,
  // over the drag of that sphere alone, by slot: nothing where it is empty.
  // A rod takes it on the sphere of its own volume, raised along its axis
  // and across it as beds of rods raise it.
  std::vector<float> crowding;
  // The fluid's velocity at each cell, by slot, where the caller has averaged
  // it as it spreads the cells' forces on the fluid. Where it is empty each
  // cell reads the velocity field at its center.
  std::vector<Vec3> fluid_velocity;
  // Contact force per unit overlap. Contacts are unilateral springs solved
  // implicitly, so a resting contact under force f overlaps by f / stiffness.
  float contact_stiffness{1.0e4F};
  // Force per unit overlap of a contact with a constraint. Walls are rigid
  // next to cells, so this is the stiffer of the two.
  float wall_stiffness{2.0e4F};
  // Overlap, beyond what the contact force accounts for, accepted at the end
  // of a substep.
  float overlap_tolerance{1.0e-3F};
  // Pairs and walls closer than this enter the solve as candidate rows.
  float candidate_margin{0.1F};
  // Existing overlap that a pair free to move recovers per substep at most.
  // A pair that cannot move is pressed apart with the full contact force of
  // its overlap.
  float max_overlap_recovery{0.05F};
  // Elongation of one cell end per substep at most, in cell radii.
  float max_growth_fraction{0.25F};
  std::uint32_t max_iterations{20000};
  std::uint32_t max_refinements{10};
  std::uint32_t max_step_halvings{12};
  GrowthLoadResponse growth;
  // Version one preserves historical mechanical laws in saved models.
  std::uint32_t mechanics_version{1};
  // Tangential force per unit relative speed, shared over loaded pair contacts.
  float pair_resistance{0.0F};
  // Optional elastic half-space at the unique downward-facing horizontal
  // plane. Young's modulus in pN/um^2, Gaussian footprint width in um.
  float roof_modulus{0.0F};
  float roof_poisson_ratio{0.5F};
  float roof_footprint{0.25F};
  float roof_friction{0.0F};
};

void validate_contact_dynamics_parameters(const ContactDynamicsParameters& parameters);

// One unilateral contact. The gap rate of the row is
// first_jacobian . (velocity, angular velocity) of the first cell plus the
// same product for the second, minus each cell's length lever times its
// elongation rate. The row yields by `compliance` per unit of its multiplier.
// A row against a constraint has no second cell.
struct ContactRow {
  Slot first_slot{invalid_slot};
  Slot second_slot{invalid_slot};
  std::array<float, 6> first_jacobian{};
  std::array<float, 6> second_jacobian{};
  float first_length_lever{0.0F};
  float second_length_lever{0.0F};
  float offset{0.0F};
  float compliance{0.0F};
  // The bounds of the row's multiplier. A contact pushes and never pulls, so
  // its multiplier lies between zero and infinity. A row that also pulls has
  // a negative lower bound. Either length lever may be signed.
  float lower{0.0F};
  float upper{std::numeric_limits<float>::infinity()};
};

// Mobility, nominal elongation, and imposed motion of one cell. A fixed cell
// has zero mobility. `drift` is the velocity then angular velocity the cell
// has without contact, which contact forces add to.
struct ContactBody {
  Vec3 axis{1.0F, 0.0F, 0.0F};
  // The velocity a unit force across the axis gives the cell.
  float translational_mobility{0.0F};
  // What a unit force along the axis adds to that. A rod in a fluid moves
  // more easily along its axis than across it.
  float axial_translational_mobility{0.0F};
  float transverse_mobility{0.0F};
  float axial_mobility{0.0F};
  float length_rate{0.0F};
  std::array<float, 6> drift{};
};

// The convex problem of one substep. With multipliers g >= 0, the predicted
// gap of every row is
//   offset + dt * J^T (drift + M^-1 J g) - dt * L^T (length_rate * factor(L g)) + compliance * g
// and the solution has gap >= 0 with gap_i * g_i = 0.
struct ContactSystem {
  std::span<const ContactRow> rows;
  std::span<const ContactBody> bodies;
  float dt{0.0F};
  GrowthLoadResponse growth;
};

enum class ContactSolveStatus : std::uint8_t {
  converged,
  iteration_limit,
  breakdown,
};

struct ContactSolveReport {
  ContactSolveStatus status{ContactSolveStatus::converged};
  std::uint32_t iterations{0};
  // Largest violation of the complementarity conditions, as a length.
  float residual{0.0F};
};

struct ContactSolveParameters {
  float tolerance{2.5e-4F};
  std::uint32_t max_iterations{20000};
};

// What a set of multipliers does to the cells.
struct ContactResponse {
  // Velocity then angular velocity of every cell.
  std::vector<std::array<float, 6>> velocities;
  std::vector<float> loads;
  std::vector<float> length_rates;
};

// The multipliers a solve reached and what they do to the cells.
struct ContactSolveResult {
  std::vector<float> multipliers;
  ContactResponse response;
  ContactSolveReport report;
};

void validate_contact_system(const ContactSystem& system);

[[nodiscard]] ContactResponse evaluate_contact_response(const ContactSystem& system,
                                                        std::span<const float> multipliers);

[[nodiscard]] std::vector<float> evaluate_contact_gaps(const ContactSystem& system,
                                                       std::span<const float> multipliers);

// The largest diagonal entry of the linear part of the system, which bounds
// the first solver step.
[[nodiscard]] float contact_system_diagonal_bound(const ContactSystem& system);

[[nodiscard]] ContactSolveResult solve_contact_system_cpu(
    const ContactSystem& system, std::span<const float> initial_multipliers,
    const ContactSolveParameters& parameters = ContactSolveParameters{});

struct ContactDynamicsReport {
  std::uint32_t substeps{0};
  std::uint32_t halvings{0};
  std::uint32_t refinements{0};
  std::uint64_t iterations{0};
  std::size_t max_rows{0};
  // Deepest overlap between cells or with a constraint after the step.
  float max_overlap{0.0F};
};

struct ContactDynamicsResult {
  ContactDynamicsReport report;
  // Center velocity of each cell, by slot, over the last accepted substep.
  std::vector<Vec3> center_velocities;
  // The force the fluid exerted on each cell, by slot, over the last accepted
  // substep: its drag on the fluid's velocity past the cell. A cell that
  // moves with the fluid feels none, and a cell held against a flow feels
  // the drag of the whole flow.
  std::vector<Vec3> hydrodynamic_forces;
  // The fluid's drag on each cell, by slot: the force per unit speed along
  // its axis and across it.
  std::vector<std::array<float, 2>> fluid_drags;
  // Axial compressive load on each cell, by slot, over the last substep.
  std::vector<float> axial_loads;
  // Elongation applied to each cell, by slot, over the whole step.
  std::vector<float> length_increments;
  // Realized growth over all accepted substeps, excluding elastic deformation.
  std::vector<float> rest_length_increments;
  // Last substep, sampled above cell centers. Empty without a compliant roof.
  std::vector<float> roof_displacements;
  std::vector<float> roof_forces;
  // What each link group pulled with over the last accepted substep, in the
  // order of the world's links as the step began.
  std::vector<float> link_tensions;
};

}  // namespace microsimulator

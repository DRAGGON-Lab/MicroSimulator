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
// pole act together as one spring. Each new link binds at the current end
// of the centerline and contributes no force at attachment.
struct Adhesion {
  // The most force one link carries, in pN. A group pulled that hard gives
  // way, and lets go of all its links at the end of the step. Zero is no
  // adhesion.
  float strength{0.0F};
  // The force of one link per unit of its stretch, in pN/µm.
  float stiffness{100.0F};
  // How far the surface of a pole may be from a wall and still bind to it. The
  // rate of binding falls in a line from full at touch to zero there.
  float reach{0.05F};
  // The rate at which a free site of a pole that touches a wall binds, per
  // unit time.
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

// One tension-only spring connecting material points on two centerlines.
// Fractions run from -1/2 to 1/2. Stiffness and strength are group totals.
struct CellSpring {
  Slot first, second;
  float first_fraction, second_fraction;
  float rest, stiffness, strength;
};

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
  // The stiffness of a cell's length, in pN: that of its wall times its
  // cross-section. A cell under a steady axial load F comes to its length at
  // rest divided by 1 + F over this, as fast as the fluid's drag lets it.
  // Infinity is a cell whose length does not yield.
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
  std::vector<float> crowding{};
  std::vector<float> cell_viscosities{};
  std::vector<Adhesion> wall_materials{};
  // The fluid's velocity at each cell, by slot, where the caller has averaged
  // it as it spreads the cells' forces on the fluid. Where it is empty each
  // cell reads the velocity field at its center.
  std::vector<Vec3> fluid_velocity{};
  // The speed at which each cell swims along its axis, by slot, through fluid
  // that nothing else disturbs. A cell swims by a thrust, its drag along its
  // axis times this speed, so friction slows it and a contact can stop it.
  // No cell swims where it is empty.
  std::vector<float> swim_speeds{};
  // The most that two cells in contact pull at each other to stay together,
  // by their cell types, as a square table in row order that its transpose
  // equals. The pull fades to nothing where their surfaces are 0.1 apart.
  // No cell holds on to another where it is empty.
  std::vector<float> holds{};
  // The most that a joint between two cells of a chain carries, by cell type.
  // A joint between two types carries the less of the two, and one of no
  // strength lets go. Where it is empty no joint holds. A joint holds through
  // a step whatever it carries, with a tenth of a contact's stiffness, and one
  // that carried more than its strength lets go as the step ends.
  std::vector<float> joint_strengths{};
  // Contact force per unit overlap. Contacts are unilateral springs solved
  // implicitly, so a resting contact under force f overlaps by f / stiffness.
  float contact_stiffness{1.0e4F};
  // Force per unit overlap of a contact with a constraint. Walls are rigid
  // next to cells, so this is the stiffer of the two.
  float wall_stiffness{2.0e4F};
  // Overlap, beyond what the contact force accounts for, accepted at the end
  // of a substep.
  float overlap_tolerance{1.0e-3F};
  std::uint32_t max_iterations{20000};
  GrowthLoadResponse growth;
  // CPU only. Resolved from live cell bonds for the current population.
  std::vector<CellSpring> cell_springs{};
};

void validate_contact_dynamics_parameters(const ContactDynamicsParameters& parameters);

struct ContactDynamicsReport {
  std::uint32_t substeps{0};
  std::uint32_t halvings{0};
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
  // substep: its drag on the fluid's velocity past the cell, and the thrust
  // of a cell that swims. A cell that nothing touches feels none, and a cell
  // held against a flow feels the drag of the whole flow.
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
  // What each link group pulled with over the last accepted substep, in the
  // order of the world's links as the step began.
  std::vector<float> link_tensions;
  // What each joint of a chain carried, in the same way.
  std::vector<float> joint_tensions;
  // Last accepted tension in cell_springs order, latched on rupture.
  std::vector<float> cell_tensions;
};

}  // namespace microsimulator

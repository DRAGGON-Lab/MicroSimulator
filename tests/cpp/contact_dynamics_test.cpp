#include "microsimulator/contact_dynamics.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <stdexcept>
#include <tuple>
#include <vector>

#include "core/contact_step_device.hpp"
#include "core/contact_stepper.hpp"
#include "core/simulation.hpp"
#include "microsimulator/backend.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace {

using microsimulator::BackendKind;
using microsimulator::CellInit;
using microsimulator::ContactDynamicsParameters;
using microsimulator::GrowthLoadLaw;
using microsimulator::Simulation;
using microsimulator::Vec3;

bool close(float actual, float expected, float tolerance = 1.0e-5F) {
  return std::abs(actual - expected) <= tolerance;
}

// The friction that makes a floor and a roof 0.01 closer together than a
// cell is wide rub the cell with one unit of force per unit speed and per
// unit of its length: each plate presses on each end of the cell with the
// default wall stiffness times 0.005.
constexpr float plate_friction = 5.0e-3F;

// A floor and a roof that squeeze cells of `radius` centered on z = 0.
void squeeze_between_plates(Simulation& simulation, float radius = 0.5F) {
  microsimulator::PlaneConstraintInit floor;
  floor.point = {0.0F, 0.0F, 0.005F - radius};
  floor.inward_normal = {0.0F, 0.0F, 1.0F};
  simulation.add_plane_constraint(floor);
  microsimulator::PlaneConstraintInit roof;
  roof.point = {0.0F, 0.0F, radius - 0.005F};
  roof.inward_normal = {0.0F, 0.0F, -1.0F};
  simulation.add_plane_constraint(roof);
}

void test_growth_load_factor_follows_each_law() {
  microsimulator::GrowthLoadResponse response;
  assert(close(microsimulator::growth_load_factor(response, 100.0F), 1.0F));

  response.law = GrowthLoadLaw::exponential;
  response.sensitivity = 0.5F;
  assert(close(microsimulator::growth_load_factor(response, 0.0F), 1.0F));
  assert(close(microsimulator::growth_load_factor(response, 2.0F), std::exp(-1.0F)));

  response.law = GrowthLoadLaw::linear;
  response.free_load = 1.0F;
  response.stall_load = 3.0F;
  assert(close(microsimulator::growth_load_factor(response, 0.5F), 1.0F));
  assert(close(microsimulator::growth_load_factor(response, 2.0F), 0.5F));
  assert(close(microsimulator::growth_load_factor(response, 3.0F), 0.0F));
  assert(close(microsimulator::growth_load_factor(response, 30.0F), 0.0F));

  response.stall_load = 1.0F;
  bool rejected = false;
  try {
    microsimulator::validate_growth_load_response(response);
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);
}

void test_separated_cells_grow_without_moving() {
  Simulation simulation;
  CellInit cell;
  cell.length = 2.0F;
  const auto first = simulation.add_cell(cell);
  cell.position = {0.0F, 5.0F, 0.0F};
  const auto second = simulation.add_cell(cell);

  const auto result = simulation.step(0.1F, ContactDynamicsParameters{});
  assert(result.report.max_rows == 0);
  assert(close(simulation.cell(first).position.y, 0.0F));
  assert(close(simulation.cell(second).position.y, 5.0F));
  assert(close(simulation.cell(first).length, 2.3F));
  assert(close(result.length_increments[0], 0.3F));
  assert(close(result.axial_loads[0], 0.0F));
  assert(close(static_cast<float>(simulation.time()), 0.1F));
}

void test_end_to_end_cells_push_apart_and_keep_growing() {
  Simulation simulation;
  CellInit cell;
  cell.length = 2.0F;
  cell.position = {-1.5F, 0.0F, 0.0F};
  const auto first = simulation.add_cell(cell);
  cell.position = {1.5F, 0.0F, 0.0F};
  const auto second = simulation.add_cell(cell);

  squeeze_between_plates(simulation);
  ContactDynamicsParameters parameters;
  parameters.surface_friction = plate_friction;
  const auto result = simulation.step(0.1F, parameters);
  const auto left = simulation.cell(first);
  const auto right = simulation.cell(second);
  // Without a load response both cells elongate in full, and the drag is the
  // same on each, so they move apart symmetrically.
  assert(close(left.length, 2.3F));
  assert(close(right.length, 2.3F));
  assert(close(left.position.x, -right.position.x, 1.0e-4F));
  const auto gap = (right.position.x - left.position.x) - 0.5F * (left.length + right.length) -
                   (left.radius + right.radius);
  assert(gap > -parameters.overlap_tolerance);
  assert(gap < parameters.overlap_tolerance);
  // Each cell carries the contact force on one end.
  assert(result.axial_loads[0] > 0.0F);
  assert(close(result.axial_loads[0], result.axial_loads[1], 1.0e-3F));
}

// Two cells that grow into each other this slowly close less than the overlap
// tolerance in a short step, and hardly press on each other.
void test_short_steps_leave_less_overlap() {
  for (const auto dt : {0.02F, 0.005F, 0.00125F}) {
    Simulation simulation;
    CellInit cell;
    cell.length = 2.0F;
    cell.growth_rate = 0.02F;
    cell.position = {-1.5F, 0.0F, 0.0F};
    const auto first = simulation.add_cell(cell);
    cell.position = {1.5F, 0.0F, 0.0F};
    const auto second = simulation.add_cell(cell);
    ContactDynamicsParameters parameters;
    parameters.surface_friction = plate_friction;
    auto deepest = 0.0F;
    for (int step = 0; step < 40; ++step) {
      std::ignore = simulation.step(dt, parameters);
      const auto left = simulation.cell(first);
      const auto right = simulation.cell(second);
      deepest = std::max(deepest, 0.5F * (left.length + right.length) + left.radius + right.radius -
                                      (right.position.x - left.position.x));
    }
    constexpr auto rounding = 1.0e-5F;
    assert(deepest <= parameters.overlap_tolerance * dt / 0.02F + rounding);
  }
}

void test_cell_between_walls_stalls_at_the_stall_load() {
  Simulation simulation;
  microsimulator::PlaneConstraintInit left;
  left.point = {-2.0F, 0.0F, 0.0F};
  left.inward_normal = {1.0F, 0.0F, 0.0F};
  simulation.add_plane_constraint(left);
  microsimulator::PlaneConstraintInit right;
  right.point = {2.0F, 0.0F, 0.0F};
  right.inward_normal = {-1.0F, 0.0F, 0.0F};
  simulation.add_plane_constraint(right);
  CellInit cell;
  cell.length = 2.0F;
  const auto id = simulation.add_cell(cell);

  squeeze_between_plates(simulation);
  ContactDynamicsParameters parameters;
  parameters.surface_friction = plate_friction;
  parameters.growth.law = GrowthLoadLaw::linear;
  parameters.growth.stall_load = 4.0F;
  // Nothing softer than the walls holds this cell, so the wall stiffness sets
  // how finely its load is resolved.
  parameters.wall_stiffness = parameters.contact_stiffness;
  microsimulator::ContactDynamicsResult result;
  for (int step = 0; step < 200; ++step) {
    result = simulation.step(0.05F, parameters);
  }
  // The walls leave room for a cylinder of length 3. The cell fills it, to
  // within the overlap its stall load presses into the two walls, and stops.
  const auto filled = simulation.cell(id);
  const auto wall_overlap = parameters.growth.stall_load / parameters.wall_stiffness;
  assert(filled.length >= 3.0F - 2.0F * parameters.overlap_tolerance);
  assert(filled.length <= 3.0F + 2.0F * (wall_overlap + parameters.overlap_tolerance));
  assert(close(filled.position.x, 0.0F, 1.0e-3F));
  assert(result.axial_loads[0] >= parameters.growth.stall_load * 0.99F);
  assert(result.axial_loads[0] <= parameters.growth.stall_load * 1.05F);
  const auto held = filled.length;
  for (int step = 0; step < 50; ++step) {
    std::ignore = simulation.step(0.05F, parameters);
  }
  assert(close(simulation.cell(id).length, held, 1.0e-4F));
}

void test_fixed_cell_holds_its_place() {
  Simulation simulation;
  CellInit cell;
  cell.length = 2.0F;
  cell.position = {-1.5F, 0.0F, 0.0F};
  cell.fixed = true;
  const auto anchor = simulation.add_cell(cell);
  cell.position = {1.5F, 0.0F, 0.0F};
  cell.fixed = false;
  const auto free = simulation.add_cell(cell);

  squeeze_between_plates(simulation);
  ContactDynamicsParameters parameters;
  parameters.surface_friction = plate_friction;
  std::ignore = simulation.step(0.1F, parameters);
  const auto held = simulation.cell(anchor);
  const auto pushed = simulation.cell(free);
  assert(close(held.position.x, -1.5F));
  // The push of the free cell compresses it by its axial compliance.
  assert(close(held.length, 2.3F, 1.0e-4F));
  // Each cell's facing end advances by half its elongation, and the free cell
  // takes all of the separation.
  assert(close(pushed.position.x, 1.5F + 0.3F, 2.0F * parameters.overlap_tolerance));
}

void test_failed_step_leaves_the_simulation_unchanged() {
  Simulation simulation;
  CellInit cell;
  cell.length = 2.0F;
  cell.position = {-1.5F, 0.0F, 0.0F};
  simulation.add_cell(cell);
  cell.position = {1.5F, 0.0F, 0.0F};
  simulation.add_cell(cell);
  cell.position = {4.5F, 0.0F, 0.0F};
  simulation.add_cell(cell);
  const auto before = simulation.cells();

  squeeze_between_plates(simulation);
  ContactDynamicsParameters parameters;
  parameters.surface_friction = plate_friction;
  // One iteration cannot resolve two coupled contacts at any substep length.
  parameters.max_iterations = 1;
  parameters.overlap_tolerance = 1.0e-7F;
  bool failed = false;
  try {
    std::ignore = simulation.step(0.1F, parameters);
  } catch (const std::runtime_error&) {
    failed = true;
  }
  assert(failed);
  assert(simulation.time() == 0.0);
  const auto after = simulation.cells();
  for (std::size_t index = 0; index < before.size(); ++index) {
    assert(after[index].position.x == before[index].position.x);
    assert(after[index].length == before[index].length);
    assert(after[index].direction.x == before[index].direction.x);
  }

  parameters = ContactDynamicsParameters{.surface_friction = plate_friction};
  parameters.contact_stiffness = 0.0F;
  bool rejected = false;
  try {
    std::ignore = simulation.step(0.1F, parameters);
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);
}

// A flow along x at one speed. One iteration solves for a signal that is zero
// everywhere, and for no other.
microsimulator::SignalGridSpec uniform_flow(float speed) {
  microsimulator::SignalGridSpec spec;
  spec.shape = {12, 8, 6};
  spec.origin = {-12.0F, -8.0F, -6.0F};
  spec.spacing = {2.0F, 2.0F, 2.0F};
  spec.signal_count = 1;
  spec.diffusion = {1.0F};
  spec.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}, .patches = {}};
  spec.x_upper = spec.x_lower;
  spec.solver = {
      .max_iterations = 1, .tolerance = 1.0e-12F};
  microsimulator::SignalGridVelocityField field;
  field.x_faces.assign(std::size_t{13} * 8 * 6, speed);
  field.y_faces.assign(std::size_t{12} * 9 * 6, 0.0F);
  field.z_faces.assign(std::size_t{12} * 8 * 7, 0.0F);
  spec.velocity_field = field;
  return spec;
}

// The device keeps the cells and the flow from one step to the next. A change
// to either reaches it, so a simulation steps as one restored from its
// checkpoint does, whose device holds nothing.
void test_steps_see_every_change_to_the_cells_and_the_flow(BackendKind kind) {
  const microsimulator::Backend backend{.kind = kind};
  Simulation simulation({.backend = backend});
  simulation.configure_signal_grid(uniform_flow(1.0F));
  CellInit cell;
  cell.length = 3.0F;
  for (int index = 0; index < 6; ++index) {
    cell.position = {static_cast<float>(index % 3) * 2.0F, static_cast<float>(index / 3) * 0.9F,
                     0.1F * static_cast<float>(index)};
    cell.direction = {1.0F, 0.2F * static_cast<float>(index), 0.0F};
    simulation.add_cell(cell);
  }
  const ContactDynamicsParameters parameters;
  const auto step = [&] {
    Simulation restored(simulation.checkpoint(), backend);
    std::ignore = restored.step(0.02F, parameters);
    std::ignore = simulation.step(0.02F, parameters);
    const auto expected = restored.cells();
    const auto actual = simulation.cells();
    assert(actual.size() == expected.size());
    for (std::size_t index = 0; index < actual.size(); ++index) {
      const auto& left = actual[index];
      const auto& right = expected[index];
      assert(left.id == right.id && left.length == right.length);
      assert(left.position.x == right.position.x && left.position.y == right.position.y &&
             left.position.z == right.position.z);
      assert(left.direction.x == right.direction.x && left.direction.y == right.direction.y &&
             left.direction.z == right.direction.z);
    }
  };
  step();
  step();
  const auto first = simulation.cells().front().id;
  simulation.set_cell_geometry(first, {0.3F, -0.4F, 0.2F}, {0.0F, 1.0F, 0.0F}, 2.5F);
  step();
  const auto daughters = simulation.divide(first);
  step();
  simulation.remove_cell(daughters.first);
  step();
  cell.position = {-3.0F, 0.0F, 0.0F};
  simulation.add_cell(cell);
  step();
  simulation.step(0.02F);
  step();
  simulation.set_velocity_field(uniform_flow(-2.0F).velocity_field);
  step();
  std::ignore = simulation.find_cell_contacts({.activation_margin = 0.5F});
  step();
  // A step that fails partway leaves the device with cells of its own.
  auto hopeless = parameters;
  hopeless.max_iterations = 1;
  hopeless.overlap_tolerance = 1.0e-7F;
  simulation.set_cell_geometry(daughters.second, {-2.8F, 0.3F, 0.0F}, {1.0F, 0.0F, 0.0F}, 3.0F);
  bool failed = false;
  try {
    std::ignore = simulation.step(0.02F, hopeless);
  } catch (const std::runtime_error&) {
    failed = true;
  }
  assert(failed);
  step();
  // Here the cells have moved by the time the signal's solve fails.
  const std::vector<float> dyed{5.0F};
  const std::vector<float> clean{0.0F};
  simulation.set_signal_boundary_values(microsimulator::GridFace::x_lower, dyed);
  failed = false;
  try {
    std::ignore = simulation.step(0.02F, parameters);
  } catch (const std::runtime_error&) {
    failed = true;
  }
  assert(failed);
  simulation.set_signal_boundary_values(microsimulator::GridFace::x_lower, clean);
  step();
}

// Where the upper tip of a tilted cell comes to that swims along the inside of a
// dish for a unit of time, in the given number of steps. It overlaps the wall
// as it sets out, and moves so little under the push that the overlap stays.
Vec3 tip_after_swimming_along_a_dish(BackendKind kind, int steps, std::size_t& rows) {
  const microsimulator::Backend backend{.kind = kind};
  Simulation simulation({.backend = backend});
  microsimulator::CylinderConstraintInit dish;
  dish.radius = 3.0F;
  dish.half_height = 5.0F;
  dish.allowed_region = microsimulator::ConstraintRegion::inside;
  simulation.add_cylinder_constraint(dish);
  const float tilt = 0.2F;
  CellInit cell;
  cell.length = 1.0F;
  cell.growth_rate = 0.0F;
  cell.direction = {std::cos(tilt), std::sin(tilt), 0.0F};
  cell.position = {-0.5F * std::cos(tilt), 2.54F - 0.5F * std::sin(tilt), 0.0F};
  const auto id = simulation.add_cell(cell);
  ContactDynamicsParameters parameters;
  parameters.viscosity = 1.0e5F;
  parameters.swim_speeds = {0.2F};
  rows = 0;
  for (int step = 0; step < steps; ++step) {
    const auto result = simulation.step(1.0F / static_cast<float>(steps), parameters);
    rows = std::max(rows, result.report.max_rows);
  }
  const auto after = simulation.cell(id);
  return {after.position.x + 0.5F * after.direction.x, after.position.y + 0.5F * after.direction.y,
          0.0F};
}

// A long step leaves an overlap that the rows it began with do not predict, and
// solves again with a row for it. The contact is still one spring, so the cell
// is pushed as far as in short steps, which need no such row.
void test_a_contact_with_a_row_added_is_one_spring(BackendKind kind) {
  std::size_t long_rows = 0;
  std::size_t short_rows = 0;
  const auto coarse = tip_after_swimming_along_a_dish(kind, 1, long_rows);
  const auto fine = tip_after_swimming_along_a_dish(kind, 64, short_rows);
  assert(long_rows > short_rows);
  assert(close(coarse.x, fine.x, 5.0e-4F));
  assert(close(coarse.y, fine.y, 5.0e-4F));
}

void test_a_step_leaves_the_device_holding_the_cells() {
  const auto backend = microsimulator::make_cpu_backend();
  microsimulator::WorldState state;
  state.add_cell({});
  auto& device = backend->contact_step_device();
  std::ignore = microsimulator::detail::advance_contact_dynamics(state, {}, *backend, 0.02F, {});
  assert(device.held_cells == state.geometry_revision());
  const auto copy = state;
  assert(copy.geometry_revision() == state.geometry_revision());
  state.set_cell_geometry(microsimulator::Slot{0}, {1.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F}, 2.0F);
  assert(device.held_cells != state.geometry_revision());

  microsimulator::CellInit across;
  across.position = {1.0F, 0.4F, 0.0F};
  state.add_cell(across);
  bool failed = false;
  try {
    std::ignore = microsimulator::detail::advance_contact_dynamics(
        state, {}, *backend, 0.02F, {.overlap_tolerance = 1.0e-7F, .max_iterations = 1});
  } catch (const std::runtime_error&) {
    failed = true;
  }
  assert(failed && !device.held_cells.has_value());
}

}  // namespace

int main() {
  test_growth_load_factor_follows_each_law();
  test_separated_cells_grow_without_moving();
  test_end_to_end_cells_push_apart_and_keep_growing();
  test_short_steps_leave_less_overlap();
  test_cell_between_walls_stalls_at_the_stall_load();
  test_fixed_cell_holds_its_place();
  test_failed_step_leaves_the_simulation_unchanged();
  for (const auto kind : {BackendKind::cpu, BackendKind::metal, BackendKind::cuda}) {
    if (microsimulator::backend_available(kind)) {
      test_steps_see_every_change_to_the_cells_and_the_flow(kind);
      test_a_contact_with_a_row_added_is_one_spring(kind);
    }
  }
  test_a_step_leaves_the_device_holding_the_cells();
  return 0;
}

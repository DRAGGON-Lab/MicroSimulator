#include "microsimulator/contact_dynamics.hpp"

#include <cassert>
#include <cmath>
#include <stdexcept>
#include <tuple>

#include "core/simulation.hpp"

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

}  // namespace

int main() {
  test_growth_load_factor_follows_each_law();
  test_separated_cells_grow_without_moving();
  test_end_to_end_cells_push_apart_and_keep_growing();
  test_cell_between_walls_stalls_at_the_stall_load();
  test_fixed_cell_holds_its_place();
  test_failed_step_leaves_the_simulation_unchanged();
  return 0;
}

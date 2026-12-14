#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numbers>
#include <limits>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "backend_devices.hpp"
#include "microsimulator/simulation.hpp"

namespace {

using microsimulator::BackendKind;
using microsimulator::ContactBody;
using microsimulator::ContactRow;
using microsimulator::ContactSolveStatus;
using microsimulator::ContactSystem;
using microsimulator::GrowthLoadLaw;

void require_close(float actual, float expected, float tolerance, std::string_view scenario,
                   std::size_t index, std::string_view field) {
  if (std::abs(actual - expected) <= tolerance) {
    return;
  }
  std::cerr << scenario << ' ' << field << ' ' << index << ": actual=" << actual
            << " expected=" << expected << '\n';
  std::abort();
}

// A chain of `count` cells along x, each pressed into the next, with the
// first held against a wall, a fixed cell at the far end, and a cross
// contact that couples rotation.
struct Fixture {
  std::vector<ContactBody> bodies;
  std::vector<ContactRow> rows;

  [[nodiscard]] ContactSystem system(GrowthLoadLaw law) const {
    ContactSystem result{
        .rows = rows,
        .bodies = bodies,
        .dt = 0.05F,
    };
    result.growth.law = law;
    result.growth.sensitivity = 0.3F;
    result.growth.free_load = 0.2F;
    result.growth.stall_load = 3.0F;
    return result;
  }
};

// With `bonded`, each neighboring pair is also tied by a row that pulls along
// the pair's normal and a row that holds it across the normal, each up to a
// strength that is small for every other pair, so that some hold and others
// give way.
Fixture make_chain(std::size_t count, bool bonded = false) {
  Fixture fixture;
  for (std::size_t index = 0; index < count; ++index) {
    const auto angle = 0.1F * static_cast<float>(index % 5);
    ContactBody body{
        .axis = {std::cos(angle), std::sin(angle), 0.0F},
        .translational_mobility = 1.0F / (3.0F + 0.1F * static_cast<float>(index % 7)),
        // Every third cell moves more easily along its axis than across it.
        .axial_translational_mobility = index % 3 == 1 ? 0.15F : 0.0F,
        .transverse_mobility = 0.9F,
        .axial_mobility = 20.0F,
        .length_rate = index % 4 == 3 ? -0.2F : 0.8F + 0.05F * static_cast<float>(index % 3),
    };
    if (index + 1 == count) {
      body.translational_mobility = 0.0F;
      body.axial_translational_mobility = 0.0F;
      body.transverse_mobility = 0.0F;
      body.axial_mobility = 0.0F;
    }
    fixture.bodies.push_back(body);
  }
  // The wall on the first cell.
  ContactRow wall;
  wall.first_slot = 0;
  wall.first_jacobian = {1.0F, 0.0F, 0.0F, 0.0F, 0.0F, 0.1F};
  wall.first_length_lever = 0.5F;
  wall.offset = -0.004F;
  wall.compliance = 1.0e-4F;
  fixture.rows.push_back(wall);
  for (std::size_t index = 0; index + 1 < count; ++index) {
    const auto tilt = 0.2F * static_cast<float>(index % 3) - 0.2F;
    const auto normal_x = std::cos(tilt);
    const auto normal_y = std::sin(tilt);
    ContactRow row;
    row.first_slot = static_cast<microsimulator::Slot>(index);
    row.second_slot = static_cast<microsimulator::Slot>(index + 1);
    row.first_jacobian = {-normal_x, -normal_y, 0.0F, 0.0F, 0.0F, -1.5F * normal_y};
    row.second_jacobian = {normal_x, normal_y, 0.0F, 0.0F, 0.0F, -1.5F * normal_y};
    row.first_length_lever = 0.5F * normal_x;
    row.second_length_lever = 0.5F * normal_x;
    row.offset = index % 3 == 0 ? -0.01F : 0.002F * static_cast<float>(index % 4);
    row.compliance = index % 6 == 0 ? 2.5e-5F : 1.0e-4F;
    fixture.rows.push_back(row);
  }
  for (std::size_t index = 0; bonded && index + 1 < count; ++index) {
    const auto tilt = 0.2F * static_cast<float>(index % 3) - 0.2F;
    const auto normal_x = std::cos(tilt);
    const auto normal_y = std::sin(tilt);
    const auto strength = index % 2 == 0 ? 0.3F : 30.0F;
    ContactRow pull;
    pull.first_slot = static_cast<microsimulator::Slot>(index);
    pull.second_slot = static_cast<microsimulator::Slot>(index + 1);
    pull.first_jacobian = {-normal_x, -normal_y, 0.0F, 0.0F, 0.0F, -1.5F * normal_y};
    pull.second_jacobian = {normal_x, normal_y, 0.0F, 0.0F, 0.0F, -1.5F * normal_y};
    pull.offset = 0.004F * static_cast<float>(index % 3 + 1);
    pull.compliance = 1.0e-4F;
    pull.lower = -strength;
    fixture.rows.push_back(pull);
    ContactRow hold = pull;
    hold.first_jacobian = {normal_y, -normal_x, 0.0F, 0.0F, 0.0F, 0.3F};
    hold.second_jacobian = {-normal_y, normal_x, 0.0F, 0.0F, 0.0F, 0.3F};
    hold.offset = 0.003F * (static_cast<float>(index % 5) - 2.0F);
    hold.upper = strength;
    fixture.rows.push_back(hold);
  }
  // A row far from closing, which stays inactive.
  if (count > 2) {
    ContactRow distant;
    distant.first_slot = 0;
    distant.second_slot = static_cast<microsimulator::Slot>(count - 2);
    distant.first_jacobian = {0.0F, -1.0F, 0.0F, 0.0F, 0.0F, 0.0F};
    distant.second_jacobian = {0.0F, 1.0F, 0.0F, 0.0F, 0.0F, 0.0F};
    distant.offset = 5.0F;
    distant.compliance = 1.0e-4F;
    fixture.rows.push_back(distant);
  }
  return fixture;
}

void run_solve_matches_reference(microsimulator::Simulation& backend, std::size_t count,
                                 GrowthLoadLaw law, std::string_view scenario,
                                 bool bonded = false) {
  const auto fixture = make_chain(count, bonded);
  const auto system = fixture.system(law);
  const std::vector<float> zero(fixture.rows.size(), 0.0F);
  const microsimulator::ContactSolveParameters parameters{.tolerance = 2.0e-6F,
                                                          .max_iterations = 200000};
  const auto expected = microsimulator::solve_contact_system_cpu(system, zero, parameters);
  const auto actual = backend.solve_contact_system(system, zero, parameters);
  assert(expected.report.status == ContactSolveStatus::converged);
  assert(actual.report.status == ContactSolveStatus::converged);
  assert(actual.report.residual <= parameters.tolerance);
  assert(actual.multipliers.size() == expected.multipliers.size());

  // The solution is unique, so both solves reach the same response.
  const auto gaps = microsimulator::evaluate_contact_gaps(system, actual.multipliers);
  // A multiplier between its bounds closes its gap, one at its lower bound
  // leaves a gap that is not negative, and one at its upper bound a gap that
  // is not positive.
  std::size_t given_way = 0;
  std::size_t pulling = 0;
  for (std::size_t index = 0; index < gaps.size(); ++index) {
    const auto& row = fixture.rows[index];
    const auto multiplier = actual.multipliers[index];
    assert(multiplier >= row.lower && multiplier <= row.upper);
    if (multiplier > row.lower && multiplier < row.upper) {
      assert(std::abs(gaps[index]) <= 2.0F * parameters.tolerance);
      pulling += multiplier < 0.0F ? 1 : 0;
    } else if (multiplier == row.lower) {
      assert(gaps[index] >= -2.0F * parameters.tolerance);
      given_way += row.lower < 0.0F ? 1 : 0;
    } else {
      assert(gaps[index] <= 2.0F * parameters.tolerance);
      given_way += 1;
    }
  }
  // A bonded chain has ties that hold in tension and ties at their strength.
  assert(!bonded || (given_way > 0 && pulling > 0));
  const auto actual_response =
      microsimulator::evaluate_contact_response(system, actual.multipliers);
  // The solve returns the response to the multipliers it reached.
  assert(actual.response.velocities.size() == fixture.bodies.size());
  for (std::size_t body = 0; body < fixture.bodies.size(); ++body) {
    for (std::size_t component = 0; component < 6; ++component) {
      require_close(actual.response.velocities[body][component],
                    actual_response.velocities[body][component], 1.0e-4F, scenario, body,
                    "returned velocity");
    }
    require_close(actual.response.loads[body], actual_response.loads[body],
                  1.0e-4F * (1.0F + actual_response.loads[body]), scenario, body,
                  "returned load");
  }
  const auto expected_response =
      microsimulator::evaluate_contact_response(system, expected.multipliers);
  for (std::size_t body = 0; body < fixture.bodies.size(); ++body) {
    for (std::size_t component = 0; component < 6; ++component) {
      require_close(actual_response.velocities[body][component],
                    expected_response.velocities[body][component], 2.0e-3F, scenario, body,
                    "velocity");
    }
    require_close(actual_response.length_rates[body], expected_response.length_rates[body],
                  2.0e-3F, scenario, body, "length rate");
    require_close(actual_response.loads[body], expected_response.loads[body],
                  2.0e-2F * (1.0F + expected_response.loads[body]), scenario, body, "load");
  }

  // A solve from the solution has nothing left to do.
  const auto again = backend.solve_contact_system(system, actual.multipliers, parameters);
  assert(again.report.status == ContactSolveStatus::converged);
  assert(again.report.iterations == 0);
  for (std::size_t index = 0; index < again.multipliers.size(); ++index) {
    assert(again.multipliers[index] == actual.multipliers[index]);
  }
}

// Cells between two walls that hardly anything resists, so that their loads
// are set by the growth they stop and a solve without acceleration runs for
// tens of thousands of iterations.
void run_stiff_solve(microsimulator::Simulation& backend, std::size_t count) {
  auto fixture = make_chain(count);
  for (auto& body : fixture.bodies) {
    body.translational_mobility *= 300.0F;
    body.axial_translational_mobility *= 300.0F;
    body.transverse_mobility *= 300.0F;
    body.axial_mobility *= 300.0F;
  }
  const auto system = fixture.system(GrowthLoadLaw::linear);
  const std::vector<float> zero(fixture.rows.size(), 0.0F);
  const microsimulator::ContactSolveParameters parameters{.tolerance = 2.0e-5F,
                                                          .max_iterations = 20000};
  const auto expected = microsimulator::solve_contact_system_cpu(system, zero, parameters);
  const auto actual = backend.solve_contact_system(system, zero, parameters);
  assert(expected.report.status == ContactSolveStatus::converged);
  assert(actual.report.status == ContactSolveStatus::converged);
  assert(actual.report.residual <= 4.0F * parameters.tolerance);
  for (std::size_t body = 0; body < fixture.bodies.size(); ++body) {
    require_close(actual.response.loads[body], expected.response.loads[body],
                  2.0e-2F * (1.0F + expected.response.loads[body]), "stiff chain", body, "load");
    require_close(actual.response.length_rates[body], expected.response.length_rates[body],
                  5.0e-3F, "stiff chain", body, "length rate");
  }
  // The same solve takes the same iterations.
  const auto again = backend.solve_contact_system(system, zero, parameters);
  assert(again.report.iterations == actual.report.iterations);
  assert(again.multipliers == actual.multipliers);
}

void run_empty_and_limited_solves(microsimulator::Simulation& backend) {
  const auto fixture = make_chain(6);
  auto system = fixture.system(GrowthLoadLaw::linear);
  const std::vector<float> zero(fixture.rows.size(), 0.0F);

  // The iteration limit is reported with the multipliers reached so far.
  const microsimulator::ContactSolveParameters limited{.tolerance = 1.0e-7F, .max_iterations = 3};
  const auto stopped = backend.solve_contact_system(system, zero, limited);
  assert(stopped.report.status == ContactSolveStatus::iteration_limit);
  assert(stopped.report.iterations == 3);
  assert(stopped.report.residual > limited.tolerance);
  assert(std::ranges::any_of(stopped.multipliers, [](float value) { return value > 0.0F; }));

  system.rows = {};
  const auto empty = backend.solve_contact_system(system, {}, limited);
  assert(empty.report.status == ContactSolveStatus::converged);
  assert(empty.multipliers.empty());
}

float footprint(const microsimulator::Simulation& simulation) {
  auto area = 0.0F;
  for (const auto& cell : simulation.cells()) {
    area += std::numbers::pi_v<float> * cell.radius * cell.radius +
            2.0F * cell.radius * cell.length;
  }
  return area;
}

// Divides cells at `division_length`, turning daughters by fixed alternating
// angles so that every backend sees the same plan.
void divide_long_cells(microsimulator::Simulation& simulation, float division_length,
                       std::uint32_t& counter) {
  for (const auto& cell : simulation.cells()) {
    if (cell.length < division_length) {
      continue;
    }
    const auto [first, second] = simulation.divide_equal(cell.id);
    for (const auto id : {first, second}) {
      const auto daughter = simulation.cell(id);
      const auto angle = 0.004F * static_cast<float>(counter++ % 7U) - 0.012F;
      simulation.set_cell_geometry(
          id, daughter.position,
          {daughter.direction.x * std::cos(angle) - daughter.direction.y * std::sin(angle),
           daughter.direction.x * std::sin(angle) + daughter.direction.y * std::cos(angle),
           daughter.direction.z},
          daughter.length);
    }
  }
}

// A colony that grows on a floor its poles stick to. Its links hold the poles
// against the growth that pushes the cells apart until they give way, so the
// colony exercises link rows, the forces they report, and their turnover.
struct Adhering {
  std::vector<microsimulator::CellSnapshot> cells;
  std::vector<microsimulator::Link> links;
  std::uint64_t held{0};
  float strongest{0.0F};
};

Adhering run_adhering(BackendKind backend, std::uint32_t device_index) {
  microsimulator::Simulation simulation(
      {.backend = {.kind = backend, .device_index = device_index}, .reserved_capacity = 256});
  microsimulator::CellInit founder;
  founder.length = 2.0F;
  simulation.add_cell(founder);
  microsimulator::PlaneConstraintInit floor;
  floor.point = {0.0F, 0.0F, -founder.radius};
  floor.inward_normal = {0.0F, 0.0F, 1.0F};
  simulation.add_plane_constraint(floor);

  microsimulator::ContactDynamicsParameters parameters;
  parameters.adhesion = {.strength = 2.0e-3F,
                         .stiffness = 0.05F,
                         .reach = 0.05F,
                         .binding_rate = 4.0F,
                         .unbinding_rate = 0.5F,
                         .force_scale = 1.0e-3F,
                         .sites = 3,
                         .seed = 11};
  Adhering result;
  std::uint32_t counter = 0;
  for (int step = 0; step < 80; ++step) {
    divide_long_cells(simulation, 4.0F, counter);
    const auto solved = simulation.step(0.05F, parameters);
    assert(solved.report.max_overlap < 0.01F);
    for (const auto tension : solved.link_tensions) {
      result.strongest = std::max(result.strongest, tension);
    }
    for (const auto& link : simulation.links()) {
      result.held += link.count;
    }
  }
  result.cells = simulation.cells();
  result.links = simulation.links();
  return result;
}

void run_adhering_colony(BackendKind backend, std::uint32_t device_index) {
  const auto first = run_adhering(backend, device_index);
  const auto again = run_adhering(backend, device_index);
  // A backend repeats its own links and positions exactly.
  assert(first.cells.size() == again.cells.size() && first.links.size() == again.links.size());
  for (std::size_t index = 0; index < first.cells.size(); ++index) {
    assert(first.cells[index].position.x == again.cells[index].position.x);
    assert(first.cells[index].position.y == again.cells[index].position.y);
  }
  for (std::size_t index = 0; index < first.links.size(); ++index) {
    assert(first.links[index].cell == again.links[index].cell &&
           first.links[index].pole == again.links[index].pole &&
           first.links[index].count == again.links[index].count &&
           first.links[index].tension == again.links[index].tension);
  }
  // Links bound, carried force, and turned over.
  assert(first.cells.size() >= 8);
  assert(!first.links.empty() && first.strongest > 0.0F);
  assert(first.links.size() < 2 * first.cells.size());
  // Which links let go depends on forces that differ between backends by
  // rounding, so the turnover is compared by how many links the colony held.
  const auto reference = run_adhering(BackendKind::cpu, 0);
  assert(first.cells.size() == reference.cells.size());
  const auto expected = static_cast<double>(reference.held);
  assert(std::abs(static_cast<double>(first.held) - expected) <= 0.15 * expected);
}

void run_closed_chamber(BackendKind backend, std::uint32_t device_index) {
  microsimulator::Simulation simulation({.backend = {.kind = backend, .device_index = device_index}});
  microsimulator::BoxConstraintInit chamber;
  chamber.half_extents = {2.0F, 2.0F, 0.395F};
  chamber.allowed_region = microsimulator::ConstraintRegion::inside;
  simulation.add_box_constraint(chamber);
  microsimulator::CellInit founder;
  founder.length = 1.0F;
  founder.radius = 0.4F;
  simulation.add_cell(founder);

  microsimulator::ContactDynamicsParameters parameters;
  // The floor and roof squeeze the cells by 0.005 each, and so rub them.
  parameters.surface_friction = 5.0e-3F;
  parameters.growth.law = GrowthLoadLaw::linear;
  parameters.growth.stall_load = 2.0F;
  std::uint32_t counter = 0;
  const auto run = [&](int steps) {
    for (int step = 0; step < steps; ++step) {
      divide_long_cells(simulation, 2.0F, counter);
      std::ignore = simulation.step(0.05F, parameters);
    }
  };
  run(300);
  const auto filled_count = simulation.cell_count();
  const auto filled_footprint = footprint(simulation);
  run(200);
  assert(simulation.cell_count() == filled_count);
  assert(std::abs(footprint(simulation) - filled_footprint) < 0.02F);
  const auto cover = footprint(simulation) / 16.0F;
  assert(cover > 0.6F && cover < 1.0F);
  const auto contacts = simulation.find_cell_contacts();
  for (const auto& contact : contacts.contacts()) {
    assert(contact.signed_separation > -0.01F);
  }
  for (const auto& cell : simulation.cells()) {
    assert(std::abs(cell.position.x) <= 2.0F && std::abs(cell.position.y) <= 2.0F);
    assert(std::abs(cell.position.z) < 1.0e-3F);
  }
}

void run_free_colony(BackendKind backend, std::uint32_t device_index) {
  microsimulator::Simulation simulation({.backend = {.kind = backend, .device_index = device_index}, .reserved_capacity = 256});
  microsimulator::Simulation reference({.backend = microsimulator::Backend::cpu(), .reserved_capacity = 256});
  microsimulator::CellInit founder;
  founder.length = 2.0F;
  simulation.add_cell(founder);
  reference.add_cell(founder);
  // A floor and a roof that squeeze the cells by 0.005 each, and so rub them.
  microsimulator::PlaneConstraintInit floor;
  floor.point = {0.0F, 0.0F, 0.005F - founder.radius};
  floor.inward_normal = {0.0F, 0.0F, 1.0F};
  simulation.add_plane_constraint(floor);
  microsimulator::PlaneConstraintInit roof;
  roof.point = {0.0F, 0.0F, founder.radius - 0.005F};
  roof.inward_normal = {0.0F, 0.0F, -1.0F};
  simulation.add_plane_constraint(roof);

  const microsimulator::ContactDynamicsParameters parameters{.surface_friction = 5.0e-3F};
  std::uint32_t counter = 0;
  std::uint32_t reference_counter = 0;
  auto worst = 0.0F;
  for (int step = 0; step < 100; ++step) {
    divide_long_cells(simulation, 4.0F, counter);
    divide_long_cells(reference, 4.0F, reference_counter);
    const auto result = simulation.step(0.05F, parameters);
    reference.step(0.05F);
    worst = std::max(worst, result.report.max_overlap);
  }
  // Growth without a load response is the growth of cells that never touch.
  assert(simulation.cell_count() == reference.cell_count());
  assert(simulation.cell_count() >= 16);
  auto length = 0.0F;
  auto reference_length = 0.0F;
  for (const auto& cell : simulation.cells()) {
    length += cell.length;
    assert(std::abs(cell.position.z) < 1.0e-3F);
  }
  for (const auto& cell : reference.cells()) {
    reference_length += cell.length;
  }
  assert(std::abs(length - reference_length) <= 1.0e-3F * reference_length);
  assert(worst < 0.01F);
}

}  // namespace


// A colony that fills a closed chamber follows the CPU's trajectory bit for
// bit: contact detection, the solve, and the stepping between them run the
// same operations on every backend.
// A chamber filled by division over 300 steps. A backend repeats its own
// trajectory exactly; its trajectory and the CPU's part ways at rounding
// level and grow apart, so they are compared by what the colony does: it
// fills the chamber to about the same population and stays inside it.
void run_chamber_repeats_and_fills(BackendKind backend, std::uint32_t device_index) {
  const auto run = [](BackendKind kind, std::uint32_t index) {
    microsimulator::Simulation simulation({.backend = {.kind = kind, .device_index = index}});
    microsimulator::BoxConstraintInit chamber;
    chamber.half_extents = {5.0F, 5.0F, 0.395F};
    chamber.allowed_region = microsimulator::ConstraintRegion::inside;
    simulation.add_box_constraint(chamber);
    microsimulator::CellInit founder;
    founder.length = 1.0F;
    founder.radius = 0.4F;
    simulation.add_cell(founder);
    microsimulator::ContactDynamicsParameters parameters;
    // The floor and roof squeeze the cells by 0.005 each, and so rub them.
    parameters.surface_friction = 5.0e-3F;
    parameters.growth.law = GrowthLoadLaw::linear;
    parameters.growth.stall_load = 2.0F;
    std::uint32_t counter = 0;
    std::vector<std::uint32_t> iterations;
    for (int step = 0; step < 300; ++step) {
      divide_long_cells(simulation, 2.0F, counter);
      iterations.push_back(simulation.step(0.05F, parameters).report.iterations);
    }
    return std::pair{simulation.cells(), iterations};
  };
  const auto [cells, iterations] = run(backend, device_index);
  const auto [repeated, repeated_iterations] = run(backend, device_index);
  assert(iterations == repeated_iterations && cells.size() == repeated.size());
  for (std::size_t index = 0; index < cells.size(); ++index) {
    const auto& cell = cells[index];
    const auto& other = repeated[index];
    if (cell.id != other.id || cell.position.x != other.position.x ||
        cell.position.y != other.position.y || cell.position.z != other.position.z ||
        cell.direction.x != other.direction.x || cell.direction.y != other.direction.y ||
        cell.direction.z != other.direction.z || cell.length != other.length) {
      std::cerr << "chamber cell " << cell.id << " differs on a second run\n";
      std::abort();
    }
  }
  const auto reference = run(BackendKind::cpu, 0).first;
  const auto population = static_cast<double>(cells.size());
  const auto expected = static_cast<double>(reference.size());
  assert(expected > 20 && std::abs(population - expected) <= 0.15 * expected);
  for (const auto& cell : cells) {
    const auto reach = 0.5F * cell.length + cell.radius;
    assert(std::abs(cell.position.x) <= 5.0F + reach && std::abs(cell.position.y) <= 5.0F + reach);
  }
}

// A cap touches the floor and lies within reach of the barrel. The other
// end can only recruit on the floor. The far cap must never recruit.
void run_container_faces(BackendKind backend, std::uint32_t index) {
  microsimulator::Simulation simulation({.backend = {.kind = backend, .device_index = index}});
  const auto wall = simulation.add_cylinder_constraint(
      {.radius = 2.52F,
       .half_height = 1,
       .allowed_region = microsimulator::ConstraintRegion::inside});
  const auto cell = simulation.add_cell(
      {.position = {1, 0, -0.5F}, .length = 2, .growth_rate = 0, .fixed = true});
  const microsimulator::ContactDynamicsParameters p{
      .adhesion = {.strength = 1, .reach = 0.05F, .binding_rate = 10}};
  static_cast<void>(simulation.step(2, p));
  const auto links = simulation.links();
  assert(links.size() == 3);
  for (const auto& link : links) {
    assert(link.cell == cell && link.surface == wall && link.count == 1);
  }
  assert(links[0].pole == -1 && links[0].face == 1);
  assert(links[1].pole == 1 && links[1].face == 0);
  assert(links[2].pole == 1 && links[2].face == 1);
}

// An increment smaller than the remaining hazard may still round the
// accumulated clock up to its threshold. Both clocks must fire at that
// endpoint and leave a valid history for the next step.
void run_clock_rounding(BackendKind backend, std::uint32_t index) {
  microsimulator::Simulation simulation({.backend = {.kind = backend, .device_index = index}});
  const auto id = simulation.add_cell({.length = 2, .growth_rate = 0, .fixed = true});
  const auto wall = simulation.add_plane_constraint(
      {.point = {0, 0, -0.5F}, .inward_normal = {0, 0, 1}});
  const microsimulator::LinkClock clock{.hazard = std::nextafter(1.0F, 0.0F), .threshold = 1};
  simulation.set_links({{.cell = id, .pole = -1, .count = 0, .surface = wall, .binding = clock},
                        {.cell = id, .pole = 1, .point = {1, 0, 0}, .surface = wall,
                         .release = clock}});
  const microsimulator::ContactDynamicsParameters p{
      .adhesion = {.strength = 1, .binding_rate = 1, .unbinding_rate = 1}};
  const float dt = 0.75F * (clock.threshold - clock.hazard);
  assert(clock.hazard + dt == clock.threshold);
  const auto result = simulation.step(dt, p);
  assert(result.report.substeps == 1);
  const auto active = simulation.links();
  assert(active.size() == 1 && active[0].pole == -1 && active[0].binding.events == 1);
  simulation.checkpoint().validate();
  static_cast<void>(simulation.step(dt, p));
}

// Compare the solved generalized load with the derivative of the elastic
// energy under a length perturbation, including an opposing tensile spring.
void run_surface_work(BackendKind backend, std::uint32_t index) {
  for (const float angle : {0.0F, 0.61F, 1.32F}) {
    microsimulator::Simulation simulation({.backend = {.kind = backend, .device_index = index}});
    const microsimulator::Vec3 axis{std::cos(angle), std::sin(angle), 0};
    const microsimulator::Vec3 transverse{-axis.y, axis.x, 0};
    const auto id =
        simulation.add_cell({.direction = axis, .length = 2, .growth_rate = 0, .fixed = true});
    const auto first = axis * -1.2F + transverse * 0.25F;
    const auto second = axis * 0.5F - transverse * 0.1F;
    simulation.set_links(
        {{.cell = id, .pole = -1, .point = first}, {.cell = id, .pole = 1, .point = second}});
    const microsimulator::ContactDynamicsParameters parameters{
        .adhesion = {.strength = 10, .stiffness = 4},
        .axial_stiffness = std::numeric_limits<float>::infinity()};
    const auto result = simulation.step(0.01F, parameters);
    const auto energy = [&](float length) {
      const auto a = axis * (-length / 2) - first;
      const auto b = axis * (length / 2) - second;
      return 2 * (dot(a, a) + dot(b, b));
    };
    const float h = 0.01F;
    const auto derivative = (energy(2 + h) - energy(2 - h)) / (2 * h);
    require_close(result.axial_loads[0], derivative, 5.0e-5F, "pole work", 0, "dE/dL");
    require_close(result.link_tensions[0], 4 * std::hypot(0.2F, 0.25F), 5.0e-5F, "pole work", 0,
                  "tension");
    require_close(result.link_tensions[1], 4 * std::hypot(0.5F, 0.1F), 5.0e-5F, "pole work", 1,
                  "tension");
  }
}

// The first step estimates four rows per cell. These sparse rows make it
// possible to cross the staged solve's 4096-row dispatch cutover cheaply.
void run_cuda_staged_cutover(std::uint32_t device_index) {
  using namespace microsimulator;
  const auto run = [](Backend backend, std::uint32_t count) {
    Simulation simulation({.backend = backend});
    CellInit cell;
    cell.length = 1.0F;
    cell.radius = 0.4F;
    PlaneConstraintInit floor;
    floor.point = {0.0F, 0.0F, -0.395F};
    floor.inward_normal = {0.0F, 0.0F, 1.0F};
    simulation.add_plane_constraint(floor);
    for (std::uint32_t index = 0; index < count; ++index) {
      cell.position = {4.0F * static_cast<float>(index % 32), 4.0F * static_cast<float>(index / 32),
                       0.0F};
      simulation.add_cell(cell);
    }
    const auto report = simulation.step(0.125F, ContactDynamicsParameters{}).report;
    assert(report.max_rows >= count);
    assert(report.max_overlap < 0.01F);
    return simulation.cells();
  };
  const Backend cuda{.kind = BackendKind::cuda, .device_index = device_index};
  const auto single_group = run(cuda, 1024);
  const auto staged = run(cuda, 1025);
  const auto expected = run(Backend::cpu(), 1025);
  for (std::size_t index = 0; index < staged.size(); ++index) {
    assert(staged[index].position.z > 0.0F);
    assert(std::abs(staged[index].position.z - expected[index].position.z) < 1.0e-5F);
    if (index < single_group.size()) {
      assert(std::abs(staged[index].position.z - single_group[index].position.z) < 1.0e-5F);
    }
  }
}

int main() {
  microsimulator::test::for_each_backend_device(
      [](BackendKind backend, std::uint32_t device_index) {
        microsimulator::Simulation solver_host(
            {.backend = {.kind = backend, .device_index = device_index}});
        if (!solver_host.supports(microsimulator::BackendFeature::contact_dynamics)) {
          return;
        }
        auto* solver = &solver_host;
        run_solve_matches_reference(*solver, 2, GrowthLoadLaw::none, "pair");
        run_solve_matches_reference(*solver, 9, GrowthLoadLaw::none, "chain without response");
        run_solve_matches_reference(*solver, 9, GrowthLoadLaw::exponential, "exponential chain");
        run_solve_matches_reference(*solver, 9, GrowthLoadLaw::linear, "linear chain");
        // A larger system after a smaller one grows the device buffers.
        run_solve_matches_reference(*solver, 300, GrowthLoadLaw::linear, "long chain");
        run_solve_matches_reference(*solver, 5, GrowthLoadLaw::exponential, "short chain");
        // More rows than one threadgroup solves, so the solve spreads over the
        // device.
        run_solve_matches_reference(*solver, 4500, GrowthLoadLaw::linear, "very long chain");
        run_solve_matches_reference(*solver, 9, GrowthLoadLaw::none, "bonded chain", true);
        run_solve_matches_reference(*solver, 300, GrowthLoadLaw::linear, "long bonded chain", true);
        run_stiff_solve(*solver, 40);
        run_stiff_solve(*solver, 400);
        run_empty_and_limited_solves(*solver);
        run_container_faces(backend, device_index);
        run_clock_rounding(backend, device_index);
        run_surface_work(backend, device_index);
        run_closed_chamber(backend, device_index);
        run_free_colony(backend, device_index);
        run_adhering_colony(backend, device_index);
        run_chamber_repeats_and_fills(backend, device_index);
        if (backend == BackendKind::cuda) {
          run_cuda_staged_cutover(device_index);
        }
      });
  return 0;
}

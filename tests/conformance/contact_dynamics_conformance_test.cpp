#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numbers>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "backend_devices.hpp"
#include "core/simulation.hpp"

namespace {

using microsimulator::BackendKind;
using microsimulator::GrowthLoadLaw;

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
    const auto [first, second] = simulation.divide(cell.id);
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
  for (int step = 0; step < 110; ++step) {
    divide_long_cells(simulation, 4.0F, counter);
    divide_long_cells(reference, 4.0F, reference_counter);
    const auto result = simulation.step(0.05F, parameters);
    reference.step(0.05F);
    worst = std::max(worst, result.report.max_overlap);
  }
  // Growth without a load response is the growth of cells that never touch.
  assert(simulation.cell_count() == reference.cell_count());
  assert(simulation.cell_count() >= 32);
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

// A cell whose two ends are near one face of a container and whose positive end
// also touches another meets three faces, where the nearest face of each end
// would be two.
void run_container_corners(BackendKind kind, std::uint32_t device_index) {
  using namespace microsimulator;
  CellInit cell;
  cell.length = 1.0F;
  cell.radius = 0.4F;
  const auto rows = [&](const auto& add_container, Vec3 position) {
    Simulation simulation({.backend = {.kind = kind, .device_index = device_index}});
    add_container(simulation);
    cell.position = position;
    simulation.add_cell(cell);
    return simulation.step(0.01F, ContactDynamicsParameters{}).report.max_rows;
  };
  const auto box = [](Simulation& simulation) {
    BoxConstraintInit container;
    container.half_extents = {2.0F, 2.0F, 0.6F};
    container.allowed_region = ConstraintRegion::inside;
    simulation.add_box_constraint(container);
  };
  const auto cylinder = [](Simulation& simulation) {
    CylinderConstraintInit container;
    container.radius = 2.0F;
    container.half_height = 2.0F;
    container.allowed_region = ConstraintRegion::inside;
    simulation.add_cylinder_constraint(container);
  };
  assert(rows(box, {1.1F, 1.55F, 0.0F}) == 3);
  assert(rows(cylinder, {1.1F, 0.0F, 1.55F}) == 3);
}

// The first step estimates four rows per cell. These sparse rows make it
// possible to cross the staged solve's 4096-row dispatch cutover cheaply.
void run_staged_cutover(BackendKind kind, std::uint32_t device_index) {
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
  const Backend device{.kind = kind, .device_index = device_index};
  const auto single_group = run(device, 1024);
  const auto staged = run(device, 1025);
  const auto expected = run(Backend::cpu(), 1025);
  for (std::size_t index = 0; index < staged.size(); ++index) {
    assert(staged[index].position.z > 0.0F);
    assert(std::abs(staged[index].position.z - expected[index].position.z) < 1.0e-5F);
    if (index < single_group.size()) {
      assert(std::abs(staged[index].position.z - single_group[index].position.z) < 1.0e-5F);
    }
  }
}

// A block of growing cells, each touching its neighbors end to end and side by
// side between a floor and a roof, so that one solve couples all of them. The
// smaller block fits a device's single-group solve and the larger does not.
void run_dense_block(BackendKind kind, std::uint32_t device_index, std::uint32_t columns,
                     std::uint32_t rows) {
  using namespace microsimulator;
  const auto run = [&](Backend backend) {
    Simulation simulation({.backend = backend});
    for (const float side : {-1.0F, 1.0F}) {
      PlaneConstraintInit plane;
      plane.point = {0.0F, 0.0F, 0.495F * side};
      plane.inward_normal = {0.0F, 0.0F, -side};
      simulation.add_plane_constraint(plane);
    }
    CellInit cell;
    cell.length = 2.0F;
    cell.radius = 0.5F;
    for (std::uint32_t index = 0; index < columns * rows; ++index) {
      const auto angle = 0.001F * (static_cast<float>((index * 5U) % 9U) - 4.0F);
      cell.position = {2.995F * static_cast<float>(index / rows),
                       0.998F * static_cast<float>(index % rows), 0.0F};
      cell.direction = {std::cos(angle), std::sin(angle), 0.0F};
      cell.growth_rate = 0.5F + (0.1F * static_cast<float>((index * 7U) % 11U));
      simulation.add_cell(cell);
    }
    const auto report = simulation.step(0.01F, {.surface_friction = 5.0e-3F}).report;
    assert(report.max_rows > columns * rows);
    return simulation.cells();
  };
  const Backend device{.kind = kind, .device_index = device_index};
  const auto actual = run(device);
  const auto repeated = run(device);
  const auto expected = run(Backend::cpu());
  // Both solves stop within the overlap tolerance, which bounds how far their
  // cells differ.
  constexpr float tolerance = 2.0e-3F;
  for (std::size_t index = 0; index < actual.size(); ++index) {
    assert(actual[index].position.x == repeated[index].position.x);
    assert(actual[index].position.y == repeated[index].position.y);
    assert(actual[index].length == repeated[index].length);
    assert(std::abs(actual[index].position.x - expected[index].position.x) <= tolerance);
    assert(std::abs(actual[index].position.y - expected[index].position.y) <= tolerance);
    assert(std::abs(actual[index].length - expected[index].length) <= tolerance);
  }
}

int main() {
  microsimulator::test::for_each_backend_device(
      [](BackendKind backend, std::uint32_t device_index) {
        run_closed_chamber(backend, device_index);
        run_free_colony(backend, device_index);
        run_container_corners(backend, device_index);
        run_adhering_colony(backend, device_index);
        run_chamber_repeats_and_fills(backend, device_index);
        if (backend != BackendKind::cpu) {
          run_staged_cutover(backend, device_index);
          run_dense_block(backend, device_index, 12, 16);
          run_dense_block(backend, device_index, 30, 36);
        }
      });
  return 0;
}

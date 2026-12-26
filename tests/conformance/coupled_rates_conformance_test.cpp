#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <vector>

#include "backend_devices.hpp"
#include "core/simulation.hpp"
#include "../cpp/uniform_flow.hpp"

namespace {

microsimulator::RateInstruction operation(microsimulator::RateOp op, std::uint32_t first = 0,
                                          std::uint32_t second = 0, float value = 0.0F) {
  return {.operation = op, .first = first, .second = second, .value = value};
}

microsimulator::Simulation make_reference(
    bool masked = false,
    microsimulator::SignalAdvectionKind scheme = microsimulator::SignalAdvectionKind::upwind) {
  microsimulator::Simulation simulation({.backend = microsimulator::Backend::cpu(), .reserved_capacity = 513, .species_count = 3});
  microsimulator::SignalGridSpec grid;
  grid.signal_count = 2;
  grid.shape = {.x = 9, .y = 7, .z = 5};
  grid.origin = {-3.0F, -2.0F, -1.0F};
  grid.spacing = {0.75F, 1.25F, 2.0F};
  grid.diffusion = {0.08F, 0.03F};
  grid.advection_scheme = scheme;
  grid.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
  grid.x_lower.values = {1.3F, 0.8F};
  grid.x_upper.kind = microsimulator::GridBoundaryKind::fixed;
  grid.x_upper.values = {0.7F, 1.2F};
  grid.z_lower.kind = microsimulator::GridBoundaryKind::fixed;
  grid.z_lower.values = {0.9F, 1.1F};
  grid.z_upper.kind = microsimulator::GridBoundaryKind::fixed;
  grid.z_upper.values = {1.2F, 1.0F};
  // Part of each fixed face holds a reservoir of its own.
  grid.z_lower.patches = {{.region = {.begin = {2, 1}, .end = {6, 5}}, .values = {0.2F, 1.6F}}};
  grid.z_upper.patches = {{.region = {.begin = {0, 3}, .end = {9, 7}}, .values = {1.5F, 0.4F}}};
  microsimulator::SignalGridAffineReaction reaction;
  reaction.source_rates.resize(grid.level_count());
  reaction.loss_rates.resize(grid.level_count());
  for (std::size_t index = 0; index < grid.level_count(); ++index) {
    reaction.source_rates[index] = 0.004F * static_cast<float>(index % 7);
    reaction.loss_rates[index] = 0.003F * static_cast<float>(index % 11);
  }
  grid.reaction = std::move(reaction);
  if (masked) {
    std::vector<std::uint8_t> obstacles(grid.site_count(), 0);
    const auto solid_site = [&](std::uint32_t x, std::uint32_t y, std::uint32_t z) {
      return (static_cast<std::size_t>(x) * grid.shape.y * grid.shape.z) +
             (static_cast<std::size_t>(y) * grid.shape.z) + z;
    };
    obstacles[solid_site(4, 3, 2)] = 1;
    obstacles[solid_site(2, 1, 1)] = 1;
    for (std::size_t signal = 0; signal < grid.signal_count; ++signal) {
      for (std::size_t site = 0; site < grid.site_count(); ++site) {
        if (obstacles[site] != 0) {
          grid.reaction->source_rates[(signal * grid.site_count()) + site] = 0.0F;
          grid.reaction->loss_rates[(signal * grid.site_count()) + site] = 0.0F;
        }
      }
    }
    grid.obstacles = std::move(obstacles);
  }
  grid.velocity_field = uniform_flow(grid, {0.05F, -0.02F, 0.01F});
  std::vector<float> levels(grid.level_count());
  for (std::size_t index = 0; index < levels.size(); ++index) {
    levels[index] = grid.solid_site(index % grid.site_count())
                        ? 0.0F
                        : 1.0F + (0.002F * static_cast<float>(index % 113));
  }
  simulation.configure_signal_grid(grid, std::move(levels));

  for (std::size_t index = 0; index < 513; ++index) {
    const auto x = static_cast<float>(index % 17) / 16.0F;
    const auto y = static_cast<float>((index * 7) % 19) / 18.0F;
    const auto z = static_cast<float>((index * 11) % 23) / 22.0F;
    microsimulator::CellInit cell;
    cell.position = {
        grid.origin.x + (x * grid.spacing.x * static_cast<float>(grid.shape.x - 1)),
        grid.origin.y + (y * grid.spacing.y * static_cast<float>(grid.shape.y - 1)),
        grid.origin.z + (z * grid.spacing.z * static_cast<float>(grid.shape.z - 1)),
    };
    cell.length = 1.5F + (0.01F * static_cast<float>(index % 31));
    cell.radius = 0.3F + (0.005F * static_cast<float>(index % 7));
    cell.growth_rate = 0.01F * static_cast<float>(index % 5);
    cell.cell_type = static_cast<std::int32_t>(index % 4);
    cell.species = {
        0.5F + (0.01F * static_cast<float>(index % 29)),
        0.75F + (0.02F * static_cast<float>(index % 17)),
        1.0F + (0.015F * static_cast<float>(index % 13)),
    };
    simulation.add_cell(cell);
  }

  using enum microsimulator::RateOp;
  std::vector<microsimulator::RateInstruction> instructions{
      operation(species, 0),
      operation(species, 1),
      operation(species, 2),
      operation(signal, 0),
      operation(signal, 1),
      operation(constant, 0, 0, 0.02F),
      operation(constant, 0, 0, -0.01F),
      operation(multiply, 3, 5),
      operation(add, 0, 7),
      operation(multiply, 1, 6),
      operation(add, 2, 9),
      operation(multiply, 0, 5),
      operation(multiply, 4, 6),
  };
  simulation.set_rate_plan(
      microsimulator::RatePlan(3, 2, 0, std::move(instructions), {8, 9, 10}, {11, 12}));
  return simulation;
}

// A colony whose cells crowd a few lattice sites: most share one voxel, and
// the rest sit on lattice planes and on the upper domain faces. The y axis has
// a single site.
microsimulator::Simulation make_crowded_reference() {
  constexpr std::size_t cell_count = 400;
  microsimulator::Simulation simulation({.backend = microsimulator::Backend::cpu(), .reserved_capacity = cell_count, .species_count = 1});
  microsimulator::SignalGridSpec grid;
  grid.signal_count = 2;
  grid.shape = {.x = 6, .y = 1, .z = 4};
  grid.origin = {-1.0F, 0.0F, 0.5F};
  grid.spacing = {1.5F, 1.0F, 0.75F};
  grid.diffusion = {0.05F, 0.02F};
  std::vector<std::uint8_t> obstacles(grid.site_count(), 0);
  obstacles[(3 * grid.shape.z) + 2] = 1;
  grid.obstacles = std::move(obstacles);
  std::vector<float> levels(grid.level_count());
  for (std::size_t index = 0; index < levels.size(); ++index) {
    levels[index] = grid.solid_site(index % grid.site_count())
                        ? 0.0F
                        : 1.0F + (0.01F * static_cast<float>(index % 13));
  }
  simulation.configure_signal_grid(grid, std::move(levels));

  const auto extent_x = grid.spacing.x * static_cast<float>(grid.shape.x - 1);
  const auto extent_z = grid.spacing.z * static_cast<float>(grid.shape.z - 1);
  for (std::size_t index = 0; index < cell_count; ++index) {
    microsimulator::CellInit cell;
    if (index % 8 == 0) {
      // On a lattice plane in x, sweeping z up to and including the upper face.
      cell.position = {grid.origin.x + (grid.spacing.x * static_cast<float>((index / 8) % 6)),
                       0.25F, grid.origin.z + (extent_z * static_cast<float>(index % 5) / 4.0F)};
    } else if (index % 8 == 1) {
      // On the upper x and z faces, where the tents reach past the grid.
      cell.position = {grid.origin.x + extent_x, 0.0F, grid.origin.z + extent_z};
    } else {
      // Inside the voxel whose lower corner is site (1, 0, 0).
      cell.position = {
          grid.origin.x + (grid.spacing.x * (1.0F + (static_cast<float>(index % 37) / 37.0F))),
          0.1F, grid.origin.z + (grid.spacing.z * static_cast<float>(index % 29) / 29.0F)};
    }
    cell.length = 1.0F + (0.01F * static_cast<float>(index % 31));
    cell.radius = 0.3F;
    cell.growth_rate = 0.01F * static_cast<float>(index % 5);
    cell.species = {0.5F + (0.01F * static_cast<float>(index % 29))};
    simulation.add_cell(cell);
  }

  using enum microsimulator::RateOp;
  std::vector<microsimulator::RateInstruction> instructions{
      operation(species, 0),
      operation(signal, 0),
      operation(constant, 0, 0, 0.02F),
      operation(constant, 0, 0, -0.01F),
      operation(multiply, 1, 2),
      operation(multiply, 0, 2),
      operation(multiply, 0, 3),
  };
  simulation.set_rate_plan(
      microsimulator::RatePlan(1, 2, 0, std::move(instructions), {4}, {5, 6}));
  return simulation;
}

// Cells pressed into a block to every depth up to past their radius, and one
// whose nearest fluid is out of reach.
microsimulator::Simulation make_buried_reference() {
  constexpr std::uint32_t cell_count = 300;
  microsimulator::Simulation simulation({.backend = microsimulator::Backend::cpu(), .reserved_capacity = cell_count, .species_count = 1});
  microsimulator::SignalGridSpec grid;
  grid.signal_count = 1;
  grid.shape = {.x = 13, .y = 11, .z = 5};
  grid.origin = {0.0F, 0.0F, 0.0F};
  grid.spacing = {0.5F, 0.5F, 0.5F};
  grid.diffusion = {0.05F};
  grid.obstacles.assign(grid.site_count(), 0);
  for (std::size_t site = 7 * grid.shape.y * grid.shape.z; site < grid.site_count(); ++site) {
    grid.obstacles[site] = 1;
  }
  std::vector<float> levels(grid.level_count());
  for (std::size_t site = 0; site < levels.size(); ++site) {
    levels[site] = grid.solid_site(site) ? 0.0F : 1.0F + (0.01F * static_cast<float>(site % 13));
  }
  simulation.configure_signal_grid(grid, std::move(levels));
  simulation.add_box_constraint({.center = {6.25F, 2.5F, 1.0F}, .half_extents = {3.0F, 9.0F, 9.0F}});
  for (std::uint32_t index = 0; index < cell_count; ++index) {
    simulation.add_cell({.position = {3.0F + (0.005F * static_cast<float>(index)),
                                      0.25F + (0.03F * static_cast<float>(index % 149)),
                                      0.1F + (0.05F * static_cast<float>(index % 37))},
                         .length = 2.0F,
                         .radius = 1.0F,
                         .species = {1.0F}});
  }
  using enum microsimulator::RateOp;
  simulation.set_rate_plan(microsimulator::RatePlan(
      1, 1, 0, {operation(signal, 0), operation(constant, 0, 0, 0.04F), operation(multiply, 0, 1)},
      {0}, {2}));
  return simulation;
}

void assert_close(const microsimulator::Simulation& actual,
                  const microsimulator::Simulation& expected) {
  assert(actual.time() == expected.time());
  const auto actual_cells = actual.cells();
  const auto expected_cells = expected.cells();
  assert(actual_cells.size() == expected_cells.size());
  for (std::size_t cell = 0; cell < actual_cells.size(); ++cell) {
    assert(std::abs(actual_cells[cell].length - expected_cells[cell].length) <= 2.0e-6F);
    for (std::size_t species = 0; species < actual_cells[cell].species.size(); ++species) {
      assert(std::abs(actual_cells[cell].species[species] -
                      expected_cells[cell].species[species]) <= 2.0e-5F);
    }
  }
  const auto actual_grid = actual.signal_levels();
  const auto expected_grid = expected.signal_levels();
  assert(actual_grid.size() == expected_grid.size());
  for (std::size_t index = 0; index < actual_grid.size(); ++index) {
    assert(std::abs(actual_grid[index] - expected_grid[index]) <= 1.0e-4F);
  }
}

void run_case(const microsimulator::Simulation& source, float dt) {
  const auto checkpoint = source.checkpoint();
  microsimulator::Simulation expected(checkpoint, microsimulator::Backend::cpu());
  expected.step(dt);

  microsimulator::test::for_each_backend_device([&](microsimulator::BackendKind backend,
                                                    std::uint32_t device_index) {
    microsimulator::Simulation candidate(checkpoint, {.kind = backend, .device_index = device_index});
    candidate.step(dt);
    assert_close(candidate, expected);
    assert(candidate.last_signal_solve_report().has_value());
    assert(candidate.last_signal_solve_report()->converged);
  });
}

void run_scan_boundaries(microsimulator::BackendKind backend, std::uint32_t device_index) {
  using namespace microsimulator;
  SignalGridSpec grid;
  grid.signal_count = 1;
  grid.diffusion = {0.0F};
  grid.spacing = {1.0F, 1.0F, 1.0F};
  for (const std::uint32_t sites : {1, 255, 256, 257}) {
    Simulation simulation({.backend = {.kind = backend, .device_index = device_index}});
    grid.shape = {.x = sites, .y = 1, .z = 1};
    simulation.configure_signal_grid(grid, std::vector<float>(sites, 0.0F));
    simulation.set_rate_plan(
        RatePlan(0, 1, 0, {operation(RateOp::constant, 0, 0, 1.0F)}, {}, {0}));
    simulation.step(0.25F);
    assert(simulation.signal_levels() == std::vector<float>(sites, 0.0F));
    CellInit cell;
    cell.position = grid.origin;
    simulation.add_cell(cell);
    simulation.step(0.25F);
    for (std::size_t index = 0; index < 256; ++index) {
      simulation.add_cell(cell);
    }
    simulation.step(0.25F);
    // A tent of radius 1.25 about the first site covers it and part of the
    // second, in shares of 0.64 to 0.18.
    const auto levels = simulation.signal_levels();
    const auto released = 258 * 0.25F;
    const auto first = sites == 1 ? 1.0F : 0.64F / 0.82F;
    assert(std::abs(levels[0] - (released * first)) <= 1.0e-5F * released);
    for (std::size_t site = 1; site < levels.size(); ++site) {
      const auto share = site == 1 ? 1.0F - first : 0.0F;
      assert(std::abs(levels[site] - (released * share)) <= 1.0e-5F * released);
    }
  }
}

}  // namespace

int main() {
  run_case(make_reference(), 0.5F);
  run_case(make_reference(true), 0.5F);
  run_case(make_crowded_reference(), 0.01F);
  run_case(make_buried_reference(), 0.05F);
  // The van Leer scheme with cells exchanging on the grid.
  const auto van_leer = microsimulator::SignalAdvectionKind::van_leer;
  run_case(make_reference(false, van_leer), 0.5F);
  run_case(make_reference(true, van_leer), 0.5F);
  microsimulator::test::for_each_backend_device(run_scan_boundaries);
  return 0;
}

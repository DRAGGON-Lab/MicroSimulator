#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

#include "backend_devices.hpp"
#include "core/simulation.hpp"
#include "microsimulator/threads.hpp"

namespace {

using microsimulator::Backend;
using microsimulator::CellRulePlan;
using microsimulator::RateInstruction;
using microsimulator::Simulation;

constexpr std::size_t cell_count = 513;

bool close(float actual, float expected) {
  return std::abs(actual - expected) <= 2.0e-5F + 2.0e-5F * std::abs(expected);
}

template <typename Exception, typename Function>
void expect_throws(Function&& function) {
  bool thrown = false;
  try {
    function();
  } catch (const Exception&) {
    thrown = true;
  }
  assert(thrown);
}

microsimulator::SignalGridSpec make_grid() {
  microsimulator::SignalGridSpec grid;
  grid.signal_count = 2;
  grid.shape = {.x = 12, .y = 10, .z = 4};
  grid.origin = {-1.0F, -1.0F, -1.0F};
  grid.spacing = {1.0F, 1.0F, 1.0F};
  grid.diffusion = {0.1F, 0.2F};
  // A wall of obstacle sites along the upper x face, which no cell reaches
  // into but whose neighbours' stencils drop it.
  grid.obstacles.assign(grid.site_count(), 0);
  for (std::uint32_t y = 0; y < grid.shape.y; ++y) {
    for (std::uint32_t z = 0; z < grid.shape.z; ++z) {
      grid.obstacles[(11 * grid.shape.y * grid.shape.z) + (y * grid.shape.z) + z] = 1;
    }
  }
  return grid;
}

Simulation make_simulation(Backend backend, bool with_grid) {
  Simulation simulation({.backend = backend,
                         .reserved_capacity = cell_count,
                         .species_count = 2,
                         .property_count = 2});
  if (with_grid) {
    const auto grid = make_grid();
    std::vector<float> levels(grid.level_count());
    for (std::size_t index = 0; index < levels.size(); ++index) {
      const auto site = index % grid.site_count();
      levels[index] = grid.obstacles[site] != 0 ? 0.0F : 0.25F + 0.003F * static_cast<float>(index % 211);
    }
    simulation.configure_signal_grid(grid, std::move(levels));
  }
  for (std::size_t index = 0; index < cell_count; ++index) {
    const auto unit = static_cast<float>(index);
    microsimulator::CellInit cell;
    cell.position = {0.25F + 0.017F * unit, 0.5F + 0.013F * static_cast<float>(index % 487),
                     0.1F + 0.003F * static_cast<float>(index % 301)};
    cell.direction = {1.0F, 0.01F * static_cast<float>(index % 7), 0.0F};
    cell.length = 2.0F + 0.004F * unit;
    cell.radius = 0.4F + 0.0002F * unit;
    cell.growth_rate = 0.5F + 0.001F * unit;
    cell.cell_type = static_cast<std::int32_t>(index % 3);
    cell.species = {0.2F + 0.002F * unit, 1.5F - 0.001F * unit};
    cell.properties = {3.0F + 0.002F * unit, static_cast<float>(index % 5)};
    simulation.add_cell(cell);
  }
  return simulation;
}

RateInstruction operation(microsimulator::RateOp op, std::uint32_t first = 0,
                          std::uint32_t second = 0, std::uint32_t third = 0, float value = 0.0F) {
  return {.operation = op, .first = first, .second = second, .third = third, .value = value};
}

// A plan that uses every operation a cell rule may. With a grid it samples
// both signals; without one it reads a constant in their place.
CellRulePlan make_plan(bool with_grid) {
  using enum microsimulator::RateOp;
  std::vector<RateInstruction> instructions{
      operation(species, 0),                          // 0
      operation(species, 1),                          // 1
      operation(property, 0),                         // 2
      operation(property, 1),                         // 3
      with_grid ? operation(signal, 0) : operation(constant, 0, 0, 0, 0.75F),  // 4
      with_grid ? operation(signal, 1) : operation(constant, 0, 0, 0, 0.5F),   // 5
      operation(constant, 0, 0, 0, 2.0F),             // 6
      operation(position_x),                          // 7
      operation(position_y),                          // 8
      operation(position_z),                          // 9
      operation(cell_length),                         // 10
      operation(cell_radius),                         // 11
      operation(growth_rate),                         // 12
      operation(cell_type),                           // 13
      operation(cell_volume),                         // 14
      operation(cell_surface_area),                   // 15
      operation(add, 4, 6),                           // 16
      operation(divide, 4, 16),                       // 17: a Monod response
      operation(greater, 10, 2),                      // 18: longer than its target
      operation(subtract, 7, 8),                      // 19
      operation(multiply, 19, 9),                     // 20
      operation(power, 11, 6),                        // 21
      operation(minimum, 0, 1),                       // 22
      operation(maximum, 0, 1),                       // 23
      operation(negate, 12),                          // 24
      operation(exponential, 24),                     // 25
      operation(logarithm, 14),                       // 26
      operation(less, 7, 8),                          // 27
      operation(less_equal, 3, 6),                    // 28
      operation(greater_equal, 13, 6),                // 29
      operation(equal, 13, 3),                        // 30
      operation(select, 29, 15, 5),                   // 31
      operation(add, 20, 21),                         // 32
      operation(add, 22, 23),                         // 33
      operation(add, 25, 26),                         // 34
      operation(add, 27, 28),                         // 35
      operation(add, 30, 31),                         // 36
  };
  return CellRulePlan(2, with_grid ? 2 : 0, 2, std::move(instructions),
                      {17, 18, 32, 33, 34, 35, 36});
}

void test_backend(Backend backend, bool with_grid) {
  auto reference = make_simulation(Backend::cpu(), with_grid);
  auto simulation = make_simulation(backend, with_grid);
  const auto plan = make_plan(with_grid);
  const auto expected = reference.evaluate_cell_rules(plan);
  const auto actual = simulation.evaluate_cell_rules(plan);
  assert(expected.size() == cell_count * plan.outputs().size());
  assert(actual.size() == expected.size());
  for (std::size_t index = 0; index < expected.size(); ++index) {
    assert(std::isfinite(actual[index]));
    assert(close(actual[index], expected[index]));
  }
  // A backend repeats its own result exactly, and evaluating changes nothing.
  assert(simulation.evaluate_cell_rules(plan) == actual);
  const auto before = reference.checkpoint();
  static_cast<void>(reference.evaluate_cell_rules(plan));
  const auto after = reference.checkpoint();
  assert(before.world.cells.size() == after.world.cells.size());
  for (std::size_t index = 0; index < before.world.cells.size(); ++index) {
    assert(before.world.cells[index].species == after.world.cells[index].species);
    assert(before.world.cells[index].growth_rate == after.world.cells[index].growth_rate);
  }

  // The division flag is exact on every backend: it compares two stored values.
  const auto outputs = plan.outputs().size();
  for (std::size_t cell = 0; cell < cell_count; ++cell) {
    assert(actual[(cell * outputs) + 1] == expected[(cell * outputs) + 1]);
  }
}

void test_rejections(Backend backend) {
  using enum microsimulator::RateOp;
  expect_throws<std::invalid_argument>(
      [] { static_cast<void>(CellRulePlan(0, 0, 0, {operation(cell_volume_change_rate)}, {0})); });
  expect_throws<std::invalid_argument>(
      [] { static_cast<void>(CellRulePlan(0, 0, 1, {operation(property, 1)}, {0})); });
  expect_throws<std::invalid_argument>(
      [] { static_cast<void>(CellRulePlan(0, 0, 0, {operation(signal, 0)}, {0})); });

  auto simulation = make_simulation(backend, true);
  // A plan made for other channel counts.
  expect_throws<std::invalid_argument>([&] {
    static_cast<void>(
        simulation.evaluate_cell_rules(CellRulePlan(1, 2, 2, {operation(constant)}, {0})));
  });
  // The logarithm of a negative number is not finite.
  expect_throws<std::domain_error>([&] {
    static_cast<void>(simulation.evaluate_cell_rules(CellRulePlan(
        2, 2, 2, {operation(constant, 0, 0, 0, -1.0F), operation(logarithm, 0)}, {1})));
  });
  // A cell with no fluid near it reads no signal.
  Simulation walled({.backend = backend});
  auto grid = make_grid();
  grid.obstacles.assign(grid.site_count(), 1);
  walled.configure_signal_grid(grid, std::vector<float>(grid.level_count(), 0.0F));
  walled.add_cell({.position = {2.0F, 2.0F, 0.5F}});
  assert(walled.evaluate_cell_rules(CellRulePlan(0, 2, 0, {operation(signal, 0)}, {0})) ==
         std::vector<float>{0.0F});
  // A plan that samples no signal runs there all the same.
  const auto constant_value = walled.evaluate_cell_rules(
      CellRulePlan(0, 2, 0, {operation(constant, 0, 0, 0, 4.0F)}, {0}));
  assert(constant_value == std::vector<float>{4.0F});

  // No cells and no outputs are both empty results.
  Simulation empty({.backend = backend});
  assert(empty.evaluate_cell_rules(CellRulePlan(0, 0, 0, {operation(constant)}, {0})).empty());
  assert(simulation.evaluate_cell_rules(CellRulePlan(2, 2, 2, {}, {})).empty());
}

// What a cell reads falls in a line as its center goes into a wall.
void test_wall(Backend backend) {
  auto grid = make_grid();
  grid.obstacles.assign(grid.site_count(), 0);
  // The upper half of the grid in x is wall, past x = 4.5.
  for (std::size_t site = 6 * grid.shape.y * grid.shape.z; site < grid.site_count(); ++site) {
    grid.obstacles[site] = 1;
  }
  std::vector<float> levels(grid.level_count(), 0.0F);
  for (std::size_t index = 0; index < levels.size(); ++index) {
    levels[index] = grid.obstacles[index % grid.site_count()] != 0 ? 0.0F : 8.0F;
  }
  Simulation simulation({.backend = backend});
  simulation.configure_signal_grid(grid, std::move(levels));
  simulation.add_box_constraint({.center = {8.5F, 3.5F, 0.5F}, .half_extents = {4.0F, 9.0F, 9.0F}});
  for (const auto x : {4.0F, 4.5F, 4.75F, 5.0F, 5.25F, 5.5F, 7.0F}) {
    simulation.add_cell({.position = {x, 2.0F, 0.5F}, .length = 2.0F, .radius = 1.0F});
  }
  const auto read = simulation.evaluate_cell_rules(
      CellRulePlan(0, 2, 0, {operation(microsimulator::RateOp::signal, 0)}, {0}));
  const std::vector<float> expected{8.0F, 8.0F, 6.0F, 4.0F, 2.0F, 0.0F, 0.0F};
  for (std::size_t cell = 0; cell < expected.size(); ++cell) {
    assert(close(read[cell], expected[cell]));
  }
}

void test_cpu_thread_invariance() {
  auto simulation = make_simulation(Backend::cpu(), true);
  const auto plan = make_plan(true);
  microsimulator::set_cpu_thread_count(1);
  const auto single = simulation.evaluate_cell_rules(plan);
  microsimulator::set_cpu_thread_count(7);
  const auto several = simulation.evaluate_cell_rules(plan);
  microsimulator::set_cpu_thread_count(0);
  assert(single == several);
}

}  // namespace

int main() {
  test_cpu_thread_invariance();
  microsimulator::test::for_each_backend_device(
      [](microsimulator::BackendKind kind, std::uint32_t device_index) {
        const Backend backend{.kind = kind, .device_index = device_index};
        test_backend(backend, true);
        test_backend(backend, false);
        test_rejections(backend);
        test_wall(backend);
      });
  return 0;
}

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

#include "backend_devices.hpp"
#include "core/random.hpp"
#include "core/simulation.hpp"
#include "microsimulator/threads.hpp"

namespace {

using microsimulator::Backend;
using microsimulator::CellRulePlan;
using microsimulator::RateInstruction;
using microsimulator::RateOp;
using microsimulator::ReactionPlan;
using microsimulator::Simulation;

constexpr std::size_t cell_count = 513;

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

RateInstruction operation(RateOp op, std::uint32_t first = 0, std::uint32_t second = 0,
                          std::uint32_t third = 0, float value = 0.0F) {
  return {.operation = op, .first = first, .second = second, .third = third, .value = value};
}

// Cells that differ in their signal, their species, and their type, which a
// property that no reaction changes stands beside.
Simulation make_simulation(Backend backend) {
  Simulation simulation({.backend = backend,
                         .reserved_capacity = cell_count,
                         .species_count = 1,
                         .property_count = 3});
  microsimulator::SignalGridSpec grid;
  grid.signal_count = 1;
  grid.shape = {.x = 9, .y = 9, .z = 1};
  grid.spacing = {1.0F, 1.0F, 1.0F};
  grid.diffusion = {0.0F};
  std::vector<float> levels(grid.level_count());
  for (std::size_t site = 0; site < levels.size(); ++site) {
    levels[site] = 0.25F * static_cast<float>(site % 9);
  }
  simulation.configure_signal_grid(grid, std::move(levels));
  for (std::size_t index = 0; index < cell_count; ++index) {
    simulation.add_cell({.position = {0.25F * static_cast<float>(index % 32),
                                      0.25F * static_cast<float>((index / 32) % 32), 0.0F},
                         .cell_type = static_cast<std::int32_t>(index % 2),
                         .species = {0.5F * static_cast<float>(index % 5)},
                         .properties = {static_cast<float>(index % 7), 0.0F,
                                        7.5F + static_cast<float>(index)}});
  }
  return simulation;
}

// Molecules made at a rate that the signal and the species set, which pair
// where the cell is of type one, and whose pairs fall apart into nothing.
// Reading the last property last keeps its instruction after one that changes.
ReactionPlan make_plan(float production) {
  std::vector<RateInstruction> program{
      operation(RateOp::property, 0),                     // 0
      operation(RateOp::signal, 0),                       // 1
      operation(RateOp::species, 0),                      // 2
      operation(RateOp::constant, 0, 0, 0, production),   // 3
      operation(RateOp::add, 1, 2),                       // 4
      operation(RateOp::multiply, 3, 4),                  // 5: made
      operation(RateOp::constant, 0, 0, 0, 1.0F),         // 6
      operation(RateOp::subtract, 0, 6),                  // 7
      operation(RateOp::multiply, 0, 7),                  // 8
      operation(RateOp::cell_type),                       // 9
      operation(RateOp::multiply, 9, 8),                  // 10: paired
      operation(RateOp::property, 1),                     // 11
      operation(RateOp::property, 2),                     // 12
      operation(RateOp::less, 6, 12),                     // 13
      operation(RateOp::multiply, 11, 13),                // 14: parted
  };
  return ReactionPlan(CellRulePlan(1, 1, 3, std::move(program), {5, 10, 14, 0}),
                      {{{.property = 0, .amount = 1.0F}},
                       {{.property = 0, .amount = -2.0F}, {.property = 1, .amount = 1.0F}},
                       {{.property = 1, .amount = -1.0F}},
                       {{.property = 0, .amount = -1.0F}}});
}

std::vector<std::uint64_t> make_streams(std::size_t count, std::uint64_t step) {
  std::vector<std::uint64_t> streams;
  for (std::size_t cell = 0; cell < count; ++cell) {
    streams.push_back(microsimulator::detail::mix((std::uint64_t{step} << 32U) + cell));
  }
  return streams;
}

std::vector<float> counts(const Simulation& simulation) {
  std::vector<float> held;
  for (const auto& cell : simulation.cells()) {
    held.insert(held.end(), cell.properties.begin(), cell.properties.end());
  }
  return held;
}

void test_order() {
  const auto plan = make_plan(2.0F);
  // What no reaction changes comes first: the signal, the species, the type,
  // the third property, and what is worked out from them alone.
  assert(plan.first_changing() == 9);
  const auto instructions = plan.propensities().instructions();
  for (std::size_t index = 0; index < plan.first_changing(); ++index) {
    assert(instructions[index].operation != RateOp::property || instructions[index].first == 2);
  }
}

// A backend plays the same reactions out as the CPU, molecule for molecule,
// whether one launch holds them all or the step takes many.
void test_backend(Backend backend) {
  for (const float production : {2.0F, 4000.0F}) {
    auto reference = make_simulation(Backend::cpu());
    auto simulation = make_simulation(backend);
    const auto plan = make_plan(production);
    const auto before = counts(reference);
    for (std::uint64_t step = 0; step < 4; ++step) {
      const auto streams = make_streams(cell_count, step);
      reference.advance_reactions(plan, streams, 0.5F);
      simulation.advance_reactions(plan, streams, 0.5F);
    }
    const auto expected = counts(reference);
    const auto actual = counts(simulation);
    assert(expected != before);
    std::size_t different = 0;
    for (std::size_t entry = 0; entry < expected.size(); ++entry) {
      assert(actual[entry] >= 0.0F);
      different += actual[entry] != expected[entry] ? 1 : 0;
    }
    // A draw that falls within rounding of a boundary may choose otherwise.
    assert(different <= (production > 100.0F ? expected.size() / 50 : 0));
  }
}

void test_edges(Backend backend) {
  auto simulation = make_simulation(backend);
  const auto plan = make_plan(2.0F);
  const auto streams = make_streams(cell_count, 0);
  const auto before = counts(simulation);
  simulation.advance_reactions(plan, streams, 0.0F);
  simulation.advance_reactions({}, streams, 1.0F);
  assert(counts(simulation) == before);

  expect_throws<std::invalid_argument>(
      [&] { simulation.advance_reactions(plan, make_streams(3, 0), 1.0F); });
  expect_throws<std::invalid_argument>([&] { simulation.advance_reactions(plan, streams, -1.0F); });
  // More reactions than a step plays out, and a propensity that is no number.
  expect_throws<std::domain_error>(
      [&] { simulation.advance_reactions(make_plan(1.0e8F), streams, 1.0F); });
  const ReactionPlan undefined(
      CellRulePlan(1, 1, 3,
                   {operation(RateOp::constant, 0, 0, 0, -1.0F), operation(RateOp::logarithm, 0)},
                   {1}),
      {{{.property = 0, .amount = 1.0F}}});
  expect_throws<std::domain_error>([&] { simulation.advance_reactions(undefined, streams, 1.0F); });
  // A count that binary32 no longer adds one to.
  const ReactionPlan large(
      CellRulePlan(1, 1, 3, {operation(RateOp::constant, 0, 0, 0, 100.0F)}, {0}),
      {{{.property = 0, .amount = 8388608.0F}}});
  expect_throws<std::domain_error>([&] { simulation.advance_reactions(large, streams, 1.0F); });
  assert(counts(simulation) == before);

  Simulation empty({.backend = backend, .property_count = 1});
  empty.advance_reactions(
      ReactionPlan(CellRulePlan(0, 0, 1, {operation(RateOp::constant, 0, 0, 0, 1.0F)}, {0}),
                   {{{.property = 0, .amount = 1.0F}}}),
      {}, 1.0F);
}

// The rates of species and of what a cell releases read its properties.
void test_rates_read_properties(Backend backend) {
  Simulation simulation({.backend = backend, .species_count = 1, .property_count = 2});
  microsimulator::SignalGridSpec grid;
  grid.signal_count = 1;
  grid.shape = {.x = 1, .y = 1, .z = 1};
  grid.spacing = {1.0F, 1.0F, 1.0F};
  grid.diffusion = {0.0F};
  simulation.configure_signal_grid(grid, {0.0F});
  for (const float held : {3.0F, 5.0F}) {
    simulation.add_cell({.growth_rate = 0.0F, .species = {1.0F}, .properties = {0.0F, held}});
  }
  simulation.set_rate_plan(
      microsimulator::RatePlan(1, 1, 2, {operation(RateOp::property, 1)}, {0}, {0}));
  simulation.step(0.5F);
  const auto cells = simulation.cells();
  assert(cells[0].species[0] == 2.5F);
  assert(cells[1].species[0] == 3.5F);
  assert(simulation.signal_levels()[0] == 4.0F);

  expect_throws<std::invalid_argument>([&] {
    simulation.set_rate_plan(
        microsimulator::RatePlan(1, 0, 3, {operation(RateOp::property, 2)}, {0}, {}));
  });
}

void test_plans() {
  const CellRulePlan one(0, 0, 1, {operation(RateOp::constant)}, {0});
  expect_throws<std::invalid_argument>([&] { static_cast<void>(ReactionPlan(one, {})); });
  expect_throws<std::invalid_argument>([&] {
    static_cast<void>(ReactionPlan(one, {{{.property = 1, .amount = 1.0F}}}));
  });
  expect_throws<std::invalid_argument>([&] {
    static_cast<void>(ReactionPlan(one, {{{.property = 0, .amount = 0.5F}}}));
  });
}

void test_cpu_thread_invariance() {
  const auto run = [](std::size_t threads) {
    microsimulator::set_cpu_thread_count(threads);
    auto simulation = make_simulation(Backend::cpu());
    simulation.advance_reactions(make_plan(20.0F), make_streams(cell_count, 0), 1.0F);
    microsimulator::set_cpu_thread_count(0);
    return counts(simulation);
  };
  assert(run(1) == run(7));
}

}  // namespace

int main() {
  test_order();
  test_plans();
  test_cpu_thread_invariance();
  microsimulator::test::for_each_backend_device(
      [](microsimulator::BackendKind kind, std::uint32_t device_index) {
        const Backend backend{.kind = kind, .device_index = device_index};
        test_backend(backend);
        test_edges(backend);
        test_rates_read_properties(backend);
      });
  return 0;
}

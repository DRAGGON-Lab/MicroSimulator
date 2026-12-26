#include <cassert>
#include <cmath>
#include <stdexcept>
#include <vector>

#include "core/simulation.hpp"

namespace {

bool close(float left, float right, float tolerance = 1.0e-6F) {
  return std::abs(left - right) <= tolerance;
}

microsimulator::SignalGridSpec grid_spec(microsimulator::GridShape shape,
                                         microsimulator::Vec3 spacing = {1.0F, 1.0F, 1.0F},
                                         float diffusion = 0.0F) {
  microsimulator::SignalGridSpec spec;
  spec.signal_count = 1;
  spec.shape = shape;
  spec.spacing = spacing;
  spec.diffusion = {diffusion};
  return spec;
}

microsimulator::RateInstruction constant(float value) {
  return {.operation = microsimulator::RateOp::constant, .value = value};
}

microsimulator::RateInstruction signal(std::uint32_t index) {
  return {.operation = microsimulator::RateOp::signal, .first = index};
}

template <typename Exception, typename Function>
void assert_throws(Function&& function) {
  bool rejected = false;
  try {
    function();
  } catch (const Exception&) {
    rejected = true;
  }
  assert(rejected);
}

void test_sample_and_scatter_share_weights() {
  microsimulator::Simulation simulation(
      {.backend = microsimulator::Backend::cpu(), .reserved_capacity = 1, .species_count = 1});
  simulation.configure_signal_grid(grid_spec({2, 2, 2}, {2.0F, 1.0F, 1.0F}),
                                   std::vector<float>(8, 4.0F));
  microsimulator::CellInit cell;
  cell.position = {1.0F, 0.5F, 0.5F};
  cell.growth_rate = 0.0F;
  cell.species = {10.0F};
  const auto id = simulation.add_cell(cell);
  simulation.set_rate_plan(
      microsimulator::RatePlan(1, 1, 0, {signal(0), constant(-2.0F)}, {0}, {1}));

  simulation.step(0.5F);

  assert(close(simulation.cell(id).species[0], 12.0F));
  float grid_amount = 0.0F;
  for (const auto level : simulation.signal_levels()) {
    assert(close(level, 3.9375F));
    grid_amount += level * 2.0F;
  }
  assert(close(grid_amount, 63.0F));
}

void test_old_grid_sampling_follows_post_growth_dilution() {
  microsimulator::Simulation simulation(
      {.backend = microsimulator::Backend::cpu(), .reserved_capacity = 1, .species_count = 1});
  simulation.configure_signal_grid(grid_spec({3, 1, 1}, {1.0F, 1.0F, 1.0F}, 1.0F),
                                   {0.0F, 2.0F, 0.0F});
  microsimulator::CellInit cell;
  cell.position = {1.0F, 0.0F, 0.0F};
  cell.length = 2.0F;
  cell.radius = 0.5F;
  cell.growth_rate = 1.0F;
  cell.species = {4.0F};
  const auto id = simulation.add_cell(cell);
  simulation.set_rate_plan(
      microsimulator::RatePlan(1, 1, 0, {signal(0), constant(0.0F)}, {0}, {1}));

  simulation.step(0.25F);

  assert(close(simulation.cell(id).length, 2.75F));
  // The cell's tent has radius 1.25, so the middle site weighs 0.64 and its
  // neighbors, which hold nothing, 0.18 each.
  assert(close(simulation.cell(id).species[0], (4.0F * 3.0F / 3.75F) + (0.25F * 2.0F * 0.64F)));
  const auto levels = simulation.signal_levels();
  assert(close(levels[0], 2.0F / 7.0F, 1.0e-5F));
  assert(close(levels[1], 10.0F / 7.0F, 1.0e-5F));
  assert(close(levels[2], 2.0F / 7.0F, 1.0e-5F));
}

void test_implicit_step_includes_coupled_sources() {
  microsimulator::Simulation simulation(
      {.backend = microsimulator::Backend::cpu(), .reserved_capacity = 1});
  auto spec = grid_spec({1, 1, 1});
  simulation.configure_signal_grid(spec, {1.0F});
  microsimulator::CellInit cell;
  cell.growth_rate = 0.0F;
  simulation.add_cell(cell);
  simulation.set_rate_plan(microsimulator::RatePlan(0, 1, 0, {constant(2.0F)}, {}, {0}));

  simulation.step(1.0F);

  assert(close(simulation.signal_levels()[0], 3.0F));
  assert(simulation.last_signal_solve_report().has_value());
  assert(simulation.last_signal_solve_report()->converged);
}

void test_invalid_position_is_rejected_before_growth() {
  microsimulator::Simulation simulation(
      {.backend = microsimulator::Backend::cpu(), .reserved_capacity = 1, .species_count = 1});
  simulation.configure_signal_grid(grid_spec({2, 1, 1}), {1.0F, 1.0F});
  microsimulator::CellInit cell;
  cell.position = {2.0F, 0.0F, 0.0F};
  cell.length = 2.0F;
  cell.growth_rate = 1.0F;
  cell.species = {3.0F};
  const auto id = simulation.add_cell(cell);
  simulation.set_rate_plan(microsimulator::RatePlan(1, 1, 0, {constant(0.0F)}, {0}, {0}));

  assert_throws<std::out_of_range>([&] { simulation.step(0.25F); });
  assert(close(simulation.cell(id).length, 2.0F));
  assert(close(simulation.cell(id).species[0], 3.0F));
  assert(simulation.signal_levels() == std::vector<float>({1.0F, 1.0F}));
  assert(simulation.time() == 0.0);
}

void test_signal_inputs_are_reserved_for_coupled_plans() {
  assert_throws<std::invalid_argument>(
      [&] { static_cast<void>(microsimulator::RatePlan(1, 0, 0, {signal(0)}, {0}, {})); });
  assert_throws<std::invalid_argument>(
      [&] { static_cast<void>(microsimulator::RatePlan(1, 1, 0, {signal(1)}, {0}, {0})); });
}

}  // namespace

int main() {
  test_sample_and_scatter_share_weights();
  test_old_grid_sampling_follows_post_growth_dilution();
  test_implicit_step_includes_coupled_sources();
  test_invalid_position_is_rejected_before_growth();
  test_signal_inputs_are_reserved_for_coupled_plans();
  return 0;
}

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <source_location>
#include <stdexcept>
#include <vector>

#include "core/signal_jacobi.hpp"
#include "core/simulation.hpp"
#include "microsimulator/signals.hpp"
#include "uniform_flow.hpp"

namespace {

microsimulator::SignalGridSpec line_spec(std::uint32_t length) {
  microsimulator::SignalGridSpec spec;
  spec.signal_count = 1;
  spec.shape = {.x = length, .y = 1, .z = 1};
  spec.diffusion = {1.0F};
  return spec;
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

void assert_close(float actual, float expected,
                  const std::source_location location = std::source_location::current()) {
  if (std::abs(actual - expected) > 1.0e-6F)
    std::fprintf(stderr, "line %u: actual %.9g, expected %.9g\n", location.line(), actual,
                 expected);
  assert(std::abs(actual - expected) <= 1.0e-6F);
}

std::vector<float> rates_of(const microsimulator::SignalGrid& grid) {
  std::vector<float> rates;
  microsimulator::signal_grid_rates(grid, grid.levels(), rates);
  return rates;
}

// A solve of a field of one, whose residual falls by half each sweep and then
// stays at `stall` rounding floors, in a grid whose largest level is `level`.
microsimulator::SignalSolveReport stalled_solve(float stall, std::uint32_t batch, float level) {
  constexpr auto floor = std::numeric_limits<float>::epsilon();
  auto residual = 1.0F;
  const microsimulator::detail::SignalJacobiOperations operations{
      .initial_residual = [&] { return residual; },
      .right_hand_side_size = [] { return 1.0F; },
      .level_size = [&] { return level; },
      .operator_scale = 1.0F,
      .begin_sweeps = [] {},
      .sweep_batch =
          [&](std::uint32_t count, float threshold) {
            microsimulator::detail::SignalSweepBatch taken;
            while (taken.iterations < count && residual > threshold) {
              residual = std::max(0.5F * residual, stall * floor);
              ++taken.iterations;
            }
            taken.residual = residual;
            return taken;
          },
      .batch = batch,
  };
  return microsimulator::detail::solve_signal_jacobi(
      operations, {.max_iterations = 1000, .tolerance = 1.0e-12F}, 1.0F);
}

}  // namespace

int main() {
  for (const std::uint32_t batch : {1U, 16U}) {
    // A residual that reaches the floor ends the solve there, one that rounding
    // holds just above it ends it once it stops falling, and one held well
    // above it is a solve that failed, unless the levels round by more.
    const auto reached = stalled_solve(0.5F, batch, 1.0F);
    assert(reached.converged && reached.iterations < 30);
    const auto held = stalled_solve(2.0F, batch, 1.0F);
    assert(held.converged && held.iterations > 64 && held.iterations < 120);
    const auto failed = stalled_solve(8.0F, batch, 1.0F);
    assert(!failed.converged && failed.iterations == 1000);
    const auto lost = stalled_solve(8.0F, batch, 10.0F);
    assert(lost.converged && lost.iterations > 64 && lost.iterations < 120);
  }
  {
    // A column of four sites with a reservoir below it. The step carries the
    // diffusive flux D (b - c) / h and the advective flux u b of the levels
    // after the step through the face's area, for the step's length.
    microsimulator::SignalGridSpec spec;
    spec.signal_count = 1;
    spec.shape = {.x = 1, .y = 4, .z = 1};
    spec.spacing = {2.0F, 0.5F, 3.0F};
    spec.diffusion = {0.3F};
    spec.y_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {2.0F}};
    spec.y_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
    spec.velocity_field = uniform_flow(spec, {0.0F, 0.25F, 0.0F});
    const std::vector<float> after(4, 0.5F);
    const auto offsets = microsimulator::signal_boundary_region_offsets(spec);
    assert((offsets == std::array<std::size_t, 6>{0, 1, 2, 3, 4, 5}));
    assert(microsimulator::signal_boundary_region_count(spec) == 6);
    const auto amounts = microsimulator::signal_boundary_amounts(spec, after, 0.1F);
    assert(amounts.size() == 6);
    const double area = 2.0 * 3.0;
    assert(std::abs(amounts[2] - (0.1 * area * ((0.3 * (2.0 - 0.5) / 0.5) + (0.25 * 2.0)))) <
           1.0e-7);
    // The upper face loses what diffuses to its empty reservoir and what the
    // flow carries out at the level inside.
    assert(std::abs(amounts[3] - (0.1 * area * ((0.3 * (0.0 - 0.5) / 0.5) - (0.25 * 0.5)))) <
           1.0e-7);
    assert(amounts[0] == 0.0 && amounts[1] == 0.0 && amounts[4] == 0.0 && amounts[5] == 0.0);
  }
  {
    auto spec = line_spec(1);
    spec.diffusion = {0.0F};
    spec.reaction = microsimulator::SignalGridAffineReaction{
        .source_rates = {2.0F},
        .loss_rates = {0.5F},
    };
    microsimulator::SignalGrid grid(spec, {1.0F});
    const auto report = microsimulator::advance_signal_grid_cpu(grid, 1.0F);
    assert(report.converged);
    assert_close(grid.levels()[0], 2.0F);
  }

  {
    auto invalid = line_spec(2);
    invalid.reaction = microsimulator::SignalGridAffineReaction{
        .source_rates = {1.0F},
        .loss_rates = {0.0F, 0.0F},
    };
    assert_throws<std::invalid_argument>([&] { invalid.validate(); });
    invalid.reaction->source_rates = {1.0F, -1.0F};
    assert_throws<std::invalid_argument>([&] { invalid.validate(); });
    invalid.reaction->source_rates = {1.0F, 1.0F};
    invalid.reaction->loss_rates = {0.0F, -1.0F};
    assert_throws<std::invalid_argument>([&] { invalid.validate(); });
  }

  {
    auto spec = line_spec(3);
    spec.solver.tolerance = 1.0e-6F;
    microsimulator::SignalGrid grid(spec, {0.0F, 1.0F, 0.0F});
    const auto report = microsimulator::advance_signal_grid_cpu(grid, 1.0F);
    assert(report.converged);
    assert(report.iterations > 0);
    assert(report.residual <= 1.0e-6F);
    assert_close(grid.levels()[0], 0.25F);
    assert_close(grid.levels()[1], 0.5F);
    assert_close(grid.levels()[2], 0.25F);
  }

  {
    auto spec = line_spec(9);
    spec.solver.max_iterations = 1;
    spec.solver.tolerance = 1.0e-12F;
    microsimulator::SignalGrid grid(spec, {0.0F, 0.0F, 0.0F, 0.0F, 1.0F, 0.0F, 0.0F, 0.0F, 0.0F});
    const auto result = microsimulator::signal_grid_implicit_candidate(grid, 2.0F);
    assert(!result.report.converged);
    assert(result.report.iterations == 1);
    assert_throws<std::runtime_error>(
        [&] { static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 2.0F)); });
  }

  {
    auto spec = line_spec(2);
    spec.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_lower.values = {2.0F};
    microsimulator::SignalGrid grid(spec, {0.0F, 0.0F});
    static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.25F));
    assert(std::abs(grid.levels()[0] - (0.5F / 1.45F)) <= 1.0e-5F);
    assert(std::abs(grid.levels()[1] - (0.1F / 1.45F)) <= 1.0e-5F);
  }

  {
    auto spec = line_spec(4);
    spec.diffusion = {0.0F};
    spec.velocity_field = uniform_flow(spec, {1.0F, 0.0F, 0.0F});
    microsimulator::SignalGrid grid(spec, {0.0F, 0.0F, 0.0F, 1.0F});
    static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.5F));
    assert_close(grid.levels()[0], 0.0F);
    assert_close(grid.levels()[1], 0.0F);
    assert_close(grid.levels()[2], 0.0F);
    assert_close(grid.levels()[3], 1.0F);
  }

  {
    microsimulator::SignalGridSpec spec;
    spec.signal_count = 1;
    spec.shape = {.x = 2, .y = 2, .z = 2};
    spec.diffusion = {0.0F};
    microsimulator::SignalGrid grid(spec, {0.0F, 1.0F, 2.0F, 3.0F, 4.0F, 5.0F, 6.0F, 7.0F});
    assert_close(grid.sample({0.5F, 0.5F, 0.5F})[0], 3.5F);
    assert_close(grid.sample({1.0F, 1.0F, 1.0F})[0], 7.0F);
    assert_throws<std::out_of_range>([&] { static_cast<void>(grid.sample({1.01F, 0.0F, 0.0F})); });

    microsimulator::SignalGrid reduced(line_spec(2), {2.0F, 4.0F});
    assert_close(reduced.sample({0.5F, 99.0F, -37.0F})[0], 3.0F);
  }

  {
    auto invalid = line_spec(3);
    invalid.diffusion = {-1.0F};
    assert_throws<std::invalid_argument>([&] { invalid.validate(); });
  }

  {
    microsimulator::Simulation simulation;
    const auto spec = line_spec(3);
    simulation.configure_signal_grid(spec, {0.0F, 1.0F, 0.0F});
    assert(simulation.has_signal_grid());
    assert(simulation.signal_count() == 1);
    simulation.step(1.0F);
    assert(std::abs(simulation.signal_levels()[0] - 0.25F) <= 1.0e-5F);
    assert(simulation.time() == 1.0);
    const auto checkpoint = simulation.checkpoint();
    assert(checkpoint.signal_grid.has_value());
    assert(checkpoint.signal_grid->levels == simulation.signal_levels());

    microsimulator::Simulation restored(checkpoint, microsimulator::Backend::cpu());
    assert(restored.signal_levels() == simulation.signal_levels());
    assert(std::abs(restored.sample_signals({1.0F, 0.0F, 0.0F})[0] - 0.5F) <= 1.0e-5F);

    microsimulator::CellInit cell;
    restored.add_cell(cell);
    assert_throws<std::logic_error>([&] { restored.configure_signal_grid(spec); });
  }

  {
    auto spec = line_spec(3);
    spec.obstacles = {0, 1, 0};
    spec.velocity_field = uniform_flow(spec, {0.5F, 0.0F, 0.0F});
    microsimulator::SignalGrid grid(spec, {1.0F, 0.0F, 0.5F});
    static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.25F));
    assert_close(grid.levels()[0], 1.0F);
    assert_close(grid.levels()[1], 0.0F);
    assert_close(grid.levels()[2], 0.5F);
  }

  {
    auto spec = line_spec(4);
    spec.obstacles = {0, 0, 1, 0};
    microsimulator::SignalGrid grid(spec, {2.0F, 0.0F, 0.0F, 5.0F});
    static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.25F));
    assert(std::abs(grid.levels()[0] - (5.0F / 3.0F)) <= 1.0e-5F);
    assert(std::abs(grid.levels()[1] - (1.0F / 3.0F)) <= 1.0e-5F);
    assert(grid.levels()[2] == 0.0F);
    assert(std::abs(grid.levels()[3] - 5.0F) <= 1.0e-5F);
  }

  {
    auto spec = line_spec(4);
    spec.obstacles = {0, 0, 1, 0};
    microsimulator::SignalGrid grid(spec, {2.0F, 0.0F, 0.0F, 5.0F});
    const auto report = microsimulator::advance_signal_grid_cpu(grid, 1.0F);
    assert(report.converged);
    assert(std::abs(grid.levels()[0] + grid.levels()[1] - 2.0F) <= 1.0e-4F);
    assert(grid.levels()[2] == 0.0F);
    assert(std::abs(grid.levels()[3] - 5.0F) <= 1.0e-4F);
  }

  {
    auto spec = line_spec(2);
    spec.obstacles = {0, 1};
    microsimulator::SignalGrid grid(spec, {3.0F, 0.0F});
    assert_close(grid.sample({0.5F, 0.0F, 0.0F})[0], 3.0F);
    assert_throws<std::invalid_argument>(
        [&] { static_cast<void>(grid.sample({1.0F, 0.0F, 0.0F})); });
  }

  {
    auto invalid = line_spec(2);
    invalid.obstacles = {1};
    assert_throws<std::invalid_argument>([&] { invalid.validate(); });
    invalid.obstacles = {0, 2};
    assert_throws<std::invalid_argument>([&] { invalid.validate(); });
    invalid.obstacles = {0, 1};
    invalid.validate();
    assert_throws<std::invalid_argument>(
        [&] { microsimulator::SignalGrid grid(invalid, {0.0F, 1.0F}); });
    invalid.reaction = microsimulator::SignalGridAffineReaction{
        .source_rates = {0.0F, 1.0F},
        .loss_rates = {0.0F, 0.0F},
    };
    assert_throws<std::invalid_argument>([&] { invalid.validate(); });
  }

  {
    auto spec = line_spec(3);
    spec.diffusion = {0.0F};
    spec.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_lower.values = {2.0F};
    spec.x_upper.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_upper.values = {0.0F};
    spec.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = {1.0F, 1.0F, 1.0F, 1.0F},
        .y_faces = std::vector<float>(6, 0.0F),
        .z_faces = std::vector<float>(6, 0.0F),
    };
    microsimulator::SignalGrid grid(spec, {0.0F, 0.0F, 0.0F});
    static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.5F));
    assert(std::abs(grid.levels()[0] - (2.0F / 3.0F)) <= 1.0e-5F);
    assert(std::abs(grid.levels()[1] - (2.0F / 9.0F)) <= 1.0e-5F);
    assert(std::abs(grid.levels()[2] - (2.0F / 27.0F)) <= 1.0e-5F);
    static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.5F));
    assert(std::abs(grid.levels()[0] - (10.0F / 9.0F)) <= 1.0e-5F);
    assert(std::abs(grid.levels()[1] - (14.0F / 27.0F)) <= 1.0e-5F);
    assert(std::abs(grid.levels()[2] - (2.0F / 9.0F)) <= 1.0e-5F);
  }

  {
    microsimulator::SignalGridSpec spec;
    spec.signal_count = 1;
    spec.shape = {.x = 3, .y = 3, .z = 1};
    spec.diffusion = {0.1F};
    // A loop around the center site, closed at every wall, that leaves each
    // site with what it takes in.
    std::vector<float> x_faces(12, 0.0F);
    std::vector<float> y_faces(12, 0.0F);
    x_faces[3] = x_faces[6] = 0.5F;
    x_faces[5] = x_faces[8] = -0.5F;
    y_faces[9] = y_faces[10] = 0.5F;
    y_faces[1] = y_faces[2] = -0.5F;
    spec.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = x_faces,
        .y_faces = y_faces,
        .z_faces = std::vector<float>(18, 0.0F),
    };
    std::vector<float> levels(9);
    float total_before = 0.0F;
    for (std::size_t index = 0; index < levels.size(); ++index) {
      levels[index] = 0.5F + 0.1F * static_cast<float>(index);
      total_before += levels[index];
    }
    microsimulator::SignalGrid grid(spec, levels);
    static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.2F));
    float total_after = 0.0F;
    for (const auto level : grid.levels()) {
      total_after += level;
    }
    assert(std::abs(total_after - total_before) <= 1.0e-4F);
  }

  {
    auto spec = line_spec(3);
    spec.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_lower.values = {2.0F};
    spec.x_upper.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_upper.values = {0.0F};
    spec.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = {1.0F, 1.0F, 1.0F, 1.0F},
        .y_faces = std::vector<float>(6, 0.0F),
        .z_faces = std::vector<float>(6, 0.0F),
    };
    microsimulator::SignalGrid grid(spec, {0.0F, 0.0F, 0.0F});
    const auto report = microsimulator::advance_signal_grid_cpu(grid, 1.0F);
    assert(report.converged);
    assert(grid.levels()[0] > grid.levels()[1]);
    assert(grid.levels()[1] > grid.levels()[2]);
  }

  {
    auto invalid = line_spec(3);
    invalid.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = {1.0F},
        .y_faces = std::vector<float>(6, 0.0F),
        .z_faces = std::vector<float>(6, 0.0F),
    };
    assert_throws<std::invalid_argument>([&] { invalid.validate(); });

    invalid.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = {1.0F, 1.0F, 1.0F, 1.0F},
        .y_faces = std::vector<float>(6, 0.0F),
        .z_faces = std::vector<float>(6, 0.0F),
    };
    assert_throws<std::invalid_argument>([&] { invalid.validate(); });

    invalid.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    invalid.x_lower.values = {0.0F};
    invalid.x_upper.kind = microsimulator::GridBoundaryKind::fixed;
    invalid.x_upper.values = {0.0F};
    invalid.validate();
  }

  {
    auto spec = line_spec(3);
    spec.diffusion = {0.0F};
    spec.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_lower.values = {0.0F};
    spec.x_upper.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_upper.values = {0.0F};
    spec.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = {1.0F, 1.0F, 1.0F, 1.0F},
        .y_faces = std::vector<float>(6, 0.0F),
        .z_faces = std::vector<float>(6, 0.0F),
    };
    microsimulator::Simulation simulation;
    simulation.configure_signal_grid(spec);
    microsimulator::CellInit mover;
    mover.position = {1.0F, 0.0F, 0.0F};
    mover.length = 0.0F;
    mover.radius = 0.4F;
    mover.growth_rate = 0.0F;
    const auto mover_id = simulation.add_cell(mover);
    microsimulator::CellInit anchored = mover;
    anchored.position = {0.0F, 0.0F, 0.0F};
    anchored.radius = 0.2F;
    anchored.fixed = true;
    const auto anchored_id = simulation.add_cell(anchored);

    simulation.step(0.25F, microsimulator::ContactDynamicsParameters{});
    assert_close(simulation.cell(mover_id).position.x, 1.25F);
    assert_close(simulation.cell(anchored_id).position.x, 0.0F);
  }

  {
    microsimulator::SignalGridSpec spec;
    spec.signal_count = 1;
    spec.shape = {.x = 3, .y = 3, .z = 1};
    spec.diffusion = {0.0F};
    spec.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_lower.values = {0.0F};
    spec.x_upper.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_upper.values = {0.0F};
    std::vector<float> x_faces(12, 0.0F);
    for (std::uint32_t fx = 0; fx < 4; ++fx) {
      for (std::uint32_t y = 0; y < 3; ++y) {
        x_faces[(fx * 3) + y] = 0.5F * static_cast<float>(y);
      }
    }
    spec.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = x_faces,
        .y_faces = std::vector<float>(12, 0.0F),
        .z_faces = std::vector<float>(18, 0.0F),
    };
    microsimulator::Simulation simulation;
    simulation.configure_signal_grid(spec);
    microsimulator::CellInit rod;
    rod.position = {1.0F, 1.0F, 0.0F};
    rod.direction = {0.0F, 1.0F, 0.0F};
    rod.length = 1.0F;
    rod.radius = 0.3F;
    rod.growth_rate = 0.0F;
    const auto rod_id = simulation.add_cell(rod);

    simulation.step(0.1F, microsimulator::ContactDynamicsParameters{});
    const auto drifted = simulation.cell(rod_id);
    assert(drifted.position.x > 1.0F);
    assert(drifted.direction.x > 0.04F);
    assert_close(microsimulator::norm(drifted.direction), 1.0F);
  }

  {
    auto spec = line_spec(3);
    spec.diffusion = {0.0F};
    spec.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_lower.values = {0.0F};
    spec.x_upper.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_upper.values = {0.0F};

    microsimulator::SignalGrid grid(spec);
    grid.set_velocity_field(microsimulator::SignalGridVelocityField{
        .x_faces = std::vector<float>(4, 2.0F),
        .y_faces = std::vector<float>(6, 0.0F),
        .z_faces = std::vector<float>(6, 0.0F),
    });
    assert(grid.spec().velocity_field->x_faces == std::vector<float>(4, 2.0F));
    assert_throws<std::invalid_argument>([&grid] {
      grid.set_velocity_field(microsimulator::SignalGridVelocityField{
          .x_faces = std::vector<float>(5, 0.0F),
          .y_faces = std::vector<float>(6, 0.0F),
          .z_faces = std::vector<float>(6, 0.0F),
      });
    });
    assert(grid.spec().velocity_field->x_faces == std::vector<float>(4, 2.0F));
    grid.set_velocity_field(std::nullopt);
    assert(!grid.spec().velocity_field.has_value());

    microsimulator::Simulation simulation;
    simulation.configure_signal_grid(spec);
    microsimulator::CellInit drifter;
    drifter.position = {1.5F, 0.0F, 0.0F};
    drifter.direction = {1.0F, 0.0F, 0.0F};
    drifter.length = 1.0F;
    drifter.radius = 0.3F;
    drifter.growth_rate = 0.0F;
    const auto drifter_id = simulation.add_cell(drifter);
    simulation.set_velocity_field(microsimulator::SignalGridVelocityField{
        .x_faces = std::vector<float>(4, 2.0F),
        .y_faces = std::vector<float>(6, 0.0F),
        .z_faces = std::vector<float>(6, 0.0F),
    });
    simulation.step(0.1F, microsimulator::ContactDynamicsParameters{});
    assert_close(simulation.cell(drifter_id).position.x, 1.7F);

    microsimulator::Simulation bare;
    assert_throws<std::logic_error>([&bare] { bare.set_velocity_field(std::nullopt); });

    // A rod whose tip pokes past the outermost site center drifts by sampling
    // the nearest in-grid point instead of erroring.
    simulation.remove_cell(drifter_id);
    microsimulator::CellInit poking;
    poking.position = {2.5F, 0.0F, 0.0F};
    poking.direction = {1.0F, 0.0F, 0.0F};
    poking.length = 1.5F;
    poking.radius = 0.3F;
    poking.growth_rate = 0.0F;
    const auto poking_id = simulation.add_cell(poking);
    simulation.step(0.1F, microsimulator::ContactDynamicsParameters{});
    assert_close(simulation.cell(poking_id).position.x, 2.7F);
  }

  {
    // Endpoint clamping works in lattice coordinates, so an origin and spacing
    // with no exact float representation still admits a rod poking past the
    // outermost site center.
    auto spec = line_spec(33);
    spec.origin = {0.1F, 0.0F, 0.0F};
    spec.spacing = {0.3F, 1.0F, 1.0F};
    spec.diffusion = {0.0F};
    spec.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_lower.values = {0.0F};
    spec.x_upper.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_upper.values = {0.0F};
    spec.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = std::vector<float>(34, 2.0F),
        .y_faces = std::vector<float>(66, 0.0F),
        .z_faces = std::vector<float>(66, 0.0F),
    };
    microsimulator::Simulation simulation;
    simulation.configure_signal_grid(spec);
    microsimulator::CellInit poking;
    poking.position = {9.7F, 0.0F, 0.0F};
    poking.direction = {1.0F, 0.0F, 0.0F};
    poking.length = 2.0F;
    poking.radius = 0.3F;
    poking.growth_rate = 0.0F;
    const auto poking_id = simulation.add_cell(poking);
    simulation.step(0.1F, microsimulator::ContactDynamicsParameters{});
    assert_close(simulation.cell(poking_id).position.x, 9.9F);
  }

  {
    // A lattice fine enough through the depth that the implicit operator's
    // diagonal is several times the identity. The residual of a field near
    // ten cannot reach the default absolute tolerance in single precision, so
    // the solve converges only if its floor accounts for that diagonal.
    microsimulator::SignalGridSpec spec;
    spec.signal_count = 1;
    spec.shape = {4, 8, 4};
    spec.spacing = {2.0F, 2.0F, 0.75F};
    spec.diffusion = {40.0F};
    spec.y_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.y_lower.values = {10.0F};
    spec.y_upper.kind = microsimulator::GridBoundaryKind::fixed;
    spec.y_upper.values = {0.0F};
    const auto dt = 0.02F;
    const auto interior_diagonal = 2.0F * 40.0F * (0.25F + 0.25F + (1.0F / 0.5625F));
    const auto scale = microsimulator::SignalGrid(spec).layout().implicit_operator_scale(dt);
    assert(scale >= 1.0F + (dt * interior_diagonal));
    assert(scale <= 1.0F + (dt * (interior_diagonal + 20.0F)) + 1.0e-3F);

    // As the field settles toward its steady profile each step starts with
    // less to resolve, until the floor alone decides convergence.
    microsimulator::SignalGrid grid(spec, std::vector<float>(spec.level_count(), 10.0F));
    for (int step = 0; step < 1500; ++step) {
      const auto report = microsimulator::advance_signal_grid_cpu(grid, dt);
      assert(report.converged);
      assert(report.iterations < 200);
    }
  }

  {
    // A fixed boundary's values are replaceable during a run; the boundary
    // kinds and every other face stay as configured.
    auto spec = line_spec(2);
    spec.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_lower.values = {2.0F};
    microsimulator::SignalGrid grid(spec, {0.0F, 0.0F});
    static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.25F));
    assert(std::abs(grid.levels()[0] - (0.5F / 1.45F)) <= 1.0e-5F);

    const float richer[] = {6.0F};
    grid.set_boundary_values(microsimulator::GridFace::x_lower, richer);
    assert_close(grid.spec().boundary(microsimulator::GridFace::x_lower).values[0], 6.0F);
    assert(grid.checkpoint().spec.x_lower.values == std::vector<float>{6.0F});
    static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.25F));
    // Site 0 now exchanges with the reservoir at 6.
    assert(std::abs(grid.levels()[0] - 1.2818074F) <= 1.0e-5F);

    assert_throws<std::logic_error>(
        [&] { grid.set_boundary_values(microsimulator::GridFace::x_upper, richer); });
    const float negative[] = {-1.0F};
    assert_throws<std::invalid_argument>(
        [&] { grid.set_boundary_values(microsimulator::GridFace::x_lower, negative); });
    const float extra[] = {1.0F, 1.0F};
    assert_throws<std::invalid_argument>(
        [&] { grid.set_boundary_values(microsimulator::GridFace::x_lower, extra); });
    assert_close(grid.spec().x_lower.values[0], 6.0F);

    microsimulator::Simulation without_grid({.backend = microsimulator::Backend::cpu()});
    assert_throws<std::logic_error>([&] {
      without_grid.set_signal_boundary_values(microsimulator::GridFace::x_lower, richer);
    });
  }

  {
    // Patches give parts of one fixed face their own reservoir. The lower x
    // face spans y and z; its sites at y = 1 and y = 2 hold patches, and the
    // second patch overlaps the first at y = 2.
    microsimulator::SignalGridSpec spec;
    spec.signal_count = 1;
    spec.shape = {.x = 2, .y = 4, .z = 1};
    spec.diffusion = {1.0F};
    spec.x_lower.kind = microsimulator::GridBoundaryKind::fixed;
    spec.x_lower.values = {2.0F};
    spec.x_lower.patches = {
        {.region = {.begin = {1, 0}, .end = {3, 1}}, .values = {6.0F}},
        {.region = {.begin = {2, 0}, .end = {3, 1}}, .values = {10.0F}},
    };
    spec.validate();
    assert_close(spec.x_lower.values_at(0, 0)[0], 2.0F);
    assert_close(spec.x_lower.values_at(1, 0)[0], 6.0F);
    assert_close(spec.x_lower.values_at(2, 0)[0], 10.0F);
    assert_close(spec.x_lower.values_at(3, 0)[0], 2.0F);
    const auto extent = spec.face_extent(microsimulator::GridFace::x_lower);
    assert(extent[0] == 4 && extent[1] == 1);
    assert(spec.face_extent(microsimulator::GridFace::y_upper)[0] == 2);
    assert(spec.face_extent(microsimulator::GridFace::z_lower)[1] == 4);

    // From an empty grid, diffusion draws each boundary site toward the
    // reservoir beyond it and leaves the far column untouched.
    microsimulator::SignalGrid grid(spec, std::vector<float>(8, 0.0F));
    const auto rates = rates_of(grid);
    assert_close(rates[0], 2.0F);
    assert_close(rates[1], 6.0F);
    assert_close(rates[2], 10.0F);
    assert_close(rates[3], 2.0F);
    for (std::size_t site = 4; site < 8; ++site) {
      assert_close(rates[site], 0.0F);
    }

    // Inflow through a patch carries the patch's reservoir.
    auto flowing = spec;
    flowing.diffusion = {0.0F};
    flowing.x_upper.kind = microsimulator::GridBoundaryKind::fixed;
    flowing.x_upper.values = {0.0F};
    flowing.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = std::vector<float>(flowing.x_face_count(), 0.5F),
        .y_faces = std::vector<float>(flowing.y_face_count(), 0.0F),
        .z_faces = std::vector<float>(flowing.z_face_count(), 0.0F),
    };
    microsimulator::SignalGrid carried(flowing, std::vector<float>(8, 0.0F));
    const auto inflow = rates_of(carried);
    assert_close(inflow[0], 1.0F);
    assert_close(inflow[1], 3.0F);
    assert_close(inflow[2], 5.0F);
    assert_close(inflow[3], 1.0F);

    // One patch's values are replaceable; the face's own values and the other
    // patches stay, and replacing the face's values keeps the patches.
    const float weaker[] = {4.0F};
    grid.set_boundary_patch_values(microsimulator::GridFace::x_lower, 1, weaker);
    assert_close(grid.spec().x_lower.values_at(2, 0)[0], 4.0F);
    assert_close(grid.spec().x_lower.values_at(1, 0)[0], 6.0F);
    const float base[] = {1.0F};
    grid.set_boundary_values(microsimulator::GridFace::x_lower, base);
    assert(grid.spec().x_lower.patches.size() == 2);
    assert_close(grid.spec().x_lower.values_at(0, 0)[0], 1.0F);
    assert_close(grid.checkpoint().spec.x_lower.patches[1].values[0], 4.0F);
    assert_throws<std::out_of_range>(
        [&] { grid.set_boundary_patch_values(microsimulator::GridFace::x_lower, 2, weaker); });
    assert_throws<std::logic_error>(
        [&] { grid.set_boundary_patch_values(microsimulator::GridFace::x_upper, 0, weaker); });
    const float negative[] = {-1.0F};
    assert_throws<std::invalid_argument>(
        [&] { grid.set_boundary_patch_values(microsimulator::GridFace::x_lower, 0, negative); });
    assert_close(grid.spec().x_lower.values_at(1, 0)[0], 6.0F);

    auto beyond = spec;
    beyond.x_lower.patches[0].region.end = {5, 1};
    assert_throws<std::invalid_argument>([&] { beyond.validate(); });
    auto empty = spec;
    empty.x_lower.patches[0].region.end = {1, 1};
    assert_throws<std::invalid_argument>([&] { empty.validate(); });
    auto miscounted = spec;
    miscounted.x_lower.patches[0].values = {1.0F, 1.0F};
    assert_throws<std::invalid_argument>([&] { miscounted.validate(); });
    auto closed = spec;
    closed.y_lower.patches = {{.region = {.begin = {0, 0}, .end = {1, 1}}, .values = {1.0F}}};
    assert_throws<std::invalid_argument>([&] { closed.validate(); });
  }
  {
    // The van Leer scheme against upwind: a block carried 80 sites down a
    // long open channel keeps far steeper edges, loses nothing, and never
    // leaves the range it began in.
    using microsimulator::SignalAdvectionKind;
    constexpr std::uint32_t count = 200;
    const auto carried = [&](SignalAdvectionKind scheme) {
      auto spec = line_spec(count);
      spec.diffusion = {0.0F};
      spec.advection_scheme = scheme;
      spec.solver.tolerance = 1.0e-6F;
      spec.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
      spec.x_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
      spec.velocity_field = uniform_flow(spec, {1.0F, 0.0F, 0.0F});
      std::vector<float> levels(count, 0.0F);
      for (std::uint32_t site = 20; site < 40; ++site) {
        levels[site] = 1.0F;
      }
      microsimulator::SignalGrid grid(spec, levels);
      for (int step = 0; step < 800; ++step) {
        static_cast<void>(microsimulator::advance_signal_grid_cpu(grid, 0.1F));
      }
      return std::vector<float>(grid.levels().begin(), grid.levels().end());
    };
    const auto edge_sites = [](const std::vector<float>& levels) {
      return std::count_if(levels.begin(), levels.end(),
                           [](float level) { return level > 0.05F && level < 0.95F; });
    };
    const auto total = [](const std::vector<float>& levels) {
      double sum = 0.0;
      for (const auto level : levels) sum += level;
      return sum;
    };
    const auto upwind = carried(SignalAdvectionKind::upwind);
    const auto limited = carried(SignalAdvectionKind::van_leer);
    assert(std::abs(total(upwind) - 20.0) < 1.0e-3);
    assert(std::abs(total(limited) - 20.0) < 1.0e-3);
    for (const auto level : limited) {
      assert(level >= -1.0e-6F && level <= 1.0F + 1.0e-6F);
    }
    // Upwind has smeared the block over most of the line; van Leer has not.
    assert(edge_sites(upwind) > 40);
    assert(edge_sites(limited) < 25);
    assert(*std::max_element(upwind.begin(), upwind.end()) < 0.85F);
    assert(*std::max_element(limited.begin(), limited.end()) > 0.97F);
  }

  {
    // On a smooth field the van Leer rates converge at second order in the
    // mean, upwind at first. The two sites beside the inlet and the one at the
    // outlet have no site two upwind or none downwind, and are left out.
    using microsimulator::SignalAdvectionKind;
    const auto mean_error = [&](SignalAdvectionKind scheme, std::uint32_t count) {
      auto spec = line_spec(count);
      const auto spacing = 1.0F / static_cast<float>(count);
      spec.spacing = {spacing, 1.0F, 1.0F};
      spec.diffusion = {0.0F};
      spec.advection_scheme = scheme;
      constexpr double two_pi = 6.283185307179586;
      const auto profile = [&](double site) {
        return static_cast<float>(2.0 + std::sin(two_pi * (site + 0.5) / count));
      };
      spec.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {profile(-1.0)}};
      spec.x_upper = {.kind = microsimulator::GridBoundaryKind::fixed,
                      .values = {profile(static_cast<double>(count))}};
      spec.velocity_field = uniform_flow(spec, {1.0F, 0.0F, 0.0F});
      std::vector<float> levels(count);
      for (std::uint32_t site = 0; site < count; ++site) {
        levels[site] = profile(site);
      }
      microsimulator::SignalGrid grid(spec, levels);
      const auto rates = rates_of(grid);
      double error = 0.0;
      for (std::uint32_t site = 2; site + 1 < count; ++site) {
        // The exact rate of a site's mean under unit speed.
        const auto exact = -(std::sin(two_pi * (site + 1.0) / count) -
                             std::sin(two_pi * static_cast<double>(site) / count)) *
                           count;
        error += std::abs(rates[site] - exact);
      }
      return error / (count - 3);
    };
    const auto upwind_order =
        mean_error(SignalAdvectionKind::upwind, 32) / mean_error(SignalAdvectionKind::upwind, 64);
    const auto limited_order = mean_error(SignalAdvectionKind::van_leer, 32) /
                               mean_error(SignalAdvectionKind::van_leer, 64);
    assert(upwind_order > 1.8 && upwind_order < 2.2);
    assert(limited_order > 3.0);
    assert(mean_error(SignalAdvectionKind::van_leer, 64) <
           0.15 * mean_error(SignalAdvectionKind::upwind, 64));
  }

  {
    // Beside a reservoir or a wall there is no site two upwind, and the van
    // Leer rates are upwind's exactly; a uniform field has no rate at all.
    using microsimulator::SignalAdvectionKind;
    microsimulator::SignalGridSpec spec;
    spec.signal_count = 1;
    spec.shape = {.x = 6, .y = 3, .z = 1};
    spec.diffusion = {0.0F};
    spec.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {3.0F}};
    spec.x_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
    // A wall across the middle row leaves two sites of fluid on each side of
    // it in the outer rows' middle column.
    spec.obstacles.assign(18, 0);
    for (std::uint32_t x = 2; x < 4; ++x) {
      spec.obstacles[x * 3 + 1] = 1;
    }
    spec.velocity_field = microsimulator::SignalGridVelocityField{
        .x_faces = std::vector<float>(spec.x_face_count(), 0.0F),
        .y_faces = std::vector<float>(spec.y_face_count(), 0.0F),
        .z_faces = std::vector<float>(spec.z_face_count(), 0.0F),
    };
    // Flow along x in the two outer rows only.
    for (std::uint32_t face = 0; face <= 6; ++face) {
      spec.velocity_field->x_faces[face * 3 + 0] = 1.0F;
      spec.velocity_field->x_faces[face * 3 + 2] = -0.5F;
    }
    std::vector<float> levels(18);
    for (std::size_t site = 0; site < levels.size(); ++site) {
      // Rising along x, so that no site is an extremum of its row.
      const auto x = static_cast<float>(site / 3);
      levels[site] = spec.obstacles[site] != 0 ? 0.0F : 1.0F + (0.1F * x * x);
    }
    const auto rates_with = [&](SignalAdvectionKind scheme, const std::vector<float>& field) {
      auto chosen = spec;
      chosen.advection_scheme = scheme;
      microsimulator::SignalGrid grid(chosen, field);
      return rates_of(grid);
    };
    const auto upwind = rates_with(SignalAdvectionKind::upwind, levels);
    const auto limited = rates_with(SignalAdvectionKind::van_leer, levels);
    // The first two sites from each reservoir face see only faces without a
    // site two upwind.
    assert(limited[0 * 3 + 0] == upwind[0 * 3 + 0]);
    assert(limited[5 * 3 + 2] == upwind[5 * 3 + 2]);
    // Farther in, the correction is at work, and it moves nothing in or out
    // of the grid beyond what upwind does at the boundary faces.
    assert(limited[3 * 3 + 0] != upwind[3 * 3 + 0]);
    std::vector<float> uniform(18, 2.5F);
    for (std::size_t site = 0; site < uniform.size(); ++site) {
      if (spec.obstacles[site] != 0) uniform[site] = 0.0F;
    }
    auto closed = spec;
    closed.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {2.5F}};
    closed.x_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {2.5F}};
    closed.advection_scheme = SignalAdvectionKind::van_leer;
    microsimulator::SignalGrid still(closed, uniform);
    for (const auto rate : rates_of(still)) {
      assert(rate == 0.0F);
    }
  }

  {
    // The limited scheme at a step four times as long as the flow takes to
    // cross a site converges and stays in range.
    using microsimulator::SignalAdvectionKind;
    auto spec = line_spec(60);
    spec.diffusion = {0.0F};
    spec.advection_scheme = SignalAdvectionKind::van_leer;
    spec.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {1.0F}};
    spec.x_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
    spec.velocity_field = uniform_flow(spec, {1.0F, 0.0F, 0.0F});
    microsimulator::SignalGrid grid(spec, std::vector<float>(60, 0.0F));
    for (int step = 0; step < 10; ++step) {
      const auto report = microsimulator::advance_signal_grid_cpu(grid, 4.0F);
      assert(report.converged);
    }
    for (const auto level : grid.levels()) {
      assert(level >= -1.0e-4F && level <= 1.0F + 1.0e-4F);
    }
    // The front has passed the middle of the line and not yet its end.
    assert(grid.levels()[10] > 0.99F);
    assert(grid.levels()[59] < 0.5F);
  }
}

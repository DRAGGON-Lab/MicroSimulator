#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <span>
#include <stdexcept>
#include <string_view>
#include <vector>

#include "backend_devices.hpp"
#include "microsimulator/simulation.hpp"

namespace {

microsimulator::SignalGridSpec duct(std::uint32_t nx, std::uint32_t ny, std::uint32_t nz,
                                    microsimulator::Vec3 spacing = {1.0F, 1.0F, 1.0F}) {
  microsimulator::SignalGridSpec spec;
  spec.signal_count = 1;
  spec.shape = {.x = nx, .y = ny, .z = nz};
  spec.spacing = spacing;
  spec.diffusion = {0.0F};
  spec.advection = {{0.0F, 0.0F, 0.0F}};
  spec.y_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
  spec.y_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
  return spec;
}

// A port across the whole lower y face that carries `speed` into the grid,
// and one across the whole upper y face held at zero pressure.
std::vector<microsimulator::FlowPort> along_y(const microsimulator::SignalGridSpec& spec,
                                              float speed) {
  const microsimulator::GridFacePatch whole{.begin = {0, 0}, .end = {spec.shape.x, spec.shape.z}};
  return {{.face = microsimulator::GridFace::y_lower,
           .patch = whole,
           .kind = microsimulator::FlowPortKind::speed,
           .value = speed},
          {.face = microsimulator::GridFace::y_upper,
           .patch = whole,
           .kind = microsimulator::FlowPortKind::pressure,
           .value = 0.0F}};
}

std::size_t site_index(const microsimulator::SignalGridSpec& spec, std::uint32_t x, std::uint32_t y,
                       std::uint32_t z) {
  return (static_cast<std::size_t>(x) * spec.shape.y + y) * spec.shape.z + z;
}

bool close(float actual, float expected) {
  constexpr float absolute_tolerance = 8.0e-4F;
  constexpr float relative_tolerance = 8.0e-4F;
  return std::abs(actual - expected) <=
         absolute_tolerance + relative_tolerance * std::abs(expected);
}

void compare_component(std::span<const float> actual, std::span<const float> expected,
                       std::string_view scenario, std::string_view component) {
  assert(actual.size() == expected.size());
  for (std::size_t index = 0; index < actual.size(); ++index) {
    if (!close(actual[index], expected[index])) {
      std::cerr << scenario << ' ' << component << " face " << index << ": actual=" << actual[index]
                << " expected=" << expected[index] << '\n';
      std::abort();
    }
  }
}

void compare_fields(const microsimulator::SignalGridVelocityField& actual,
                    const microsimulator::SignalGridVelocityField& expected,
                    std::string_view scenario) {
  compare_component(actual.x_faces, expected.x_faces, scenario, "x");
  compare_component(actual.y_faces, expected.y_faces, scenario, "y");
  compare_component(actual.z_faces, expected.z_faces, scenario, "z");
}

// A field of one value per site. Pressures and stresses scale with the
// largest of their field, so the absolute tolerance does too.
void compare_values(std::span<const float> actual, std::span<const float> expected,
                    std::string_view scenario) {
  assert(actual.size() == expected.size());
  float scale = 0.0F;
  for (const auto value : expected) {
    scale = std::max(scale, std::abs(value));
  }
  for (std::size_t index = 0; index < actual.size(); ++index) {
    if (std::abs(actual[index] - expected[index]) > 8.0e-4F * (scale + std::abs(expected[index]))) {
      std::cerr << scenario << " site " << index << ": actual=" << actual[index]
                << " expected=" << expected[index] << '\n';
      std::abort();
    }
  }
}

void run_depth_case(microsimulator::BackendKind backend, std::uint32_t device_index) {
  auto spec = duct(5, 8, 2, {0.7F, 1.1F, 0.6F});
  spec.obstacles.assign(spec.site_count(), 0);
  for (std::uint32_t y = 3; y <= 4; ++y) {
    spec.obstacles[site_index(spec, 2, y, 1)] = 1;
  }
  std::vector<float> mobility(spec.site_count(), 1.0F);
  for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
    for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
      for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
        mobility[site_index(spec, x, y, z)] =
            spec.solid_site(site_index(spec, x, y, z)) ? 0.0F : 0.4F + 0.1F * static_cast<float>(x);
      }
    }
  }
  const auto ports = along_y(spec, 3.5F);
  microsimulator::DepthAveragedPortFlowParameters parameters;
  parameters.relative_tolerance = 1.0e-6F;
  microsimulator::Simulation reference;
  microsimulator::Simulation candidate({.backend = {.kind = backend, .device_index = device_index}});
  const auto expected = reference.solve_depth_averaged_port_flow(spec, ports, mobility, parameters);
  const auto actual = candidate.solve_depth_averaged_port_flow(spec, ports, mobility, parameters);
  assert(actual.report.relative_residual <= 1.1e-6F);
  assert(expected.report.relative_residual <= 1.1e-6F);
  assert(std::abs(actual.report.relative_residual - expected.report.relative_residual) <= 1.0e-6F);
  compare_fields(actual.field, expected.field, "depth-averaged flow");
}

// A 64-by-64 sheet whose mobility spans three decades around square pillars.
// The system is ill-conditioned enough that single-precision conjugate
// gradient drifts well outside this tolerance, so the case holds every backend
// to the double-precision iteration.
void run_ill_conditioned_depth_case(microsimulator::BackendKind backend,
                                    std::uint32_t device_index) {
  constexpr std::uint32_t size = 64;
  auto spec = duct(size, size, 1);
  spec.obstacles.assign(spec.site_count(), 0);
  for (std::uint32_t pillar_x = 8; pillar_x < size; pillar_x += 16) {
    for (std::uint32_t pillar_y = 12; pillar_y + 12 < size; pillar_y += 16) {
      for (std::uint32_t x = pillar_x; x < pillar_x + 4; ++x) {
        for (std::uint32_t y = pillar_y; y < pillar_y + 4; ++y) {
          spec.obstacles[site_index(spec, x, y, 0)] = 1;
        }
      }
    }
  }
  std::vector<float> mobility(spec.site_count());
  std::uint32_t state = 12345;
  for (std::size_t site = 0; site < mobility.size(); ++site) {
    state = (state * 1664525U) + 1013904223U;
    const auto exponent = -3.0F * static_cast<float>(state >> 8) / 16777216.0F;
    mobility[site] = spec.solid_site(site) ? 0.0F : std::pow(10.0F, exponent);
  }
  const auto ports = along_y(spec, 1.0F);
  microsimulator::DepthAveragedPortFlowParameters parameters;
  parameters.relative_tolerance = 1.0e-6F;
  microsimulator::Simulation reference;
  microsimulator::Simulation candidate({.backend = {.kind = backend, .device_index = device_index}});
  const auto expected = reference.solve_depth_averaged_port_flow(spec, ports, mobility, parameters);
  const auto actual = candidate.solve_depth_averaged_port_flow(spec, ports, mobility, parameters);
  assert(actual.report.relative_residual <= 1.1e-6F);

  const auto tolerance = 1.0e-6F * expected.report.max_speed;
  const auto compare = [&](std::span<const float> actual_faces,
                           std::span<const float> expected_faces, std::string_view component) {
    assert(actual_faces.size() == expected_faces.size());
    for (std::size_t index = 0; index < actual_faces.size(); ++index) {
      if (std::abs(actual_faces[index] - expected_faces[index]) > tolerance) {
        std::cerr << "ill-conditioned depth-averaged flow " << component << " face " << index
                  << ": actual=" << actual_faces[index] << " expected=" << expected_faces[index]
                  << '\n';
        std::abort();
      }
    }
  };
  compare(actual.field.x_faces, expected.field.x_faces, "x");
  compare(actual.field.y_faces, expected.field.y_faces, "y");
  compare(actual.field.z_faces, expected.field.z_faces, "z");
}

void run_cuda_depth_reduction_boundary(std::uint32_t device_index) {
  using namespace microsimulator;
  Simulation simulation({.backend = {.kind = BackendKind::cuda, .device_index = device_index}});
  constexpr float speed = 1.25F;
  DepthAveragedPortFlowParameters parameters;
  // Cross the single-block limit and the extra fold at 128 partials.
  for (const auto spec : {duct(128, 4, 1), duct(171, 3, 1), duct(1024, 4, 1), duct(241, 17, 1),
                          duct(2048, 4, 1), duct(2731, 3, 1)}) {
    auto limited = parameters;
    limited.max_iterations = 1;
    bool exhausted = false;
    try {
      static_cast<void>(
          simulation.solve_depth_averaged_port_flow(spec, along_y(spec, speed), {}, limited));
    } catch (const std::runtime_error& error) {
      exhausted = std::string_view(error.what())
                      .starts_with("CUDA depth-averaged flow conjugate gradient did not converge");
    }
    assert(exhausted);
    const auto result =
        simulation.solve_depth_averaged_port_flow(spec, along_y(spec, speed), {}, parameters);
    const auto repeated =
        simulation.solve_depth_averaged_port_flow(spec, along_y(spec, speed), {}, parameters);
    assert(result.report.iterations > 0);
    assert(result.report.relative_residual <= parameters.relative_tolerance);
    assert(repeated.report.iterations == result.report.iterations);
    assert(repeated.report.relative_residual == result.report.relative_residual);
    assert(repeated.field.y_faces == result.field.y_faces);
    for (const auto value : result.field.y_faces) {
      assert(close(value, speed));
    }
    for (const auto value : result.field.z_faces) {
      assert(value == 0.0F);
    }
  }
}

void run_resolved_case(microsimulator::BackendKind backend, std::uint32_t device_index) {
  auto spec = duct(6, 7, 2, {0.2F, 0.35F, 0.3F});
  std::vector<float> drag(spec.site_count(), 0.0F);
  for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
    for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
      for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
        if (x >= 3) {
          drag[site_index(spec, x, y, z)] = 12.0F;
        }
      }
    }
  }
  const auto ports = along_y(spec, 2.0F);
  microsimulator::ResolvedPortFlowParameters parameters;
  parameters.relative_tolerance = 1.0e-6F;
  parameters.inner_relative_tolerance = 1.0e-6F;
  microsimulator::Simulation reference;
  microsimulator::Simulation candidate({.backend = {.kind = backend, .device_index = device_index}});
  const auto expected = reference.solve_resolved_port_flow(spec, ports, drag, parameters);
  const auto actual = candidate.solve_resolved_port_flow(spec, ports, drag, parameters);
  assert(actual.report.divergence_rms < 5.0e-5F);
  assert(actual.report.min_gap_voxels == expected.report.min_gap_voxels);
  compare_fields(actual.field, expected.field, "resolved flow");
  compare_values(actual.pressure, expected.pressure, "resolved pressure");

  // Cells drag on the fluid and push it, differently at every site.
  parameters.cells.drag.resize(spec.site_count());
  parameters.cells.source.resize(spec.site_count());
  for (std::size_t site = 0; site < spec.site_count(); ++site) {
    parameters.cells.drag[site] = 0.5F * static_cast<float>(site % 7);
    parameters.cells.source[site] = {static_cast<float>(site % 5), 2.0F - static_cast<float>(site % 6),
                                     0.5F * static_cast<float>(site % 3)};
  }
  const auto expected_crowded = reference.solve_resolved_port_flow(spec, ports, drag, parameters);
  const auto actual_crowded = candidate.solve_resolved_port_flow(spec, ports, drag, parameters);
  compare_fields(actual_crowded.field, expected_crowded.field, "resolved flow with cells");

  // Wall shear stress is evaluated on each backend from one field.
  spec.velocity_field = expected.field;
  const auto expected_shear = reference.wall_shear_stress(spec, 1.75F);
  const auto actual_shear = candidate.wall_shear_stress(spec, 1.75F);
  assert(std::ranges::any_of(expected_shear, [](float value) { return value > 0.0F; }));
  compare_values(actual_shear, expected_shear, "wall shear stress");
}

// Two inlets on one face, a third on a perpendicular face that draws fluid
// out, and one outlet, around an obstacle and across varying mobility.
void run_depth_port_case(microsimulator::BackendKind backend, std::uint32_t device_index) {
  auto spec = duct(12, 10, 2, {0.8F, 1.25F, 0.6F});
  spec.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
  spec.x_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
  spec.obstacles.assign(spec.site_count(), 0);
  std::vector<float> mobility(spec.site_count(), 1.0F);
  for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
    for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
      for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
        const auto site = site_index(spec, x, y, z);
        spec.obstacles[site] = (x >= 5 && x <= 6 && y >= 3 && y <= 5) ? 1 : 0;
        mobility[site] = 0.4F + (0.07F * static_cast<float>((x * 3 + y * 5) % 9));
      }
    }
  }
  using microsimulator::FlowPortKind;
  using microsimulator::GridFace;
  const std::vector<microsimulator::FlowPort> ports{
      {.face = GridFace::y_lower,
       .patch = {.begin = {0, 0}, .end = {3, 2}},
       .kind = FlowPortKind::speed,
       .value = 3.0F},
      {.face = GridFace::y_lower,
       .patch = {.begin = {8, 0}, .end = {12, 2}},
       .kind = FlowPortKind::speed,
       .value = 1.25F},
      {.face = GridFace::x_upper,
       .patch = {.begin = {6, 0}, .end = {9, 2}},
       .kind = FlowPortKind::speed,
       .value = -0.5F},
      {.face = GridFace::y_upper,
       .patch = {.begin = {2, 0}, .end = {10, 2}},
       .kind = FlowPortKind::pressure,
       .value = 0.0F},
  };
  microsimulator::Simulation reference;
  microsimulator::Simulation candidate({.backend = {.kind = backend, .device_index = device_index}});
  // Cells drag on the fluid and push it, differently at every site.
  microsimulator::DepthAveragedPortFlowParameters crowded;
  crowded.cells.drag.resize(spec.site_count());
  crowded.cells.source.resize(spec.site_count());
  for (std::size_t site = 0; site < spec.site_count(); ++site) {
    crowded.cells.drag[site] = 0.2F * static_cast<float>(site % 7);
    crowded.cells.source[site] = {0.1F * static_cast<float>(site % 5),
                                  0.3F - (0.1F * static_cast<float>(site % 6)), 0.0F};
  }
  crowded.keep_basis = true;
  const auto expected_crowded =
      reference.solve_depth_averaged_port_flow(spec, ports, mobility, crowded);
  const auto actual_crowded =
      candidate.solve_depth_averaged_port_flow(spec, ports, mobility, crowded);
  assert(actual_crowded.basis.velocities.size() == ports.size());
  compare_fields(actual_crowded.field, expected_crowded.field, "port flow with cells");
  compare_values(actual_crowded.pressure, expected_crowded.pressure, "port pressure with cells");

  const auto expected = reference.solve_depth_averaged_port_flow(spec, ports, mobility);
  const auto actual = candidate.solve_depth_averaged_port_flow(spec, ports, mobility);
  assert(actual.report.solves == 3 && expected.report.solves == 3);
  assert(actual.report.relative_residual <= 1.1e-6F);
  compare_fields(actual.field, expected.field, "depth-averaged port flow");
  compare_values(actual.pressure, expected.pressure, "depth-averaged port pressure");
  assert(actual.ports.size() == ports.size());
  for (std::size_t index = 0; index < ports.size(); ++index) {
    assert(close(actual.ports[index].flux, expected.ports[index].flux));
    assert(close(actual.ports[index].mean_speed, expected.ports[index].mean_speed));
    assert(std::abs(actual.ports[index].pressure - expected.ports[index].pressure) <=
           8.0e-4F * std::abs(expected.ports[0].pressure));
  }
  for (std::size_t index = 0; index < 3; ++index) {
    assert(close(actual.ports[index].mean_speed, ports[index].value));
  }
}

// A grid that is mostly wall, with one channel two sites wide winding across
// it from an inlet to an outlet: the shape of a chip. The solve takes several
// hundred iterations, so a backend that iterates in batches converges inside
// one, and must report the iteration it converged at.
void run_winding_channel_case(microsimulator::BackendKind backend, std::uint32_t device_index) {
  auto spec = duct(24, 42, 1, {1.0F, 1.0F, 2.0F});
  spec.obstacles.assign(spec.site_count(), 1);
  std::size_t fluid = 0;
  for (std::uint32_t x = 1; x <= 22; ++x) {
    for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
      const auto band = y / 8;
      const auto run = y % 8 < 2;
      const auto turn = band % 2 == 0 ? x >= 21 : x <= 2;
      if (run || turn) {
        spec.obstacles[site_index(spec, x, y, 0)] = 0;
        ++fluid;
      }
    }
  }
  assert(fluid * 3 < spec.site_count());
  using microsimulator::FlowPortKind;
  using microsimulator::GridFace;
  const std::vector<microsimulator::FlowPort> ports{
      {.face = GridFace::y_lower,
       .patch = {.begin = {1, 0}, .end = {3, 1}},
       .kind = FlowPortKind::speed,
       .value = 2.0F},
      {.face = GridFace::y_upper,
       .patch = {.begin = {1, 0}, .end = {3, 1}},
       .kind = FlowPortKind::pressure,
       .value = 0.0F},
  };
  microsimulator::Simulation reference;
  microsimulator::Simulation candidate({.backend = {.kind = backend, .device_index = device_index}});
  const auto expected = reference.solve_depth_averaged_port_flow(spec, ports, {});
  const auto actual = candidate.solve_depth_averaged_port_flow(spec, ports, {});
  assert(expected.report.iterations > 200);
  assert(actual.report.relative_residual <= 1.1e-6F);
  const auto difference = static_cast<std::int64_t>(actual.report.iterations) -
                          static_cast<std::int64_t>(expected.report.iterations);
  assert(std::abs(difference) <= 2);
  compare_fields(actual.field, expected.field, "winding channel flow");
  for (std::size_t index = 0; index < ports.size(); ++index) {
    assert(close(actual.ports[index].flux, expected.ports[index].flux));
  }
  // What enters leaves, and nothing crosses a wall.
  assert(close(actual.ports[0].flux, -actual.ports[1].flux));
  assert(close(actual.ports[0].mean_speed, ports[0].value));
}

// A main inlet, a side inlet on a perpendicular face, and one outlet, around
// an obstacle and through a layer of drag.
void run_resolved_port_case(microsimulator::BackendKind backend, std::uint32_t device_index) {
  auto spec = duct(8, 9, 2, {0.25F, 0.3F, 0.5F});
  spec.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
  spec.x_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
  spec.obstacles.assign(spec.site_count(), 0);
  std::vector<float> drag(spec.site_count(), 0.0F);
  for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
    for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
      for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
        const auto site = site_index(spec, x, y, z);
        spec.obstacles[site] = (x >= 5 && x <= 6 && y >= 3 && y <= 4) ? 1 : 0;
        drag[site] = y >= 6 ? 8.0F : 0.0F;
      }
    }
  }
  using microsimulator::FlowPortKind;
  using microsimulator::GridFace;
  const std::vector<microsimulator::FlowPort> ports{
      {.face = GridFace::y_lower,
       .patch = {.begin = {0, 0}, .end = {8, 2}},
       .kind = FlowPortKind::speed,
       .value = 1.0F},
      {.face = GridFace::x_lower,
       .patch = {.begin = {1, 0}, .end = {4, 2}},
       .kind = FlowPortKind::speed,
       .value = 0.6F},
      {.face = GridFace::y_upper,
       .patch = {.begin = {0, 0}, .end = {8, 2}},
       .kind = FlowPortKind::pressure,
       .value = 0.0F},
  };
  microsimulator::Simulation reference;
  microsimulator::Simulation candidate({.backend = {.kind = backend, .device_index = device_index}});
  const auto expected = reference.solve_resolved_port_flow(spec, ports, drag);
  const auto actual = candidate.solve_resolved_port_flow(spec, ports, drag);
  assert(actual.report.solves == 2 && expected.report.solves == 2);
  assert(actual.report.divergence_rms < 1.0e-4F);
  assert(actual.report.min_gap_voxels == expected.report.min_gap_voxels);
  compare_fields(actual.field, expected.field, "resolved port flow");
  assert(actual.ports.size() == ports.size());
  for (std::size_t index = 0; index < ports.size(); ++index) {
    assert(close(actual.ports[index].flux, expected.ports[index].flux));
    assert(std::abs(actual.ports[index].pressure - expected.ports[index].pressure) <=
           8.0e-4F * std::abs(expected.ports[0].pressure));
  }
  assert(close(actual.ports[0].mean_speed, 1.0F));
  assert(close(actual.ports[1].mean_speed, 0.6F));
}

void run_cuda_refinement_retry(std::uint32_t device_index) {
  using namespace microsimulator;
  const Backend cuda{.kind = BackendKind::cuda, .device_index = device_index};
  Simulation candidate({.backend = cuda});
  Simulation reference;
  const auto smaller = duct(5, 5, 1, {0.2F, 0.35F, 0.5F});
  const auto small_solution = candidate.solve_resolved_port_flow(smaller, along_y(smaller, 1.0F));

  auto spec = duct(9, 11, 2, {0.2F, 0.35F, 0.5F});
  spec.obstacles.resize(spec.site_count());
  spec.wall_distance.resize(spec.site_count());
  for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
    for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
      for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
        const auto site = site_index(spec, x, y, z);
        spec.obstacles[site] = x == 0;
        spec.wall_distance[site] = (static_cast<float>(x) - 0.25F) * spec.spacing.x;
      }
    }
  }
  std::vector<FlowPort> ports{
      {.face = GridFace::y_lower,
       .patch = {.begin = {1, 0}, .end = {9, 2}},
       .kind = FlowPortKind::pressure,
       .value = 1.0F},
      {.face = GridFace::y_upper,
       .patch = {.begin = {1, 0}, .end = {9, 2}},
       .kind = FlowPortKind::pressure,
       .value = 0.0F},
  };
  candidate.configure_signal_grid(spec, std::vector<float>(spec.site_count(), 0.0F));
  const auto initial = candidate.solve_resolved_port_flow(spec, ports, {});
  ports.front().value = 2.0F;
  ResolvedPortFlowParameters limited;
  limited.max_outer_iterations = 1;
  limited.max_inner_iterations = 1;
  bool exhausted = false;
  try {
    static_cast<void>(candidate.solve_resolved_port_flow(spec, ports, {}, limited));
  } catch (const std::runtime_error& error) {
    exhausted = std::string_view(error.what()).starts_with("resolved-flow FGMRES did not converge");
  }
  assert(exhausted);
  assert(candidate.time() == 0.0);
  assert(candidate.signal_levels() == std::vector<float>(spec.site_count(), 0.0F));

  ResolvedPortFlowParameters parameters;
  // A zero cell force still invokes the separate forced block solve.
  parameters.cells.source.resize(spec.site_count());
  const auto expected = reference.solve_resolved_port_flow(spec, ports, {}, parameters);
  const auto retried = candidate.solve_resolved_port_flow(spec, ports, {}, parameters);
  const auto repeated = candidate.solve_resolved_port_flow(spec, ports, {}, parameters);
  compare_fields(retried.field, expected.field, "resolved port retry");
  compare_values(retried.pressure, expected.pressure, "resolved port retry pressure");
  assert(retried.report.solves == 2);
  assert(retried.report.relative_residual <= parameters.relative_tolerance);
  assert(std::abs(retried.ports[0].flux + retried.ports[1].flux) < 1.0e-5F);
  assert(close(retried.ports[0].flux, 2.0F * initial.ports[0].flux));
  assert(repeated.field.x_faces == retried.field.x_faces);
  assert(repeated.field.y_faces == retried.field.y_faces);
  assert(repeated.field.z_faces == retried.field.z_faces);
  assert(repeated.pressure == retried.pressure);
  assert(repeated.report.outer_iterations == retried.report.outer_iterations);
  assert(repeated.report.inner_iterations == retried.report.inner_iterations);
  for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
    for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
      assert(retried.pressure[site_index(spec, 0, y, z)] == 0.0F);
    }
  }

  const auto small_again = candidate.solve_resolved_port_flow(smaller, along_y(smaller, 1.0F));
  assert(small_again.field.y_faces == small_solution.field.y_faces);
  assert(small_again.pressure == small_solution.pressure);
}

}  // namespace

int main(int argc, char** argv) {
  const bool resolved_only = argc == 2 && std::string_view(argv[1]) == "resolved";
  microsimulator::test::for_each_backend_device(
      [&](microsimulator::BackendKind backend, std::uint32_t device_index) {
        microsimulator::Simulation probe({.backend = {.kind = backend, .device_index = device_index}});
        assert(probe.supports(microsimulator::BackendFeature::depth_averaged_flow));
        assert(probe.supports(microsimulator::BackendFeature::resolved_flow));
        if (!resolved_only) {
          run_depth_case(backend, device_index);
          run_ill_conditioned_depth_case(backend, device_index);
          run_depth_port_case(backend, device_index);
          run_winding_channel_case(backend, device_index);
          if (backend == microsimulator::BackendKind::cuda) {
            run_cuda_depth_reduction_boundary(device_index);
          }
        }
        if (resolved_only) {
          run_resolved_case(backend, device_index);
          run_resolved_port_case(backend, device_index);
          if (backend == microsimulator::BackendKind::cuda) {
            run_cuda_refinement_retry(device_index);
          }
        }
      });
}

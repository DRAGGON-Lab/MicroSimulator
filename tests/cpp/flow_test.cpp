#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <span>
#include <stdexcept>
#include <vector>

#include "../../cpp/core/flow_multigrid.hpp"
#include "../../cpp/core/flow_resolved_system.hpp"
#include "../../cpp/cpu/cpu_flow_multigrid.hpp"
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

std::size_t y_face(const microsimulator::SignalGridSpec& spec, std::uint32_t x, std::uint32_t y,
                   std::uint32_t z) {
  return (static_cast<std::size_t>(x) * (spec.shape.y + 1) + y) * spec.shape.z + z;
}

// A box of fluid with every side face a fixed boundary, so that a port may
// open any of them.
microsimulator::SignalGridSpec open_box(std::uint32_t nx, std::uint32_t ny, std::uint32_t nz,
                                        microsimulator::Vec3 spacing = {1.0F, 1.0F, 1.0F}) {
  auto spec = duct(nx, ny, nz, spacing);
  spec.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
  spec.x_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
  return spec;
}

microsimulator::FlowPort port(microsimulator::GridFace face, std::uint32_t begin,
                              std::uint32_t end, std::uint32_t depth,
                              microsimulator::FlowPortKind kind, float value) {
  return {.face = face,
          .patch = {.begin = {begin, 0}, .end = {end, depth}},
          .kind = kind,
          .value = value};
}

// The largest net volume leaving any fluid site per unit time.
float largest_divergence(const microsimulator::SignalGridSpec& spec,
                         const microsimulator::SignalGridVelocityField& field) {
  const auto nx = spec.shape.x, ny = spec.shape.y, nz = spec.shape.z;
  float largest = 0.0F;
  for (std::uint32_t x = 0; x < nx; ++x) {
    for (std::uint32_t y = 0; y < ny; ++y) {
      for (std::uint32_t z = 0; z < nz; ++z) {
        if (spec.solid_site((static_cast<std::size_t>(x) * ny + y) * nz + z)) continue;
        const auto x_low = (static_cast<std::size_t>(x) * ny + y) * nz + z;
        const auto x_high = (static_cast<std::size_t>(x + 1) * ny + y) * nz + z;
        const auto z_low = (static_cast<std::size_t>(x) * ny + y) * (nz + 1) + z;
        const auto net =
            (field.x_faces[x_high] - field.x_faces[x_low]) / spec.spacing.x +
            (field.y_faces[y_face(spec, x, y + 1, z)] - field.y_faces[y_face(spec, x, y, z)]) /
                spec.spacing.y +
            (field.z_faces[z_low + 1] - field.z_faces[z_low]) / spec.spacing.z;
        largest = std::max(largest, std::abs(net));
      }
    }
  }
  return largest;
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

}  // namespace

int main() {
  {
    auto spec = duct(4, 6, 3, {0.7F, 1.1F, 0.9F});
    spec.obstacles.assign(spec.site_count(), 0);
    spec.obstacles[22] = 1;
    std::vector<float> drag(spec.site_count(), 0.3F);
    const microsimulator::detail::ResolvedFlowSystem system(spec, drag,
                                                            microsimulator::FlowAxis::y);
    std::vector<double> u(system.active().size()), v(u.size()), p(spec.site_count());
    for (std::size_t i = 0; i < u.size(); ++i) {
      u[i] = system.active()[i] ? std::sin(static_cast<double>(i)) : 0;
      v[i] = system.active()[i] ? std::cos(static_cast<double>(i) * 0.7) : 0;
    }
    for (std::size_t i = 0; i < p.size(); ++i) p[i] = std::sin(static_cast<double>(i) * 0.3);
    const auto dot = [](const auto& a, const auto& b) {
      double sum = 0;
      for (std::size_t i = 0; i < a.size(); ++i) sum += a[i] * b[i];
      return sum;
    };
    const auto gp = system.gradient(p), du = system.divergence(u);
    assert(std::abs(dot(u, gp) + dot(du, p)) < 1e-10);
    std::vector<double> au, av;
    system.apply_momentum(u, au);
    system.apply_momentum(v, av);
    assert(std::abs(dot(u, av) - dot(au, v)) < 1e-10);
    assert(dot(u, au) > 0);
  }
  {
    // A grid that states its distance from two walls between its sites, one
    // 0.2 of a spacing from the nearest face that carries flow and the other
    // 0.4. Each face beside a wall reaches it at that distance and carries
    // what a linear profile from the wall gives it; the momentum operator
    // stays symmetric and positive; and the divergence of velocities is that
    // of the volumes the faces carry.
    auto spec = duct(8, 6, 1);
    spec.obstacles.assign(spec.site_count(), 0);
    spec.wall_distance.assign(spec.site_count(), 0.0F);
    for (std::uint32_t x = 0; x < 8; ++x) {
      for (std::uint32_t y = 0; y < 6; ++y) {
        const auto site = static_cast<std::size_t>(x) * 6 + y;
        const auto distance = std::min(static_cast<float>(x) - 0.8F, 6.4F - static_cast<float>(x));
        spec.obstacles[site] = distance > 0.0F ? 0 : 1;
        spec.wall_distance[site] = distance;
      }
    }
    spec.validate();
    const microsimulator::detail::FlowGridLayout layout(spec);
    const microsimulator::detail::WallGeometry walls(spec, layout);
    assert(walls.stated());
    const auto first = layout.face_index(1, 1, 3, 0);
    const auto last = layout.face_index(1, 6, 3, 0);
    const auto middle = layout.face_index(1, 3, 3, 0);
    assert(std::abs(*walls.reach(first, 0, -1) - 0.2) < 1e-6);
    assert(std::abs(*walls.reach(last, 0, 1) - 0.4) < 1e-6);
    assert(!walls.reach(first, 0, 1).has_value());
    assert(!walls.reach(middle, 0, -1).has_value());
    assert(std::abs(walls.flux_weight(first) - (0.7 * 0.7 / 0.4)) < 1e-6);
    assert(std::abs(walls.flux_weight(last) - (0.9 * 0.9 / 0.8)) < 1e-6);
    assert(walls.flux_weight(middle) == 1.0);

    const microsimulator::detail::ResolvedFlowSystem system(spec, {},
                                                            microsimulator::FlowAxis::y);
    assert(std::abs(system.wall_hold(first, 0, -1) - 5.0) < 1e-5);
    // The wall half a spacing away, where the faces between sites put it,
    // holds twice the face's value.
    assert(std::abs(system.wall_drag(first) - 3.0F) < 1e-5F);
    assert(system.wall_drag(middle) == 0.0F);
    std::vector<double> u(system.active().size()), v(u.size());
    std::vector<float> point(u.size());
    for (std::size_t i = 0; i < u.size(); ++i) {
      u[i] = system.active()[i] ? std::sin(static_cast<double>(i)) : 0;
      v[i] = system.active()[i] ? std::cos(static_cast<double>(i) * 0.7) : 0;
      point[i] = static_cast<float>(u[i]);
    }
    const auto dot = [](const auto& a, const auto& b) {
      double sum = 0;
      for (std::size_t i = 0; i < a.size(); ++i) sum += a[i] * b[i];
      return sum;
    };
    std::vector<double> au, av;
    system.apply_momentum(u, au);
    system.apply_momentum(v, av);
    assert(std::abs(dot(u, av) - dot(au, v)) < 1e-10);
    assert(dot(u, au) > 0);
    const auto carried = system.flux(point);
    const auto returned = system.point_velocity(carried);
    const std::vector<double> volumes(carried.begin(), carried.end());
    const std::vector<double> rounded(point.begin(), point.end());
    const auto of_velocity = system.divergence(rounded);
    const auto of_volume = system.flux_divergence(volumes);
    for (std::size_t site = 0; site < of_velocity.size(); ++site) {
      assert(std::abs(of_velocity[site] - of_volume[site]) < 1e-5);
    }
    for (std::size_t i = 0; i < point.size(); ++i) {
      assert(std::abs(returned[i] - point[i]) < 1e-6F);
    }

    // A solve through the selected backend carries the same volume through
    // every section, and a grid that states no distance has unit weights.
    microsimulator::Simulation simulation;
    const auto solved = simulation.solve_resolved_flow(spec, {}, {.mean_inlet_speed = 1.0F});
    assert(largest_divergence(spec, solved.field) < 1e-4F);
    auto between = spec;
    between.wall_distance.clear();
    const microsimulator::detail::ResolvedFlowSystem plain(between, {},
                                                           microsimulator::FlowAxis::y);
    assert(std::ranges::all_of(plain.flux_weight(), [](float weight) { return weight == 1.0F; }));
    assert(plain.wall_drag(first) == 0.0F);
  }
  {
    // The pressure hierarchy: its finest level is -D M^-1 G over the sites an
    // open face holds, its coarsest is inverted outright, and a cycle is a
    // symmetric positive map that leaves a pocket no face opens untouched.
    auto spec = duct(10, 24, 3, {0.7F, 1.1F, 0.9F});
    spec.obstacles.assign(spec.site_count(), 0);
    const auto at = [&](std::uint32_t x, std::uint32_t y, std::uint32_t z) {
      return (static_cast<std::size_t>(x) * spec.shape.y + y) * spec.shape.z + z;
    };
    // A box of walls around the fluid site (2, 5, 1), and a pillar.
    for (std::uint32_t x = 1; x <= 3; ++x) {
      for (std::uint32_t y = 4; y <= 6; ++y) {
        for (std::uint32_t z = 0; z <= 2; ++z) {
          spec.obstacles[at(x, y, z)] = (x == 2 && y == 5 && z == 1) ? 0 : 1;
        }
      }
    }
    spec.obstacles[at(0, 9, 0)] = 1;
    std::vector<float> drag(spec.site_count(), 0.3F);
    const microsimulator::detail::ResolvedFlowSystem system(spec, drag,
                                                            microsimulator::FlowAxis::y);
    const auto commutator = microsimulator::detail::pressure_preconditioner(system);
    const auto pocket = at(2, 5, 1);
    assert(commutator.held[pocket] == 0.0F);
    assert(commutator.held[at(0, 0, 0)] == 1.0F);
    assert(commutator.free_diagonal[at(0, 0, 0)] == 0.0F);
    const auto levels = microsimulator::detail::make_pressure_levels(system, commutator.held);
    assert(levels.back().site_count() <= microsimulator::detail::pressure_coarsest_points);
    assert(levels.back().inverse.size() ==
           levels.back().site_count() * levels.back().site_count());
    assert(levels.size() > 1 && levels.front().inverse.empty());

    const auto count = spec.site_count();
    std::vector<double> p(count), q(count);
    for (std::size_t i = 0; i < count; ++i) {
      p[i] = commutator.held[i] * std::sin(static_cast<double>(i) * 0.3);
      q[i] = commutator.held[i] * std::cos(static_cast<double>(i) * 0.7);
    }
    auto scaled = system.gradient(p);
    for (std::size_t face = 0; face < scaled.size(); ++face) {
      scaled[face] = system.diagonal()[face] > 0.0F ? scaled[face] / system.diagonal()[face] : 0.0;
    }
    const auto exact = system.divergence(scaled);
    const auto& finest = levels.front();
    for (std::size_t site = 0; site < count; ++site) {
      if (commutator.held[site] == 0.0F) {
        assert(finest.diagonal[site] == 0.0F);
        continue;
      }
      const auto coordinates = system.layout().site_coordinates(site);
      double value = finest.diagonal[site] * p[site];
      for (std::size_t axis = 0; axis < 3; ++axis) {
        for (const auto offset : {-1, 1}) {
          const auto weight = (offset < 0 ? finest.lower : finest.upper)[axis * count + site];
          if (weight > 0.0F) {
            auto next = coordinates;
            next[axis] = static_cast<std::uint32_t>(static_cast<int>(next[axis]) + offset);
            value -= weight * p[at(next[0], next[1], next[2])];
          }
        }
      }
      assert(std::abs(value + exact[site]) < 1e-5 * (1.0 + std::abs(value)));
    }

    microsimulator::PressureMultigrid multigrid(
        microsimulator::detail::make_pressure_levels(system, commutator.held));
    std::vector<double> mp(count), mq(count);
    multigrid.apply(p, mp);
    multigrid.apply(q, mq);
    const auto dot = [](const auto& a, const auto& b) {
      double sum = 0;
      for (std::size_t i = 0; i < a.size(); ++i) sum += a[i] * b[i];
      return sum;
    };
    assert(std::abs(dot(p, mq) - dot(mp, q)) < 1e-10 * (1.0 + std::abs(dot(p, mq))));
    assert(dot(p, mp) > 0);
    assert(mp[pocket] == 0.0);

    // The momentum hierarchy: the finest level of each component is the
    // momentum operator over that component's faces, and a cycle is a
    // symmetric positive map.
    const auto momentum = microsimulator::detail::make_momentum_levels(system);
    const auto& layout = system.layout();
    std::vector<double> u(layout.total_face_count(), 0.0), v(u.size(), 0.0);
    for (std::size_t face = 0; face < u.size(); ++face) {
      if (system.active()[face] != 0) {
        u[face] = std::sin(static_cast<double>(face) * 0.37);
        v[face] = std::cos(static_cast<double>(face) * 0.11);
      }
    }
    std::vector<double> applied;
    system.apply_momentum(u, applied);
    for (std::size_t component = 0; component < 3; ++component) {
      const auto& finest = momentum[component].front();
      const auto offset = layout.face_offsets()[component];
      const auto faces = layout.face_count(component);
      assert(finest.site_count() == faces);
      for (std::size_t local = 0; local < faces; ++local) {
        const auto index = offset + local;
        if (system.active()[index] == 0) {
          assert(finest.diagonal[local] == 0.0F);
          continue;
        }
        double value = finest.diagonal[local] * u[index];
        for (std::size_t axis = 0; axis < 3; ++axis) {
          for (const auto side : {-1, 1}) {
            const auto weight = (side < 0 ? finest.lower : finest.upper)[axis * faces + local];
            if (weight > 0.0F) {
              value -= weight * u[*layout.neighbor_face(index, axis, side)];
            }
          }
        }
        assert(std::abs(value - applied[index]) < 1e-5 * (1.0 + std::abs(value)));
      }
      microsimulator::PressureMultigrid cycle(momentum[component]);
      std::vector<double> mu(faces), mv(faces);
      const auto first = std::span<const double>(u).subspan(offset, faces);
      const auto second = std::span<const double>(v).subspan(offset, faces);
      cycle.apply(first, mu);
      cycle.apply(second, mv);
      assert(std::abs(dot(first, mv) - dot(mu, second)) <
             1e-9 * (1.0 + std::abs(dot(first, mv))));
      assert(dot(first, mu) > 0);
    }
  }
  {
    const auto spec = duct(4, 8, 3);
    microsimulator::Simulation simulation;
    const auto result = simulation.solve_depth_averaged_flow(
        spec, {}, {.mean_inlet_speed = 5.0F, .axis = microsimulator::FlowAxis::y});
    assert(simulation.supports(microsimulator::BackendFeature::depth_averaged_flow));
    assert(result.report.iterations > 0);
    assert(result.report.relative_residual <= 1.0e-6F);
    assert(std::ranges::all_of(result.field.y_faces,
                               [](float value) { return std::abs(value - 5.0F) <= 1.0e-5F; }));
    assert(std::ranges::all_of(result.field.x_faces,
                               [](float value) { return std::abs(value) <= 2.0e-5F; }));
    assert(std::ranges::all_of(result.field.z_faces,
                               [](float value) { return std::abs(value) <= 2.0e-5F; }));
  }

  {
    const auto spec = duct(2, 6, 1);
    std::vector<float> mobility(spec.site_count());
    for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
      for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
        mobility[(static_cast<std::size_t>(x) * spec.shape.y) + y] = x == 0 ? 1.0F : 3.0F;
      }
    }
    const auto result = microsimulator::solve_depth_averaged_flow_cpu(
        spec, mobility, {.mean_inlet_speed = 4.0F, .axis = microsimulator::FlowAxis::y});
    const auto slow = result.field.y_faces[y_face(spec, 0, 3, 0)];
    const auto fast = result.field.y_faces[y_face(spec, 1, 3, 0)];
    assert(std::abs((fast / slow) - 3.0F) <= 2.0e-5F);
  }

  {
    constexpr std::uint32_t nx = 8;
    const auto spec = duct(nx, 6, 1, {1.0F / static_cast<float>(nx), 0.25F, 1.0F});
    microsimulator::Simulation simulation;
    const auto result = simulation.solve_resolved_flow(
        spec, {}, {.mean_inlet_speed = 1.0F, .axis = microsimulator::FlowAxis::y});
    assert(simulation.supports(microsimulator::BackendFeature::resolved_flow));
    float max_error = 0.0F;
    for (std::uint32_t x = 0; x < nx; ++x) {
      const auto position = (static_cast<float>(x) + 0.5F) / static_cast<float>(nx);
      const auto exact = 6.0F * position * (1.0F - position);
      max_error =
          std::max(max_error, std::abs(result.field.y_faces[y_face(spec, x, 3, 0)] - exact));
    }
    assert(max_error / 1.5F < 0.02F);
    assert(result.report.outer_iterations > 0);
    assert(result.report.inner_iterations > 0);
    assert(result.report.divergence_rms < 2.0e-5F);
    assert(result.report.min_gap_voxels == nx);
  }

  using microsimulator::FlowPortKind;
  using microsimulator::GridFace;
  {
    // Two inlets on one face at different speeds feed one outlet. Each port
    // spans the grid's two layers of depth.
    auto spec = open_box(6, 8, 2, {0.5F, 1.0F, 0.25F});
    // The inlets' face holds a reservoir patch through its full depth, as a
    // device gives each inlet its own media.
    spec.y_lower.patches = {{.region = {.begin = {0, 0}, .end = {2, 2}}, .values = {1.0F}}};
    const std::vector<microsimulator::FlowPort> ports{
        port(GridFace::y_lower, 0, 2, 2, FlowPortKind::speed, 3.0F),
        port(GridFace::y_lower, 4, 6, 2, FlowPortKind::speed, 1.0F),
        port(GridFace::y_upper, 0, 6, 2, FlowPortKind::pressure, 0.0F),
    };
    microsimulator::Simulation simulation;
    const auto result = simulation.solve_depth_averaged_port_flow(spec, ports);
    assert(result.report.solves == 2);
    assert(result.report.iterations > 0);
    assert(result.report.relative_residual <= 1.0e-6F);
    assert(result.ports.size() == 3);
    // A face is 0.5 by 0.25, and each inlet opens four of them.
    assert(std::abs(result.ports[0].mean_speed - 3.0F) <= 1.0e-5F);
    assert(std::abs(result.ports[1].mean_speed - 1.0F) <= 1.0e-5F);
    assert(std::abs(result.ports[0].flux - 1.5F) <= 1.0e-5F);
    assert(std::abs(result.ports[1].flux - 0.5F) <= 1.0e-5F);
    assert(std::abs(result.ports[2].flux + 2.0F) <= 1.0e-5F);
    assert(std::abs(result.ports[2].mean_speed + (2.0F / 1.5F)) <= 1.0e-5F);
    // The faster inlet needs the higher pressure, and both sit above the outlet.
    assert(result.ports[0].pressure > result.ports[1].pressure);
    assert(result.ports[1].pressure > result.ports[2].pressure);
    assert(result.ports[2].pressure == 0.0F);
    assert(largest_divergence(spec, result.field) <= 2.0e-5F);
    // The lower face is closed between the inlets.
    assert(result.field.y_faces[y_face(spec, 2, 0, 0)] == 0.0F);
    assert(result.field.y_faces[y_face(spec, 3, 0, 1)] == 0.0F);
    assert(result.field.y_faces[y_face(spec, 0, 0, 0)] > 0.0F);
  }

  {
    // An inlet on a face perpendicular to the outlet's turns the flow.
    const auto spec = open_box(5, 7, 1);
    const std::vector<microsimulator::FlowPort> ports{
        port(GridFace::x_lower, 1, 3, 1, FlowPortKind::speed, 2.0F),
        port(GridFace::y_upper, 0, 5, 1, FlowPortKind::pressure, 0.0F),
    };
    const auto result = microsimulator::solve_depth_averaged_port_flow_cpu(spec, ports, {});
    assert(result.report.solves == 1);
    assert(std::abs(result.ports[0].flux - 4.0F) <= 1.0e-5F);
    assert(std::abs(result.ports[1].flux + 4.0F) <= 1.0e-5F);
    assert(largest_divergence(spec, result.field) <= 2.0e-5F);
    // Flow enters along +x and leaves along +y.
    assert(result.field.x_faces[1] > 0.0F && result.field.x_faces[2] > 0.0F);
    assert(result.field.x_faces[0] == 0.0F);
    assert(result.field.y_faces[y_face(spec, 2, 7, 0)] > 0.0F);

    // The same port leaving at that speed draws the flow the other way.
    auto reversed = ports;
    reversed[0].value = -2.0F;
    const auto drawn = microsimulator::solve_depth_averaged_port_flow_cpu(spec, reversed, {});
    assert(std::abs(drawn.ports[0].flux + 4.0F) <= 1.0e-5F);
    assert(drawn.ports[0].pressure < 0.0F);
    assert(drawn.field.y_faces[y_face(spec, 2, 7, 0)] < 0.0F);
  }

  {
    // Ports over the whole lower and upper faces of an axis state the flow the
    // single-axis solve does, here around an obstacle with varying mobility.
    auto spec = duct(5, 8, 2, {0.8F, 1.2F, 0.6F});
    spec.obstacles.assign(spec.site_count(), 0);
    std::vector<float> mobility(spec.site_count(), 1.0F);
    for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
      for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
        for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
          const auto site = (static_cast<std::size_t>(x) * spec.shape.y + y) * spec.shape.z + z;
          spec.obstacles[site] = (x == 2 && y >= 3 && y <= 4) ? 1 : 0;
          mobility[site] = 0.5F + (0.25F * static_cast<float>(x));
        }
      }
    }
    const auto stated = microsimulator::solve_depth_averaged_flow_cpu(
        spec, mobility, {.mean_inlet_speed = 5.0F, .axis = microsimulator::FlowAxis::y});
    const std::vector<microsimulator::FlowPort> ports{
        port(GridFace::y_lower, 0, 5, 2, FlowPortKind::speed, 5.0F),
        port(GridFace::y_upper, 0, 5, 2, FlowPortKind::pressure, 0.0F),
    };
    const auto through = microsimulator::solve_depth_averaged_port_flow_cpu(spec, ports, mobility);
    const auto agree = [&](const std::vector<float>& actual, const std::vector<float>& expected) {
      assert(actual.size() == expected.size());
      for (std::size_t face = 0; face < actual.size(); ++face) {
        assert(std::abs(actual[face] - expected[face]) <= 2.0e-5F * stated.report.max_speed);
      }
    };
    agree(through.field.x_faces, stated.field.x_faces);
    agree(through.field.y_faces, stated.field.y_faces);
    agree(through.field.z_faces, stated.field.z_faces);
    assert(std::abs(through.report.max_speed - stated.report.max_speed) <=
           2.0e-5F * stated.report.max_speed);
  }

  {
    // Plane Poiseuille flow in physical units. With the walls half a spacing
    // h beyond the outermost sites of a gap H, the discrete profile carries
    // the mean speed G (H^2 / 12 + h^2 / 6) / viscosity under the pressure
    // gradient G, and the walls carry the stress G H / 2 that balances it.
    constexpr std::uint32_t nx = 16;
    constexpr std::uint32_t ny = 6;
    constexpr float viscosity = 2.5F;
    constexpr float mean_speed = 3.0F;
    const float h = 1.0F / static_cast<float>(nx);
    const auto spec = duct(nx, ny, 1, {h, 0.25F, 1.0F});
    microsimulator::Simulation simulation;
    const auto result = simulation.solve_resolved_flow(
        spec, {},
        {.mean_inlet_speed = mean_speed,
         .axis = microsimulator::FlowAxis::y,
         .viscosity = viscosity});
    const float gradient = viscosity * mean_speed / ((1.0F / 12.0F) + (h * h / 6.0F));
    assert(result.pressure.size() == spec.site_count());
    for (std::uint32_t x = 0; x < nx; ++x) {
      for (std::uint32_t y = 0; y + 1 < ny; ++y) {
        const auto here = result.pressure[(static_cast<std::size_t>(x) * ny) + y];
        const auto next = result.pressure[(static_cast<std::size_t>(x) * ny) + y + 1];
        assert(std::abs(((here - next) / 0.25F) - gradient) <= 2.0e-3F * gradient);
      }
    }
    // The analytic gradient 12 viscosity u / H^2 is within the 2 h^2 / H^2
    // of the discrete one.
    assert(std::abs(gradient - (12.0F * viscosity * mean_speed)) <=
           0.01F * 12.0F * viscosity * mean_speed);

    auto solved = spec;
    solved.velocity_field = result.field;
    const auto shear = simulation.wall_shear_stress(solved, viscosity);
    assert(shear.size() == spec.site_count());
    for (std::uint32_t x = 0; x < nx; ++x) {
      for (std::uint32_t y = 0; y < ny; ++y) {
        const auto value = shear[(static_cast<std::size_t>(x) * ny) + y];
        if (x == 0 || x + 1 == nx) {
          assert(std::abs(value - (0.5F * gradient)) <= 2.0e-3F * gradient);
        } else {
          assert(value == 0.0F);
        }
      }
    }
}

  {
    // Pressure ports alone drive the flow their difference draws. A gap of
    // height H and length L carries the mean speed H^2 (p_in - p_out) /
    // (12 viscosity L), and the pressure falls linearly between the ports.
    const auto spec = duct(3, 5, 1, {1.0F, 0.5F, 1.0F});
    const std::vector<microsimulator::FlowPort> ports{
        port(GridFace::y_lower, 0, 3, 1, FlowPortKind::pressure, 36.0F),
        port(GridFace::y_upper, 0, 3, 1, FlowPortKind::pressure, 12.0F),
    };
    const auto result = microsimulator::solve_depth_averaged_port_flow_cpu(spec, ports, {});
    assert(result.report.solves == 1);
    assert(std::ranges::all_of(result.field.y_faces,
                               [](float value) { return std::abs(value - 0.8F) <= 1.0e-5F; }));
    assert(result.ports[0].pressure == 36.0F && result.ports[1].pressure == 12.0F);
    assert(result.pressure.size() == spec.site_count());
    for (std::size_t site = 0; site < result.pressure.size(); ++site) {
      const auto along = static_cast<float>(site % 5);
      assert(std::abs(result.pressure[site] - (36.0F - (24.0F * (along + 0.5F) / 5.0F))) <=
             1.0e-4F);
    }

    // The same pressures across a fluid three times as viscous draw a third
    // of the speed.
    const auto thick = microsimulator::solve_depth_averaged_port_flow_cpu(spec, ports, {},
                                                                          {.viscosity = 3.0F});
    assert(std::ranges::all_of(thick.field.y_faces, [](float value) {
      return std::abs(value - (0.8F / 3.0F)) <= 1.0e-5F;
    }));
    assert(std::abs(result.ports[0].mean_speed - 0.8F) <= 1.0e-5F);
    assert(std::abs(result.ports[1].mean_speed + 0.8F) <= 1.0e-5F);
  }

  {
    // Ports that do not state a solvable flow are refused.
    const auto spec = open_box(4, 6, 2);
    const auto inlet = port(GridFace::y_lower, 0, 2, 2, FlowPortKind::speed, 1.0F);
    const auto outlet = port(GridFace::y_upper, 0, 4, 2, FlowPortKind::pressure, 0.0F);
    const auto solve = [&](const microsimulator::SignalGridSpec& grid,
                           std::vector<microsimulator::FlowPort> ports) {
      static_cast<void>(microsimulator::solve_depth_averaged_port_flow_cpu(grid, ports, {}));
    };
    solve(spec, {inlet, outlet});
    assert_throws<std::invalid_argument>([&] { solve(spec, {}); });
    assert_throws<std::invalid_argument>([&] { solve(spec, {inlet}); });
    assert_throws<std::invalid_argument>([&] { solve(spec, {outlet}); });
    assert_throws<std::invalid_argument>([&] {
      solve(spec, {inlet, port(GridFace::y_lower, 1, 3, 2, FlowPortKind::speed, 1.0F), outlet});
    });
    assert_throws<std::invalid_argument>(
        [&] { solve(spec, {port(GridFace::y_lower, 0, 5, 2, FlowPortKind::speed, 1.0F), outlet}); });
    assert_throws<std::invalid_argument>(
        [&] { solve(spec, {port(GridFace::y_lower, 2, 2, 2, FlowPortKind::speed, 1.0F), outlet}); });
    // A shallow-flow port spans its columns' depth and opens a side face.
    assert_throws<std::invalid_argument>(
        [&] { solve(spec, {port(GridFace::y_lower, 0, 2, 1, FlowPortKind::speed, 1.0F), outlet}); });
    auto capped = spec;
    capped.z_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
    assert_throws<std::invalid_argument>([&] {
      solve(capped, {{.face = GridFace::z_upper,
                      .patch = {.begin = {0, 0}, .end = {2, 2}},
                      .kind = FlowPortKind::speed,
                      .value = 1.0F},
                     outlet});
    });
    // A port needs a fixed boundary to open, and fluid behind it.
    auto closed = spec;
    closed.x_lower = {};
    closed.x_upper = {};
    assert_throws<std::invalid_argument>([&] {
      solve(closed, {port(GridFace::x_lower, 0, 2, 2, FlowPortKind::speed, 1.0F), outlet});
    });
    auto blocked = spec;
    blocked.obstacles.assign(blocked.site_count(), 0);
    for (std::uint32_t z = 0; z < 2; ++z) {
      blocked.obstacles[(0 * 6 + 0) * 2 + z] = 1;
      blocked.obstacles[(1 * 6 + 0) * 2 + z] = 1;
    }
    assert_throws<std::invalid_argument>([&] { solve(blocked, {inlet, outlet}); });
    // A wall across the box leaves the inlet no way to the outlet.
    auto walled = spec;
    walled.obstacles.assign(walled.site_count(), 0);
    for (std::uint32_t x = 0; x < 4; ++x) {
      for (std::uint32_t z = 0; z < 2; ++z) {
        walled.obstacles[(static_cast<std::size_t>(x) * 6 + 3) * 2 + z] = 1;
      }
    }
    assert_throws<std::runtime_error>([&] { solve(walled, {inlet, outlet}); });
  }

  {
    // Resolved flow through a port pair across a channel's whole width is the
    // single-axis solve: plane Poiseuille flow at the stated mean speed.
    constexpr std::uint32_t nx = 8;
    const auto spec = duct(nx, 6, 1, {1.0F / static_cast<float>(nx), 0.25F, 1.0F});
    const std::vector<microsimulator::FlowPort> ports{
        port(GridFace::y_lower, 0, nx, 1, FlowPortKind::speed, 1.0F),
        port(GridFace::y_upper, 0, nx, 1, FlowPortKind::pressure, 0.0F),
    };
    microsimulator::Simulation simulation;
    const auto result = simulation.solve_resolved_port_flow(spec, ports);
    const auto stated = simulation.solve_resolved_flow(
        spec, {}, {.mean_inlet_speed = 1.0F, .axis = microsimulator::FlowAxis::y});
    float max_error = 0.0F;
    for (std::uint32_t x = 0; x < nx; ++x) {
      const auto position = (static_cast<float>(x) + 0.5F) / static_cast<float>(nx);
      const auto exact = 6.0F * position * (1.0F - position);
      const auto solved = result.field.y_faces[y_face(spec, x, 3, 0)];
      max_error = std::max(max_error, std::abs(solved - exact));
      assert(std::abs(solved - stated.field.y_faces[y_face(spec, x, 3, 0)]) <= 2.0e-4F);
    }
    assert(max_error / 1.5F < 0.02F);
    assert(result.report.solves == 1);
    assert(result.report.outer_iterations > 0 && result.report.inner_iterations > 0);
    assert(result.report.divergence_rms < 2.0e-5F);
    // The channel's width is a gap between walls; its length runs port to port.
    assert(result.report.min_gap_voxels == nx);
    assert(std::abs(result.ports[0].mean_speed - 1.0F) <= 1.0e-5F);
    assert(std::abs(result.ports[1].mean_speed + 1.0F) <= 1.0e-4F);
    assert(result.ports[0].pressure > 0.0F);
  }

  {
    // A side inlet joins a main channel: each inlet carries its stated speed
    // and the outlet carries their sum.
    const auto spec = open_box(8, 10, 1, {0.25F, 0.25F, 1.0F});
    const std::vector<microsimulator::FlowPort> ports{
        port(GridFace::y_lower, 0, 8, 1, FlowPortKind::speed, 1.0F),
        port(GridFace::x_lower, 3, 6, 1, FlowPortKind::speed, 0.5F),
        port(GridFace::y_upper, 0, 8, 1, FlowPortKind::pressure, 0.0F),
    };
    const auto result = microsimulator::solve_resolved_port_flow_cpu(spec, ports, {});
    assert(result.report.solves == 2);
    assert(std::abs(result.ports[0].mean_speed - 1.0F) <= 1.0e-4F);
    assert(std::abs(result.ports[1].mean_speed - 0.5F) <= 1.0e-4F);
    // Fluxes are per unit depth: 8 faces and 3 faces, each 0.25 wide.
    assert(std::abs(result.ports[0].flux - 2.0F) <= 2.0e-4F);
    assert(std::abs(result.ports[1].flux - 0.375F) <= 2.0e-4F);
    assert(std::abs(result.ports[2].flux + 2.375F) <= 5.0e-4F);
    assert(result.report.divergence_rms < 5.0e-5F);
    assert(largest_divergence(spec, result.field) <= 5.0e-4F);
    // No-slip walls: the closed parts of the side face carry no flow.
    assert(result.field.x_faces[0] == 0.0F);
    assert(result.field.x_faces[4] > 0.0F);
  }

  {
    // A resolved port may open a z face, here a hole in the lid of a box.
    auto spec = open_box(4, 6, 3, {0.5F, 0.5F, 0.5F});
    spec.z_upper = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {0.0F}};
    const std::vector<microsimulator::FlowPort> ports{
        {.face = GridFace::z_upper,
         .patch = {.begin = {1, 1}, .end = {3, 3}},
         .kind = FlowPortKind::speed,
         .value = 0.8F},
        port(GridFace::y_upper, 0, 4, 3, FlowPortKind::pressure, 0.0F),
    };
    const auto result = microsimulator::solve_resolved_port_flow_cpu(spec, ports, {});
    assert(std::abs(result.ports[0].mean_speed - 0.8F) <= 1.0e-4F);
    assert(std::abs(result.ports[0].flux + result.ports[1].flux) <= 5.0e-4F);
    // Flow enters downward through the lid.
    const auto lid = [&](std::uint32_t x, std::uint32_t y) {
      return result.field.z_faces[(static_cast<std::size_t>(x) * 6 + y) * 4 + 3];
    };
    assert(lid(1, 1) < 0.0F && lid(2, 2) < 0.0F);
    assert(lid(0, 0) == 0.0F && lid(3, 4) == 0.0F);
    assert_throws<std::invalid_argument>(
        [&] { static_cast<void>(microsimulator::solve_resolved_port_flow_cpu(spec, {}, {})); });
  }

  {
    auto spec = duct(3, 4, 1);
    spec.obstacles.assign(spec.site_count(), 0);
    for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
      spec.obstacles[(static_cast<std::size_t>(x) * spec.shape.y) + 2] = 1;
    }
    assert_throws<std::runtime_error>(
        [&] { static_cast<void>(microsimulator::solve_depth_averaged_flow_cpu(spec, {})); });
    assert_throws<std::runtime_error>(
        [&] { static_cast<void>(microsimulator::solve_resolved_flow_cpu(spec, {})); });
  }

  {
    // A fluid step halves the duration until the fastest fluid moves at most
    // the Courant number of spacings, and is cut to what remains.
    const auto step_length = [](double density, float stated, double speed, double remaining) {
      return microsimulator::detail::inertial_step_length(
          density, stated, 0.5F, 2.0, [&] { return speed; }, 8.0, remaining);
    };
    assert(step_length(1.0, 0.0F, 0.0, 8.0) == 8.0);
    // The limits 0.5 * 2 / speed are 1, just under it, and 0.3.
    assert(step_length(1.0, 0.0F, 1.0, 8.0) == 1.0);
    assert(step_length(1.0, 0.0F, 1.001, 8.0) == 0.5);
    assert(step_length(1.0, 0.0F, 1.0 / 0.3, 8.0) == 0.25);
    assert(step_length(1.0, 0.0F, 1.0, 0.75) == 0.75);
    assert(step_length(1.0, 3.0F, 1.0, 8.0) == 3.0);
    assert(step_length(1.0, 3.0F, 1.0, 2.0) == 2.0);
    // An overshoot within rounding is not cut.
    assert(step_length(1.0, 3.0F, 1.0, 3.0 - 1.0e-6) == 3.0);
    assert(step_length(0.0, 3.0F, 1.0, 2.0) == 8.0);
  }

  {
    // Two ports drive opposite velocities on a face that is not their own, at
    // pressures so near one third that binary32 hardly tells them apart. Their
    // difference is the velocity there, so the pressures have to enter the
    // field as they were solved.
    const float nearly_three = 3.0F * (1.0F + 0x1p-20F);
    const std::vector<microsimulator::detail::PortFaces> faces{{.faces = {0}, .signed_area = 1.0},
                                                               {.faces = {1}, .signed_area = 1.0}};
    const std::vector<microsimulator::FlowPort> ports{
        {.face = GridFace::x_lower, .patch = {}, .kind = FlowPortKind::speed, .value = 1.0F},
        {.face = GridFace::y_lower, .patch = {}, .kind = FlowPortKind::speed, .value = 1.0F}};
    const auto solution = microsimulator::detail::superpose_port_flows(
        ports, faces, 1.0, [&](std::span<const float> held) {
          return microsimulator::detail::PortFlowSolve{
              .velocity = {3.0F * held[0], nearly_three * held[1], held[0] - held[1]},
              .pressure = {0.0}};
        });
    const double expected = (1.0 / 3.0) - (1.0 / static_cast<double>(nearly_three));
    assert(std::abs(solution.velocity[2] - expected) <= 1.0e-6 * expected);
  }

  {
    // Each pressure of a shallow solve goes to the site it was solved for.
    const auto spec = duct(2, 3, 1);
    const std::vector<std::uint32_t> sites{4, 0, 3};
    const std::vector<double> solved{1.5, -2.0, 0.25};
    const auto pressure = microsimulator::detail::scatter_depth_pressure(
        microsimulator::detail::FlowGridLayout(spec), sites, solved);
    assert((pressure == std::vector<double>{-2.0, 0.0, 0.0, 0.25, 1.5, 0.0}));
  }
}

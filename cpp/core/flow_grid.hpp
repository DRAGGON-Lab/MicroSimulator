#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <stdexcept>
#include <utility>
#include <vector>

#include "core/parallel.hpp"
#include "microsimulator/deposition.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::detail {

// Sites and faces handed to one thread at a time.
inline constexpr std::size_t flow_grain = 4096;

class FlowGridLayout {
 public:
  explicit FlowGridLayout(const SignalGridSpec& spec)
      : dimensions_{spec.shape.x, spec.shape.y, spec.shape.z},
        spacing_{spec.spacing.x, spec.spacing.y, spec.spacing.z} {
    face_counts_[0] = spec.x_face_count();
    face_counts_[1] = spec.y_face_count();
    face_counts_[2] = spec.z_face_count();
    face_offsets_[1] = face_counts_[0];
    face_offsets_[2] = face_counts_[0] + face_counts_[1];
    total_face_count_ = face_offsets_[2] + face_counts_[2];
  }

  [[nodiscard]] const std::array<std::uint32_t, 3>& dimensions() const noexcept {
    return dimensions_;
  }

  [[nodiscard]] const std::array<float, 3>& spacing() const noexcept {
    return spacing_;
  }

  [[nodiscard]] std::size_t site_count() const noexcept {
    return static_cast<std::size_t>(dimensions_[0]) * dimensions_[1] * dimensions_[2];
  }

  [[nodiscard]] std::size_t face_count(std::size_t component) const noexcept {
    return face_counts_[component];
  }

  [[nodiscard]] const std::array<std::size_t, 3>& face_counts() const noexcept {
    return face_counts_;
  }

  [[nodiscard]] const std::array<std::size_t, 3>& face_offsets() const noexcept {
    return face_offsets_;
  }

  [[nodiscard]] std::size_t total_face_count() const noexcept {
    return total_face_count_;
  }

  [[nodiscard]] std::size_t site_index(std::uint32_t x, std::uint32_t y,
                                       std::uint32_t z) const noexcept {
    return (static_cast<std::size_t>(x) * dimensions_[1] + y) * dimensions_[2] + z;
  }

  [[nodiscard]] std::array<std::uint32_t, 3> site_coordinates(std::size_t index) const noexcept {
    const auto z = static_cast<std::uint32_t>(index % dimensions_[2]);
    index /= dimensions_[2];
    const auto y = static_cast<std::uint32_t>(index % dimensions_[1]);
    return {static_cast<std::uint32_t>(index / dimensions_[1]), y, z};
  }

  [[nodiscard]] std::array<std::uint32_t, 3> face_dimensions(std::size_t component) const noexcept {
    auto result = dimensions_;
    ++result[component];
    return result;
  }

  [[nodiscard]] std::size_t local_face_index(std::size_t component, std::uint32_t x,
                                             std::uint32_t y, std::uint32_t z) const noexcept {
    if (component == 0) {
      return (static_cast<std::size_t>(x) * dimensions_[1] + y) * dimensions_[2] + z;
    }
    if (component == 1) {
      return (static_cast<std::size_t>(x) * (dimensions_[1] + 1) + y) * dimensions_[2] + z;
    }
    return (static_cast<std::size_t>(x) * dimensions_[1] + y) * (dimensions_[2] + 1) + z;
  }

  [[nodiscard]] std::size_t face_index(std::size_t component, std::uint32_t x, std::uint32_t y,
                                       std::uint32_t z) const noexcept {
    return face_offsets_[component] + local_face_index(component, x, y, z);
  }

  [[nodiscard]] std::pair<std::size_t, std::array<std::uint32_t, 3>> face_coordinates(
      std::size_t index) const noexcept {
    std::size_t component = 0;
    while (component < 2 && index >= face_offsets_[component] + face_counts_[component]) {
      ++component;
    }
    auto local = index - face_offsets_[component];
    const auto face_dims = face_dimensions(component);
    const auto z = static_cast<std::uint32_t>(local % face_dims[2]);
    local /= face_dims[2];
    const auto y = static_cast<std::uint32_t>(local % face_dims[1]);
    return {component, {static_cast<std::uint32_t>(local / face_dims[1]), y, z}};
  }

  [[nodiscard]] std::optional<std::size_t> adjacent_site(std::size_t component,
                                                         const std::array<std::uint32_t, 3>& face,
                                                         int side) const noexcept {
    auto site = face;
    if (side < 0) {
      if (face[component] == 0) {
        return std::nullopt;
      }
      --site[component];
    } else if (face[component] >= dimensions_[component]) {
      return std::nullopt;
    }
    return site_index(site[0], site[1], site[2]);
  }

  [[nodiscard]] std::optional<std::size_t> neighbor_site(std::size_t index, std::size_t axis,
                                                         int offset) const noexcept {
    auto site = site_coordinates(index);
    if (offset < 0) {
      if (site[axis] == 0) {
        return std::nullopt;
      }
      --site[axis];
    } else {
      if (site[axis] + 1 >= dimensions_[axis]) {
        return std::nullopt;
      }
      ++site[axis];
    }
    return site_index(site[0], site[1], site[2]);
  }

  [[nodiscard]] std::optional<std::size_t> neighbor_face(std::size_t index, std::size_t axis,
                                                         int offset) const noexcept {
    const auto [component, original] = face_coordinates(index);
    auto face = original;
    const auto face_dims = face_dimensions(component);
    if (offset < 0) {
      if (face[axis] == 0) {
        return std::nullopt;
      }
      --face[axis];
    } else {
      if (face[axis] + 1 >= face_dims[axis]) {
        return std::nullopt;
      }
      ++face[axis];
    }
    return face_index(component, face[0], face[1], face[2]);
  }

 private:
  std::array<std::uint32_t, 3> dimensions_{};
  std::array<float, 3> spacing_{};
  std::array<std::size_t, 3> face_counts_{};
  std::array<std::size_t, 3> face_offsets_{};
  std::size_t total_face_count_{0};
};

[[nodiscard]] inline float harmonic_mean(float first, float second) noexcept {
  const auto sum = first + second;
  return sum > 0.0F ? 2.0F * first * second / sum : 0.0F;
}

// The pressure held just outside each open exterior face of a grid, indexed as
// the grid's faces are. A face that is not open is closed to flow.
struct FlowBoundary {
  explicit FlowBoundary(std::size_t face_count) : open(face_count, 0), pressure(face_count, 0.0F) {
  }

  std::vector<std::uint8_t> open;
  std::vector<float> pressure;
};

// Opens both ends of one axis: the lower at pressure one and the upper at zero.
[[nodiscard]] inline FlowBoundary axis_flow_boundary(const FlowGridLayout& layout,
                                                     std::size_t axis) {
  FlowBoundary boundary(layout.total_face_count());
  const auto begin = layout.face_offsets()[axis];
  for (std::size_t index = begin; index < begin + layout.face_count(axis); ++index) {
    const auto face = layout.face_coordinates(index).second;
    if (face[axis] == 0) {
      boundary.open[index] = 1;
      boundary.pressure[index] = 1.0F;
    } else if (face[axis] == layout.dimensions()[axis]) {
      boundary.open[index] = 1;
    }
  }
  return boundary;
}

// Where a port's face lies: the axis it is normal to, whether it is that
// axis's upper face, and its two in-plane axes in x, y, z order.
struct PortFaceGeometry {
  std::size_t component{0};
  bool upper{false};
  std::array<std::size_t, 2> in_plane{};
};

[[nodiscard]] inline PortFaceGeometry port_face_geometry(GridFace face) {
  const auto index = static_cast<std::size_t>(face);
  const auto component = index / 2;
  if (component > 2) {
    throw std::invalid_argument("unknown flow port face");
  }
  constexpr std::array<std::array<std::size_t, 2>, 3> in_plane{{{1, 2}, {0, 2}, {0, 1}}};
  return {.component = component, .upper = index % 2 == 1, .in_plane = in_plane[component]};
}

// Calls body(face index, adjacent site index) for every exterior face of a
// grid that lies in a port's patch.
template <typename Body>
void for_each_port_face(const FlowGridLayout& layout, const FlowPort& port, const Body& body) {
  const auto geometry = port_face_geometry(port.face);
  std::array<std::uint32_t, 3> face{};
  face[geometry.component] = geometry.upper ? layout.dimensions()[geometry.component] : 0;
  for (auto first = port.patch.begin[0]; first < port.patch.end[0]; ++first) {
    for (auto second = port.patch.begin[1]; second < port.patch.end[1]; ++second) {
      face[geometry.in_plane[0]] = first;
      face[geometry.in_plane[1]] = second;
      const auto site = layout.adjacent_site(geometry.component, face, geometry.upper ? -1 : 1);
      body(layout.face_index(geometry.component, face[0], face[1], face[2]), *site);
    }
  }
}

// Holds each port's patch at that port's pressure.
[[nodiscard]] inline FlowBoundary port_flow_boundary(const FlowGridLayout& layout,
                                                     std::span<const FlowPort> ports,
                                                     std::span<const float> pressures) {
  if (ports.size() != pressures.size()) {
    throw std::logic_error("flow needs one pressure per port");
  }
  FlowBoundary boundary(layout.total_face_count());
  for (std::size_t port = 0; port < ports.size(); ++port) {
    for_each_port_face(layout, ports[port], [&](std::size_t face, std::size_t) {
      boundary.open[face] = 1;
      boundary.pressure[face] = pressures[port];
    });
  }
  return boundary;
}

// The three face arrays of a velocity field from one array of every face,
// checked against the grid they are for.
[[nodiscard]] inline SignalGridVelocityField make_velocity_field(const SignalGridSpec& spec,
                                                                 const FlowGridLayout& layout,
                                                                 std::span<const float> values) {
  if (values.size() != layout.total_face_count()) {
    throw std::invalid_argument("flow velocity does not match the grid's faces");
  }
  SignalGridVelocityField field;
  const auto offsets = layout.face_offsets();
  const auto counts = layout.face_counts();
  field.x_faces.assign(values.begin(), values.begin() + static_cast<std::ptrdiff_t>(counts[0]));
  field.y_faces.assign(values.begin() + static_cast<std::ptrdiff_t>(offsets[1]),
                       values.begin() + static_cast<std::ptrdiff_t>(offsets[1] + counts[1]));
  field.z_faces.assign(values.begin() + static_cast<std::ptrdiff_t>(offsets[2]), values.end());
  auto candidate = spec;
  candidate.velocity_field = field;
  for (auto& advection : candidate.advection) {
    advection = {};
  }
  candidate.validate();
  return field;
}

// The velocity of a field at the center of a site: the mean of its two
// opposing faces along each axis. Zero for a grid without a field.
[[nodiscard]] inline std::array<float, 3> site_velocity(const SignalGridSpec& spec,
                                                        const FlowGridLayout& layout,
                                                        std::size_t site) {
  if (!spec.velocity_field.has_value()) {
    return {};
  }
  const auto& field = *spec.velocity_field;
  const std::array<std::span<const float>, 3> faces{field.x_faces, field.y_faces, field.z_faces};
  const auto at = layout.site_coordinates(site);
  std::array<float, 3> velocity{};
  for (std::size_t component = 0; component < 3; ++component) {
    auto upper = at;
    ++upper[component];
    velocity[component] =
        0.5F * (faces[component][layout.local_face_index(component, at[0], at[1], at[2])] +
                faces[component][layout.local_face_index(component, upper[0], upper[1], upper[2])]);
  }
  return velocity;
}

// What cells exert on the fluid of a grid, from a deposit of four channels:
// each cell's drag on the fluid, and that drag times the fluid's velocity at
// the cell less the force the fluid exerted on the cell. The fluid then
// feels each cell's drag on its own velocity implicitly and receives the
// opposite of the force it exerted on the cell.
[[nodiscard]] inline FlowDrag make_flow_drag(const SignalGridSpec& spec,
                                             const BiomassDeposit& deposit, float viscosity) {
  const auto sites = spec.site_count();
  if (deposit.channel_count != 4 || deposit.channels.size() != 4 * sites) {
    throw std::invalid_argument("the drag of cells needs a deposit of four channels");
  }
  if (!std::isfinite(viscosity) || viscosity <= 0.0F) {
    throw std::invalid_argument("flow viscosity must be finite and positive");
  }
  FlowDrag cells;
  cells.drag.assign(sites, 0.0F);
  cells.source.assign(sites, {0.0F, 0.0F, 0.0F});
  parallel_for(sites, flow_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t site = begin; site < end; ++site) {
      if (spec.solid_site(site)) {
        continue;
      }
      cells.drag[site] = deposit.channels[site] / viscosity;
      for (std::size_t component = 0; component < 3; ++component) {
        cells.source[site][component] =
            deposit.channels[((component + 1) * sites) + site] / viscosity;
      }
    }
  });
  return cells;
}

// The faces through which one port carries flow, with what turns their summed
// velocities into the volume entering the grid per unit time.
struct PortFaces {
  std::vector<std::size_t> faces;
  // The area of one face, negative on an upper face, where positive velocity
  // leaves the grid.
  double signed_area{0.0};

  [[nodiscard]] double open_area() const noexcept {
    return std::abs(signed_area) * static_cast<double>(faces.size());
  }

  [[nodiscard]] double flux(std::span<const double> velocity) const {
    double sum = 0.0;
    for (const auto face : faces) {
      sum += velocity[face];
    }
    return sum * signed_area;
  }
};

[[nodiscard]] inline PortFaces make_port_faces(const FlowGridLayout& layout, const FlowPort& port,
                                               std::vector<std::size_t> open_faces) {
  const auto geometry = port_face_geometry(port.face);
  const auto area = static_cast<double>(layout.spacing()[geometry.in_plane[0]]) *
                    layout.spacing()[geometry.in_plane[1]];
  return {.faces = std::move(open_faces), .signed_area = geometry.upper ? -area : area};
}

// One solve of a port flow: the velocity on every face of the grid and the
// pressure at every site, in the units of the system that was solved.
struct PortFlowSolve {
  std::vector<float> velocity;
  std::vector<double> pressure;
};

struct PortFlowSolution {
  std::vector<float> velocity;
  // The pressure at every site, in Pa.
  std::vector<float> pressure;
  // Empty unless the solve kept it.
  FlowPortBasis basis;
  std::vector<FlowPortState> ports;
  std::uint32_t solves{0};
  float max_speed{0.0F};
};

// The flow a basis gives for the stated values of its ports: each pressure
// port at its pressure, and each speed port at the pressure that delivers its
// mean speed, found from the fluxes the unit flows carry through the ports.
[[nodiscard]] inline PortFlowSolution combine_port_flows(const FlowPortBasis& basis,
                                                         std::span<const FlowPort> ports) {
  const auto count = ports.size();
  if (basis.velocities.size() != count || basis.faces.size() != count) {
    throw std::logic_error("a port flow basis holds one flow for every port");
  }
  const auto flux = [&](std::size_t port, std::span<const float> velocity) {
    double sum = 0.0;
    for (const auto face : basis.faces[port]) {
      sum += velocity[face];
    }
    return sum * basis.signed_areas[port];
  };
  const auto open_area = [&](std::size_t port) {
    return std::abs(basis.signed_areas[port]) * static_cast<double>(basis.faces[port].size());
  };
  std::vector<double> pressures(count, 0.0);
  std::vector<std::size_t> driven;
  for (std::size_t port = 0; port < count; ++port) {
    if (ports[port].kind == FlowPortKind::speed) {
      driven.push_back(port);
    } else {
      pressures[port] = static_cast<double>(ports[port].value) / basis.pressure_scale;
    }
  }
  if (!driven.empty()) {
    // response[m][j] is the flux through speed port m when speed port j
    // alone holds unit pressure; the last column is what remains to deliver.
    const auto unknowns = driven.size();
    std::vector<std::vector<double>> response(unknowns, std::vector<double>(unknowns + 1, 0.0));
    for (std::size_t m = 0; m < unknowns; ++m) {
      for (std::size_t j = 0; j < unknowns; ++j) {
        response[m][j] = flux(driven[m], basis.velocities[driven[j]]);
      }
      double held = basis.driven_velocity.empty() ? 0.0 : flux(driven[m], basis.driven_velocity);
      for (std::size_t port = 0; port < count; ++port) {
        if (ports[port].kind == FlowPortKind::pressure) {
          held += pressures[port] * flux(driven[m], basis.velocities[port]);
        }
      }
      response[m][unknowns] =
          (static_cast<double>(ports[driven[m]].value) * open_area(driven[m])) - held;
    }
    for (std::size_t column = 0; column < unknowns; ++column) {
      auto pivot = column;
      for (std::size_t row = column + 1; row < unknowns; ++row) {
        if (std::abs(response[row][column]) > std::abs(response[pivot][column])) {
          pivot = row;
        }
      }
      if (response[pivot][column] == 0.0) {
        throw std::runtime_error("a speed port carries no flow: no pressure port is reachable");
      }
      std::swap(response[column], response[pivot]);
      for (std::size_t row = 0; row < unknowns; ++row) {
        if (row == column) {
          continue;
        }
        const auto factor = response[row][column] / response[column][column];
        for (std::size_t entry = column; entry <= unknowns; ++entry) {
          response[row][entry] -= factor * response[column][entry];
        }
      }
    }
    for (std::size_t j = 0; j < unknowns; ++j) {
      pressures[driven[j]] = response[j][unknowns] / response[j][j];
    }
  }

  const auto face_count = basis.velocities.front().size();
  const auto site_count = basis.pressures.front().size();
  std::vector<double> velocity(face_count, 0.0);
  std::vector<double> pressure(site_count, 0.0);
  if (!basis.driven_velocity.empty()) {
    for (std::size_t face = 0; face < face_count; ++face) {
      velocity[face] = basis.driven_velocity[face];
    }
    for (std::size_t site = 0; site < site_count; ++site) {
      pressure[site] = basis.driven_pressure[site];
    }
  }
  for (std::size_t port = 0; port < count; ++port) {
    if (pressures[port] == 0.0) {
      continue;
    }
    for (std::size_t face = 0; face < face_count; ++face) {
      velocity[face] += pressures[port] * static_cast<double>(basis.velocities[port][face]);
    }
    for (std::size_t site = 0; site < site_count; ++site) {
      pressure[site] += pressures[port] * basis.pressures[port][site];
    }
  }
  PortFlowSolution solution;
  solution.velocity.resize(face_count);
  for (std::size_t face = 0; face < face_count; ++face) {
    solution.velocity[face] = static_cast<float>(velocity[face]);
    if (!std::isfinite(solution.velocity[face])) {
      throw std::runtime_error("flow solve produced a non-finite velocity");
    }
    solution.max_speed = std::max(solution.max_speed, std::abs(solution.velocity[face]));
  }
  solution.pressure.resize(site_count);
  for (std::size_t site = 0; site < site_count; ++site) {
    solution.pressure[site] = static_cast<float>(pressure[site] * basis.pressure_scale);
  }
  for (std::size_t port = 0; port < count; ++port) {
    const auto carried = flux(port, solution.velocity);
    solution.ports.push_back({
        .pressure = static_cast<float>(pressures[port] * basis.pressure_scale),
        .flux = static_cast<float>(carried),
        .mean_speed = static_cast<float>(carried / open_area(port)),
    });
  }
  return solution;
}

// The basis of a port flow: one solve for every port held alone at unit
// pressure, with what the device's cells drive. `solve(pressures)` is as for
// superpose_port_flows.
template <typename Solve>
[[nodiscard]] FlowPortBasis port_flow_basis(std::span<const PortFaces> faces, double pressure_scale,
                                            Solve&& solve, std::optional<PortFlowSolve> by_cells,
                                            std::uint32_t& solves) {
  if (!std::isfinite(pressure_scale) || pressure_scale <= 0.0) {
    throw std::invalid_argument("flow viscosity must be finite and positive");
  }
  FlowPortBasis basis;
  basis.pressure_scale = pressure_scale;
  for (const auto& port : faces) {
    basis.faces.push_back(port.faces);
    basis.signed_areas.push_back(port.signed_area);
  }
  if (by_cells.has_value()) {
    ++solves;
    basis.driven_velocity = std::move(by_cells->velocity);
    basis.driven_pressure = std::move(by_cells->pressure);
  }
  for (std::size_t port = 0; port < faces.size(); ++port) {
    std::vector<float> unit(faces.size(), 0.0F);
    unit[port] = 1.0F;
    PortFlowSolve solved = solve(std::span<const float>(unit));
    ++solves;
    basis.velocities.push_back(std::move(solved.velocity));
    basis.pressures.push_back(std::move(solved.pressure));
  }
  return basis;
}

// The field that carries each speed port's stated mean speed and holds each
// pressure port at its stated pressure. `solve(pressures)` returns the
// PortFlowSolve that holds each port at the given pressure, in the units of
// the solved system; `pressure_scale` turns those into Pa. Port fluxes are
// linear in the pressures, so one solve for each speed port held alone at
// pressure one gives the pressures that deliver the stated speeds, and the
// field is the same combination of the solved fields.
template <typename Solve>
[[nodiscard]] PortFlowSolution superpose_port_flows(std::span<const FlowPort> ports,
                                                    std::span<const PortFaces> faces,
                                                    double pressure_scale, Solve&& solve,
                                                    std::optional<PortFlowSolve> by_cells = {},
                                                    bool keep_basis = false) {
  if (!std::isfinite(pressure_scale) || pressure_scale <= 0.0) {
    throw std::invalid_argument("flow viscosity must be finite and positive");
  }
  if (ports.size() != faces.size()) {
    throw std::logic_error("flow needs the faces of every port");
  }
  if (keep_basis) {
    std::uint32_t solves = 0;
    auto basis = port_flow_basis(faces, pressure_scale, solve, std::move(by_cells), solves);
    auto combined = combine_port_flows(basis, ports);
    combined.basis = std::move(basis);
    combined.solves = solves;
    return combined;
  }
  std::vector<std::size_t> driven;
  std::vector<float> held(ports.size(), 0.0F);
  bool holds_pressure = false;
  for (std::size_t port = 0; port < ports.size(); ++port) {
    if (ports[port].kind == FlowPortKind::speed) {
      driven.push_back(port);
    } else {
      held[port] = static_cast<float>(static_cast<double>(ports[port].value) / pressure_scale);
      holds_pressure = holds_pressure || ports[port].value != 0.0F;
    }
  }

  PortFlowSolution solution;
  std::vector<double> velocity;
  std::vector<double> pressure;
  const auto add = [&](const PortFlowSolve& solved, double weight) {
    if (velocity.empty()) {
      velocity.assign(solved.velocity.size(), 0.0);
      pressure.assign(solved.pressure.size(), 0.0);
    }
    if (solved.velocity.size() != velocity.size() || solved.pressure.size() != pressure.size()) {
      throw std::logic_error("port flow solves disagree on the grid");
    }
    for (std::size_t face = 0; face < velocity.size(); ++face) {
      velocity[face] += weight * static_cast<double>(solved.velocity[face]);
    }
    for (std::size_t site = 0; site < pressure.size(); ++site) {
      pressure[site] += weight * solved.pressure[site];
    }
  };
  // What the device's cells drive with every port at zero pressure adds to
  // the flow the ports drive.
  if (by_cells.has_value()) {
    ++solution.solves;
    add(*by_cells, 1.0);
  }
  if (holds_pressure) {
    const PortFlowSolve solved = solve(std::span<const float>(held));
    ++solution.solves;
    add(solved, 1.0);
  }

  std::vector<float> pressures = held;
  if (!driven.empty()) {
    // response[m][j] is the flux through speed port m when speed port j alone
    // is held at pressure one.
    const auto count = driven.size();
    std::vector<PortFlowSolve> fields;
    std::vector<std::vector<double>> response(count, std::vector<double>(count + 1, 0.0));
    for (std::size_t j = 0; j < count; ++j) {
      std::vector<float> unit(ports.size(), 0.0F);
      unit[driven[j]] = 1.0F;
      fields.push_back(solve(std::span<const float>(unit)));
      ++solution.solves;
      const std::vector<double> field(fields.back().velocity.begin(), fields.back().velocity.end());
      for (std::size_t m = 0; m < count; ++m) {
        response[m][j] = faces[driven[m]].flux(field);
      }
    }
    for (std::size_t m = 0; m < count; ++m) {
      const auto& port = faces[driven[m]];
      const auto base = velocity.empty() ? 0.0 : port.flux(velocity);
      response[m][count] = static_cast<double>(ports[driven[m]].value) * port.open_area() - base;
    }
    // Gaussian elimination with partial pivoting on the augmented matrix.
    for (std::size_t column = 0; column < count; ++column) {
      auto pivot = column;
      for (std::size_t row = column + 1; row < count; ++row) {
        if (std::abs(response[row][column]) > std::abs(response[pivot][column])) {
          pivot = row;
        }
      }
      if (response[pivot][column] == 0.0) {
        throw std::runtime_error("a speed port carries no flow: no pressure port is reachable");
      }
      std::swap(response[column], response[pivot]);
      for (std::size_t row = 0; row < count; ++row) {
        if (row == column) {
          continue;
        }
        const auto factor = response[row][column] / response[column][column];
        for (std::size_t entry = column; entry <= count; ++entry) {
          response[row][entry] -= factor * response[column][entry];
        }
      }
    }
    for (std::size_t j = 0; j < count; ++j) {
      const auto pressure = response[j][count] / response[j][j];
      pressures[driven[j]] = static_cast<float>(pressure);
      add(fields[j], pressure);
    }
  }

  solution.pressure.resize(pressure.size());
  for (std::size_t site = 0; site < pressure.size(); ++site) {
    solution.pressure[site] = static_cast<float>(pressure[site] * pressure_scale);
  }
  solution.velocity.resize(velocity.size());
  for (std::size_t face = 0; face < velocity.size(); ++face) {
    solution.velocity[face] = static_cast<float>(velocity[face]);
    if (!std::isfinite(solution.velocity[face])) {
      throw std::runtime_error("flow solve produced a non-finite velocity");
    }
    solution.max_speed = std::max(solution.max_speed, std::abs(solution.velocity[face]));
  }
  for (std::size_t port = 0; port < ports.size(); ++port) {
    const auto flux = faces[port].flux(velocity);
    solution.ports.push_back({
        .pressure = static_cast<float>(static_cast<double>(pressures[port]) * pressure_scale),
        .flux = static_cast<float>(flux),
        .mean_speed = static_cast<float>(flux / faces[port].open_area()),
    });
  }
  return solution;
}

// The faces each port carries flow through.
[[nodiscard]] inline std::vector<PortFaces> open_port_faces(const SignalGridSpec& spec,
                                                            const FlowGridLayout& layout,
                                                            std::span<const FlowPort> ports) {
  std::vector<PortFaces> faces;
  for (const auto& port : ports) {
    std::vector<std::size_t> open;
    for_each_port_face(layout, port, [&](std::size_t face, std::size_t site) {
      if (!spec.solid_site(site)) {
        open.push_back(face);
      }
    });
    faces.push_back(make_port_faces(layout, port, std::move(open)));
  }
  return faces;
}

struct ScaledVelocity {
  SignalGridVelocityField field;
  float solved_mean{0.0F};
  float max_speed{0.0F};
  float factor{1.0F};
};

[[nodiscard]] inline ScaledVelocity scale_velocity(const SignalGridSpec& spec,
                                                   const FlowGridLayout& layout,
                                                   std::span<const float> values,
                                                   std::span<const std::uint8_t> open_inlet,
                                                   float requested_mean,
                                                   std::span<const float> driven = {}) {
  if ((!driven.empty() && driven.size() != values.size()) ||
      values.size() != layout.total_face_count() || open_inlet.size() != values.size()) {
    throw std::invalid_argument("flow velocity scaling arrays have inconsistent sizes");
  }
  double inlet_sum = 0.0, driven_inlet_sum = 0.0;
  std::size_t inlet_count = 0;
  float peak = 0.0F;
  for (std::size_t index = 0; index < values.size(); ++index) {
    if (!std::isfinite(values[index])) {
      throw std::runtime_error("flow solve produced a non-finite velocity");
    }
    peak = std::max(peak, std::abs(values[index]));
    if (open_inlet[index] != 0) {
      inlet_sum += values[index];
      if (!driven.empty()) driven_inlet_sum += driven[index];
      ++inlet_count;
    }
  }
  if (inlet_count == 0) {
    throw std::logic_error("flow solve has no open inlet faces");
  }
  const auto solved_mean = static_cast<float>(inlet_sum / static_cast<double>(inlet_count));
  if (peak == 0.0F || solved_mean <= 1.0e-9F * peak) {
    throw std::runtime_error("the device carries no through-flow: the outlet is unreachable");
  }
  const auto driven_mean = static_cast<float>(driven_inlet_sum / static_cast<double>(inlet_count));
  const auto factor = (requested_mean - driven_mean) / solved_mean;
  std::vector<float> scaled(values.size());
  float scaled_peak = 0.0F;
  for (std::size_t index = 0; index < values.size(); ++index) {
    scaled[index] = values[index] * factor + (driven.empty() ? 0.0F : driven[index]);
    if (!std::isfinite(scaled[index]))
      throw std::runtime_error("non-finite combined flow velocity");
    scaled_peak = std::max(scaled_peak, std::abs(scaled[index]));
  }

  auto field = make_velocity_field(spec, layout, scaled);
  return {.field = std::move(field),
          .solved_mean = solved_mean,
          .max_speed = scaled_peak,
          .factor = factor};
}

}  // namespace microsimulator::detail

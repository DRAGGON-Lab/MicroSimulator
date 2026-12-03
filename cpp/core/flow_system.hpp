#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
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

// One pressure unknown per x/y column. The 2D solver returns depth-integrated
// flux q; lifting q to voxel faces is a conservative transport reconstruction.
class ShallowFlowReduction {
 public:
  ShallowFlowReduction(const SignalGridSpec& spec, std::span<const float> mobility,
                       const FlowDrag& cells = {})
      : original_(spec), original_layout_(spec), grid_(spec), reduced_layout_(spec) {
    spec.validate();
    if ((!cells.drag.empty() && cells.drag.size() != spec.site_count()) ||
        (!cells.source.empty() && cells.source.size() != spec.site_count())) {
      throw std::invalid_argument("the drag of cells must hold one value per grid site");
    }
    if (!mobility.empty() && mobility.size() != spec.site_count()) {
      throw std::invalid_argument("flow mobility must hold one value per grid site");
    }
    grid_.shape.z = 1;
    grid_.velocity_field.reset();
    grid_.reaction.reset();
    grid_.z_lower = {};
    grid_.z_upper = {};
    // The grid of columns keeps each side's boundary kind, which says where a
    // port may open. Reservoir patches index the original grid's depth and
    // play no part in the flow.
    for (auto* boundary : {&grid_.x_lower, &grid_.x_upper, &grid_.y_lower, &grid_.y_upper}) {
      boundary->patches.clear();
    }
    const auto columns = grid_.site_count();
    grid_.obstacles.assign(columns, 1);
    heights_.assign(columns, 0.0F);
    conductance_.assign(columns, 0.0F);
    std::uint32_t common_bottom = spec.shape.z;
    float max_height = 0.0F;
    for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
      for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
        const auto column = static_cast<std::size_t>(x) * spec.shape.y + y;
        bool started = false, ended = false;
        float value = 1.0F;
        for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
          const auto site = original_layout_.site_index(x, y, z);
          if (!mobility.empty() && (!std::isfinite(mobility[site]) || mobility[site] < 0.0F)) {
            throw std::invalid_argument("flow mobility must be finite and non-negative");
          }
          if (spec.solid_site(site)) {
            if (started) ended = true;
            continue;
          }
          if (ended)
            throw std::invalid_argument(
                "shallow flow needs contiguous fluid columns; use resolved flow");
          const float next = mobility.empty() ? 1.0F : mobility[site];
          if (!started) {
            if (common_bottom == spec.shape.z) common_bottom = z;
            if (z != common_bottom)
              throw std::invalid_argument(
                  "shallow flow needs a common planar floor; use resolved flow");
            value = next;
          } else if (std::abs(next - value) > 2.0e-6F * std::max(std::abs(value), std::abs(next))) {
            throw std::invalid_argument(
                "shallow-flow mobility must be constant through each depth column");
          }
          started = true;
          heights_[column] += spec.spacing.z;
        }
        if (started) {
          grid_.obstacles[column] = 0;
          conductance_[column] = heights_[column] * value;
          max_height = std::max(max_height, heights_[column]);
        }
      }
    }
    bottom_ = common_bottom;
    max_height_ = max_height;
    if (mobility.empty() && max_height > 0.0F) {
      for (std::size_t i = 0; i < columns; ++i) {
        const auto relative_height = heights_[i] / max_height;
        conductance_[i] *= relative_height * relative_height;
      }
    }
    // Cells add their drag to that of the floor and roof. A column of gap H
    // and depth-averaged drag d has its mobility divided by 1 + H^2 d / 12,
    // and the depth-averaged force of its cells drives it as a pressure
    // gradient does, in the units of the reduced system.
    if (!cells.empty()) {
      if (!cells.source.empty()) {
        force_.assign(columns, {0.0F, 0.0F});
      }
      for (std::size_t column = 0; column < columns; ++column) {
        if (conductance_[column] == 0.0F) {
          continue;
        }
        double drag = 0.0;
        std::array<double, 2> source{};
        std::uint32_t fluid = 0;
        for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
          const auto site = (column * spec.shape.z) + z;
          if (spec.solid_site(site)) {
            continue;
          }
          ++fluid;
          if (!cells.drag.empty()) {
            if (!std::isfinite(cells.drag[site]) || cells.drag[site] < 0.0F) {
              throw std::invalid_argument("the drag of cells must be finite and non-negative");
            }
            drag += cells.drag[site];
          }
          if (!cells.source.empty()) {
            source[0] += cells.source[site][0];
            source[1] += cells.source[site][1];
          }
        }
        const auto height = static_cast<double>(heights_[column]);
        const auto count = static_cast<double>(fluid);
        conductance_[column] =
            static_cast<float>(static_cast<double>(conductance_[column]) /
                               (1.0 + (height * height * (drag / count) / 12.0)));
        const auto scale = static_cast<double>(max_height) * max_height / 12.0;
        if (!force_.empty()) {
          force_[column] = {static_cast<float>(scale * source[0] / count),
                            static_cast<float>(scale * source[1] / count)};
        }
      }
    }
    for (std::size_t i = 0; i < columns; ++i)
      if (conductance_[i] == 0.0F) grid_.obstacles[i] = 1;
    reduced_layout_ = FlowGridLayout(grid_);
  }

  // The force of the cells of each column on its fluid, as the pressure
  // gradient that would drive it alike. Empty where no cells act.
  [[nodiscard]] const std::vector<std::array<float, 2>>& column_force() const noexcept {
    return force_;
  }

  // The grid of columns: the original's x and y with a single z layer, solid
  // wherever a column carries no flow.
  const SignalGridSpec& grid() const {
    return grid_;
  }
  const FlowGridLayout& original_layout() const {
    return original_layout_;
  }
  const FlowGridLayout& reduced_layout() const {
    return reduced_layout_;
  }
  const std::vector<float>& conductance() const {
    return conductance_;
  }

  // What turns a pressure of the reduced system into Pa. The system's
  // mobility is relative to that of the tallest column, whose gap of height H
  // has the mobility H^2 / (12 viscosity) of flow between parallel plates.
  [[nodiscard]] double pressure_scale(float viscosity) const {
    return 12.0 * static_cast<double>(viscosity) /
           (static_cast<double>(max_height_) * static_cast<double>(max_height_));
  }

  // The pressure of each column at every fluid site of it, and zero in solid.
  [[nodiscard]] std::vector<double> lift_pressure(std::span<const double> columns) const {
    if (columns.size() != conductance_.size()) {
      throw std::logic_error("shallow pressure size mismatch");
    }
    std::vector<double> pressure(original_layout_.site_count(), 0.0);
    for (std::size_t site = 0; site < pressure.size(); ++site) {
      const auto column = site / original_.shape.z;
      if (!original_.solid_site(site) && conductance_[column] > 0.0F) {
        pressure[site] = columns[column];
      }
    }
    return pressure;
  }

  // A port of the original grid as a port of the grid of columns. A port must
  // open an x or y face and span every fluid site of each column it reaches.
  FlowPort reduced_port(const FlowPort& port) const {
    const auto geometry = port_face_geometry(port.face);
    if (geometry.component == 2) {
      throw std::invalid_argument("a shallow-flow port cannot open a z face; use resolved flow");
    }
    std::array<std::uint32_t, 3> site{};
    if (geometry.upper) {
      site[geometry.component] = original_layout_.dimensions()[geometry.component] - 1;
    }
    for (auto along = port.patch.begin[0]; along < port.patch.end[0]; ++along) {
      site[geometry.in_plane[0]] = along;
      for (std::uint32_t z = bottom_; z < original_.shape.z; ++z) {
        if (original_.solid_site(original_layout_.site_index(site[0], site[1], z))) break;
        if (z < port.patch.begin[1] || z >= port.patch.end[1]) {
          throw std::invalid_argument(
              "a shallow-flow port must span the full depth of its columns; use resolved flow");
        }
      }
    }
    auto reduced = port;
    reduced.patch.begin[1] = 0;
    reduced.patch.end[1] = 1;
    return reduced;
  }

  std::vector<FlowPort> reduced_ports(std::span<const FlowPort> ports) const {
    std::vector<FlowPort> reduced;
    reduced.reserve(ports.size());
    for (const auto& port : ports) {
      reduced.push_back(reduced_port(port));
    }
    return reduced;
  }

  // The faces of the original grid through which a port carries flow: those
  // of its patch that open onto a column with conductance.
  std::vector<std::size_t> open_port_faces(const FlowPort& port) const {
    std::vector<std::size_t> faces;
    for_each_port_face(original_layout_, port, [&](std::size_t face, std::size_t site) {
      if (!original_.solid_site(site) && conductance_[site / original_.shape.z] > 0.0F) {
        faces.push_back(face);
      }
    });
    return faces;
  }

  // Integrate the imposed pressure-gradient-equivalent body force across each
  // half cell in series. Only open faces carry this part of the flux.
  std::vector<float> body_flux(std::span<const std::array<float, 2>> force,
                               const FlowBoundary& boundary) const {
    if (force.size() != conductance_.size()) {
      throw std::invalid_argument("shallow flow needs one in-plane body force per column");
    }
    for (const auto& f : force) {
      if (!std::isfinite(f[0]) || !std::isfinite(f[1])) {
        throw std::invalid_argument("shallow-flow body force must be finite");
      }
    }
    std::vector<float> flux(reduced_layout_.total_face_count());
    for (std::size_t i = 0; i < flux.size(); ++i) {
      const auto [axis, face] = reduced_layout_.face_coordinates(i);
      if (axis == 2) continue;
      const auto lower = reduced_layout_.adjacent_site(axis, face, -1);
      const auto upper = reduced_layout_.adjacent_site(axis, face, 1);
      if (lower && upper) {
        flux[i] = harmonic_mean(conductance_[*lower], conductance_[*upper]) *
                  (0.5F * force[*lower][axis] + 0.5F * force[*upper][axis]);
      } else if (boundary.open[i]) {
        const auto site = lower ? *lower : *upper;
        flux[i] = conductance_[site] * force[site][axis];
      }
    }
    return flux;
  }

  std::vector<float> lift(std::span<const float> flux) const {
    if (flux.size() != reduced_layout_.total_face_count())
      throw std::logic_error("shallow flux size mismatch");
    std::vector<float> velocity(original_layout_.total_face_count(), 0.0F);
    for (std::size_t index = 0; index < velocity.size(); ++index) {
      const auto [component, face] = original_layout_.face_coordinates(index);
      if (component == 2) continue;
      const auto lower = original_layout_.adjacent_site(component, face, -1);
      const auto upper = original_layout_.adjacent_site(component, face, 1);
      if ((lower && original_.solid_site(*lower)) || (upper && original_.solid_site(*upper)))
        continue;
      // An exterior face has one column; a closed one carries no flux.
      const auto low_column = lower ? *lower / original_.shape.z : *upper / original_.shape.z;
      const auto high_column = upper ? *upper / original_.shape.z : low_column;
      const auto height = std::min(heights_[low_column], heights_[high_column]);
      if (height > 0.0F)
        velocity[index] = flux[reduced_layout_.face_index(component, face[0], face[1], 0)] / height;
    }
    // Integrate horizontal divergence upward, spreading the small column
    // pressure residual uniformly over depth so both floor and roof stay closed.
    for (std::uint32_t x = 0; x < original_.shape.x; ++x) {
      for (std::uint32_t y = 0; y < original_.shape.y; ++y) {
        std::vector<double> horizontal;
        double sum = 0.0;
        for (std::uint32_t z = bottom_; z < original_.shape.z; ++z) {
          if (original_.solid_site(original_layout_.site_index(x, y, z))) break;
          const double dx = (velocity[original_layout_.face_index(0, x + 1, y, z)] -
                             velocity[original_layout_.face_index(0, x, y, z)]) /
                            original_.spacing.x;
          const double dy = (velocity[original_layout_.face_index(1, x, y + 1, z)] -
                             velocity[original_layout_.face_index(1, x, y, z)]) /
                            original_.spacing.y;
          horizontal.push_back(dx + dy);
          sum += dx + dy;
        }
        if (horizontal.empty()) continue;
        const double mean = sum / static_cast<double>(horizontal.size());
        double vertical = 0.0;
        for (std::size_t k = 0; k + 1 < horizontal.size(); ++k) {
          vertical -= original_.spacing.z * (horizontal[k] - mean);
          velocity[original_layout_.face_index(
              2, x, y, bottom_ + static_cast<std::uint32_t>(k) + 1)] = static_cast<float>(vertical);
        }
      }
    }
    return velocity;
  }

  // The faces of the original grid's lower `axis` face that carry flow.
  std::vector<std::uint8_t> open_inlet_faces(std::size_t axis) const {
    std::vector<std::uint8_t> result(original_layout_.total_face_count(), 0);
    for (std::size_t index = 0; index < result.size(); ++index) {
      const auto [component, face] = original_layout_.face_coordinates(index);
      if (component != axis || face[component] != 0) continue;
      const auto site = original_layout_.adjacent_site(component, face, 1);
      if (site && !original_.solid_site(*site) && conductance_[*site / original_.shape.z] > 0.0F)
        result[index] = 1;
    }
    return result;
  }

 private:
  const SignalGridSpec& original_;
  FlowGridLayout original_layout_;
  SignalGridSpec grid_;
  FlowGridLayout reduced_layout_;
  std::vector<float> heights_, conductance_;
  std::vector<std::array<float, 2>> force_;
  std::uint32_t bottom_{0};
  float max_height_{0.0F};
};

// The pressure equation of depth-averaged flow: conductance-weighted
// differences between neighboring sites, with the pressure of a FlowBoundary
// held half a spacing outside each open exterior face.
// A depth-averaged pressure system over its active sites alone: those whose
// pressure the system determines. A device that is mostly wall has few of
// them, and a solve over this form costs what they cost.
struct ActiveDepthSystem {
  // Marks a neighbor that is off the grid or carries no conductance.
  static constexpr std::uint32_t no_neighbor = std::numeric_limits<std::uint32_t>::max();

  // The active sites, ascending. Every other array is in their order.
  std::vector<std::uint32_t> sites;
  // Six per active site, lower then upper along x, y and z: the neighbor's
  // place among the active sites, and the harmonic mean of the two
  // mobilities, which the operator scales by the inverse square spacing.
  std::vector<std::uint32_t> neighbors;
  std::vector<float> conductance;
  std::vector<float> diagonal;
  std::vector<float> right_hand_side;
  std::vector<float> boundary_conductance;

  [[nodiscard]] std::size_t size() const noexcept {
    return sites.size();
  }
};

class DepthAveragedFlowSystem {
 public:
  DepthAveragedFlowSystem(const SignalGridSpec& spec, std::span<const float> mobility,
                          const FlowBoundary& boundary, std::span<const float> body_flux = {})
      : spec_(spec),
        layout_(spec),
        mobility_(layout_.site_count(), 1.0F),
        diagonal_(layout_.site_count()),
        right_hand_side_(layout_.site_count()),
        boundary_conductance_(layout_.site_count()),
        face_conductance_(layout_.total_face_count()),
        face_pressure_(layout_.total_face_count()) {
    if (boundary.open.size() != layout_.total_face_count() ||
        boundary.pressure.size() != layout_.total_face_count()) {
      throw std::logic_error("flow boundary does not match the grid's faces");
    }
    if (!body_flux.empty() && body_flux.size() != layout_.total_face_count()) {
      throw std::logic_error("body flux does not match the grid's faces");
    }
    if (!mobility.empty()) {
      if (mobility.size() != layout_.site_count()) {
        throw std::invalid_argument("flow mobility must hold one value per grid site");
      }
      std::copy(mobility.begin(), mobility.end(), mobility_.begin());
    }
    for (std::size_t site = 0; site < mobility_.size(); ++site) {
      if (!std::isfinite(mobility_[site]) || mobility_[site] < 0.0F) {
        throw std::invalid_argument("flow mobility values must be finite and non-negative");
      }
      if (spec_.solid_site(site)) {
        mobility_[site] = 0.0F;
      }
    }

    bool open = false;
    for (std::size_t site = 0; site < layout_.site_count(); ++site) {
      const auto value = mobility_[site];
      if (value == 0.0F) {
        continue;
      }
      const auto coordinates = layout_.site_coordinates(site);
      for (std::size_t component = 0; component < 3; ++component) {
        const auto spacing = layout_.spacing()[component];
        const auto inverse_square = 1.0F / (spacing * spacing);
        if (!body_flux.empty()) {
          auto upper = coordinates;
          ++upper[component];
          const auto lo =
              layout_.face_index(component, coordinates[0], coordinates[1], coordinates[2]);
          const auto hi = layout_.face_index(component, upper[0], upper[1], upper[2]);
          right_hand_side_[site] += (body_flux[lo] - body_flux[hi]) / spacing;
        }
        for (const auto offset : {-1, 1}) {
          const auto neighbor = layout_.neighbor_site(site, component, offset);
          if (neighbor.has_value()) {
            diagonal_[site] += harmonic_mean(value, mobility_[*neighbor]) * inverse_square;
            continue;
          }
          auto face_coordinates = coordinates;
          if (offset > 0) {
            ++face_coordinates[component];
          }
          const auto face = layout_.face_index(component, face_coordinates[0], face_coordinates[1],
                                               face_coordinates[2]);
          if (boundary.open[face] == 0) {
            continue;
          }
          // The boundary pressure sits half a spacing from the site's center.
          const auto conductance = 2.0F * value * inverse_square;
          diagonal_[site] += conductance;
          boundary_conductance_[site] += conductance;
          right_hand_side_[site] += conductance * boundary.pressure[face];
          // Positive velocity runs along the axis: into the grid through a
          // lower face and out of it through an upper one.
          face_conductance_[face] = (offset < 0 ? 2.0F : -2.0F) * value / spacing;
          face_pressure_[face] = boundary.pressure[face];
          open = true;
        }
      }
    }
    if (!open) {
      throw std::invalid_argument("the flow boundary opens onto no fluid");
    }

    std::vector<std::uint32_t> place(layout_.site_count(), ActiveDepthSystem::no_neighbor);
    for (std::size_t site = 0; site < layout_.site_count(); ++site) {
      if (diagonal_[site] != 0.0F) {
        place[site] = static_cast<std::uint32_t>(active_.sites.size());
        active_.sites.push_back(static_cast<std::uint32_t>(site));
      }
    }
    const auto count = active_.sites.size();
    active_.neighbors.assign(6 * count, ActiveDepthSystem::no_neighbor);
    active_.conductance.assign(6 * count, 0.0F);
    active_.diagonal.resize(count);
    active_.right_hand_side.resize(count);
    active_.boundary_conductance.resize(count);
    parallel_for(count, flow_grain, [&](std::size_t begin, std::size_t end) {
      for (std::size_t index = begin; index < end; ++index) {
        const std::size_t site = active_.sites[index];
        active_.diagonal[index] = diagonal_[site];
        active_.right_hand_side[index] = right_hand_side_[site];
        active_.boundary_conductance[index] = boundary_conductance_[site];
        for (std::size_t component = 0; component < 3; ++component) {
          for (const auto offset : {-1, 1}) {
            const auto neighbor = layout_.neighbor_site(site, component, offset);
            if (!neighbor.has_value() || place[*neighbor] == ActiveDepthSystem::no_neighbor) {
              continue;
            }
            const auto slot = (6 * index) + (2 * component) + (offset < 0 ? 0 : 1);
            active_.neighbors[slot] = place[*neighbor];
            active_.conductance[slot] = harmonic_mean(mobility_[site], mobility_[*neighbor]);
          }
        }
      }
    });
  }

  [[nodiscard]] const FlowGridLayout& layout() const noexcept {
    return layout_;
  }
  // The system over its active sites, which is the form the solvers iterate.
  [[nodiscard]] const ActiveDepthSystem& active() const noexcept {
    return active_;
  }
  [[nodiscard]] const std::vector<float>& mobility() const noexcept {
    return mobility_;
  }
  [[nodiscard]] const std::vector<float>& diagonal() const noexcept {
    return diagonal_;
  }
  [[nodiscard]] const std::vector<float>& right_hand_side() const noexcept {
    return right_hand_side_;
  }
  // Per site, the summed conductance to the boundary pressures beyond its
  // open exterior faces.
  [[nodiscard]] const std::vector<float>& boundary_conductance() const noexcept {
    return boundary_conductance_;
  }
  // Per face, what turns the pressure difference across an open exterior face
  // into its velocity, velocity = conductance * (boundary pressure - site
  // pressure), and the boundary pressure itself. Both are zero elsewhere.
  [[nodiscard]] const std::vector<float>& face_conductance() const noexcept {
    return face_conductance_;
  }
  [[nodiscard]] const std::vector<float>& face_pressure() const noexcept {
    return face_pressure_;
  }

  // The operator on a vector over the active sites.
  void apply(std::span<const double> input, std::vector<double>& output) const {
    if (input.size() != active_.size()) {
      throw std::invalid_argument("depth-averaged flow vector has the wrong size");
    }
    output.resize(input.size());
    std::array<double, 3> inverse_square{};
    for (std::size_t component = 0; component < 3; ++component) {
      inverse_square[component] =
          1.0 / (static_cast<double>(layout_.spacing()[component]) * layout_.spacing()[component]);
    }
    parallel_for(input.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
      for (std::size_t index = begin; index < end; ++index) {
        double result = static_cast<double>(active_.boundary_conductance[index]) * input[index];
        for (std::size_t slot = 0; slot < 6; ++slot) {
          const auto neighbor = active_.neighbors[(6 * index) + slot];
          if (neighbor == ActiveDepthSystem::no_neighbor) {
            continue;
          }
          const auto conductance = static_cast<double>(active_.conductance[(6 * index) + slot]) *
                                   inverse_square[slot / 2];
          result += conductance * (input[index] - input[neighbor]);
        }
        output[index] = result;
      }
    });
  }

  // The pressure at every site of the grid, from the pressures of the active
  // sites; it is zero elsewhere.
  [[nodiscard]] std::vector<double> scatter(std::span<const double> pressure) const {
    if (pressure.size() != active_.size()) {
      throw std::invalid_argument("depth-averaged pressure vector has the wrong size");
    }
    std::vector<double> result(layout_.site_count(), 0.0);
    for (std::size_t index = 0; index < pressure.size(); ++index) {
      result[active_.sites[index]] = pressure[index];
    }
    return result;
  }

  // The velocity on every face of the grid, from the pressure at every site.
  [[nodiscard]] std::vector<float> velocity(std::span<const double> pressure) const {
    if (pressure.size() != layout_.site_count()) {
      throw std::invalid_argument("depth-averaged pressure vector has the wrong size");
    }
    std::vector<float> result(layout_.total_face_count(), 0.0F);
    parallel_for(result.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
      for (std::size_t face_index = begin; face_index < end; ++face_index) {
        const auto [component, face] = layout_.face_coordinates(face_index);
        const auto lower = layout_.adjacent_site(component, face, -1);
        const auto upper = layout_.adjacent_site(component, face, 1);
        const auto spacing = static_cast<double>(layout_.spacing()[component]);
        double value = 0.0;
        if (lower.has_value() && upper.has_value()) {
          const auto face_mobility = harmonic_mean(mobility_[*lower], mobility_[*upper]);
          value =
              -static_cast<double>(face_mobility) * (pressure[*upper] - pressure[*lower]) / spacing;
        } else {
          const auto site = upper.has_value() ? *upper : *lower;
          value = static_cast<double>(face_conductance_[face_index]) *
                  (static_cast<double>(face_pressure_[face_index]) - pressure[site]);
        }
        result[face_index] = static_cast<float>(value);
      }
    });
    return result;
  }

 private:
  const SignalGridSpec& spec_;
  FlowGridLayout layout_;
  ActiveDepthSystem active_;
  std::vector<float> mobility_;
  std::vector<float> diagonal_;
  std::vector<float> right_hand_side_;
  std::vector<float> boundary_conductance_;
  std::vector<float> face_conductance_;
  std::vector<float> face_pressure_;
};

// The nearest a wall is taken to stand to a face's center, and the farthest a
// face reaches for one, in spacings.
inline constexpr double wall_reach_floor = 0.1;
inline constexpr double wall_reach_limit = 1.5;

// Where the walls of a grid stand between its sites, for a grid that states
// its distance from them. A face of the staggered grid meets a wall wherever
// the next face along an axis carries no flow, and the wall stands where the
// distance, interpolated between the centers of sites, falls to zero.
class WallGeometry {
 public:
  WallGeometry(const SignalGridSpec& spec, const FlowGridLayout& layout)
      : spec_(&spec), layout_(&layout) {
  }

  [[nodiscard]] bool stated() const noexcept {
    return !spec_->wall_distance.empty();
  }

  // Whether fluid stands on every side a face has within the grid.
  [[nodiscard]] bool carries(std::size_t index) const {
    const auto [component, face] = layout_->face_coordinates(index);
    const auto lower = layout_->adjacent_site(component, face, -1);
    const auto upper = layout_->adjacent_site(component, face, 1);
    return (!lower.has_value() || !spec_->solid_site(*lower)) &&
           (!upper.has_value() || !spec_->solid_site(*upper));
  }

  // The distance from a face's center to the wall that stands toward the next
  // face along `axis`, in spacings of that axis. Empty where the grid states
  // no distance, where that face carries flow, and at the edge of the grid.
  [[nodiscard]] std::optional<double> reach(std::size_t index, std::size_t axis, int side) const {
    if (!stated() || layout_->dimensions()[axis] == 1) {
      return std::nullopt;
    }
    const auto neighbor = layout_->neighbor_face(index, axis, side);
    if (!neighbor.has_value() || carries(*neighbor)) {
      return std::nullopt;
    }
    const auto [component, face] = layout_->face_coordinates(index);
    std::array<double, 3> at{static_cast<double>(face[0]), static_cast<double>(face[1]),
                             static_cast<double>(face[2])};
    at[component] -= 0.5;
    const auto here = distance(at);
    if (!(here > 0.0)) {
      return wall_reach_floor;
    }
    at[axis] += side;
    const auto next = distance(at);
    // A distance of zero at the next face is a wall that stands on it.
    if (next <= 0.0) {
      return std::max(here / (here - next), wall_reach_floor);
    }
    at[axis] += side;
    const auto beyond = distance(at);
    if (beyond < 0.0) {
      return std::min(1.0 + (next / (next - beyond)), wall_reach_limit);
    }
    return wall_reach_limit;
  }

  // What a face's velocity is multiplied by to give the volume it carries
  // through a whole face of the grid. Between a face's center and a wall the
  // velocity falls linearly to zero, and between two walls it is a parabola;
  // the face carries what that profile carries from the wall to halfway
  // toward the next face that carries flow. One for a face no wall stands
  // beside, and for a wall half a spacing away.
  [[nodiscard]] double flux_weight(std::size_t index) const {
    if (!stated()) {
      return 1.0;
    }
    const auto component = layout_->face_coordinates(index).first;
    double weight = 1.0;
    for (std::size_t axis = 0; axis < 3; ++axis) {
      if (axis == component || layout_->dimensions()[axis] == 1) {
        continue;
      }
      const auto lower = across(index, axis, -1);
      const auto upper = across(index, axis, 1);
      if (lower.has_value() && upper.has_value()) {
        const auto span = *lower + *upper;
        weight *= span * span * span / (6.0 * *lower * *upper);
      } else if (lower.has_value() || upper.has_value()) {
        const auto wall = lower.has_value() ? *lower : *upper;
        weight *= (wall + 0.5) * (wall + 0.5) / (2.0 * wall);
      }
    }
    return weight;
  }

  // The stated distance at a point given in site coordinates, where a site's
  // center has whole coordinates: linear between centers and level beyond the
  // outermost.
  [[nodiscard]] double distance(const std::array<double, 3>& at) const {
    const auto dimensions = layout_->dimensions();
    std::array<std::uint32_t, 3> base{};
    std::array<double, 3> part{};
    for (std::size_t axis = 0; axis < 3; ++axis) {
      const auto last = static_cast<double>(dimensions[axis] - 1);
      const auto clamped = std::clamp(at[axis], 0.0, last);
      base[axis] =
          static_cast<std::uint32_t>(std::min(std::floor(clamped), std::max(last - 1.0, 0.0)));
      part[axis] = clamped - static_cast<double>(base[axis]);
    }
    double value = 0.0;
    for (std::uint32_t corner = 0; corner < 8; ++corner) {
      std::array<std::uint32_t, 3> site = base;
      double share = 1.0;
      for (std::size_t axis = 0; axis < 3; ++axis) {
        const auto high = ((corner >> axis) & 1U) != 0;
        share *= high ? part[axis] : 1.0 - part[axis];
        if (high) {
          ++site[axis];
        }
      }
      if (share != 0.0) {
        value += share * static_cast<double>(
                             spec_->wall_distance[layout_->site_index(site[0], site[1], site[2])]);
      }
    }
    return value;
  }

 private:
  const SignalGridSpec* spec_;
  const FlowGridLayout* layout_;

  // The distance to the wall across a face, with the edge of the grid a wall
  // half a spacing away.
  [[nodiscard]] std::optional<double> across(std::size_t index, std::size_t axis, int side) const {
    if (!layout_->neighbor_face(index, axis, side).has_value()) {
      return 0.5;
    }
    return reach(index, axis, side);
  }
};

// The Stokes-Brinkman block system on a staggered grid: one velocity per face
// and one pressure per site. An exterior face is an unknown where the system's
// FlowBoundary opens it onto fluid, with the boundary's pressure held one
// spacing beyond the adjacent site's center; every other exterior face is a
// wall.
class ResolvedFlowSystem {
 public:
  // Flow along one axis, from its lower face to its upper. The system solves
  // for the pressure correction about the known linear inlet-to-outlet
  // profile. This algebraic shift avoids subtracting nearly equal O(1)
  // pressures to recover a small viscous forcing in binary32.
  ResolvedFlowSystem(const SignalGridSpec& spec, std::span<const float> drag, FlowAxis axis,
                     const FlowDrag& cells = {})
      : ResolvedFlowSystem(checked(spec, axis), drag,
                           axis_flow_boundary(FlowGridLayout(spec), static_cast<std::size_t>(axis)),
                           {}, FlowDrag{.drag = cells.drag, .source = {}}) {
    flow_axis_ = static_cast<std::size_t>(axis);
    const auto component = *flow_axis_;
    const auto force = 1.0F / ((static_cast<float>(layout_.dimensions()[component]) + 1.0F) *
                               layout_.spacing()[component]);
    bool open_inlet = false;
    std::fill(force_.begin(), force_.end(), 0.0F);
    const auto begin = layout_.face_offsets()[component];
    for (std::size_t index = begin; index < begin + layout_.face_count(component); ++index) {
      if (active_[index] == 0) {
        continue;
      }
      force_[index] = force;
      open_inlet = open_inlet || layout_.face_coordinates(index).second[component] == 0;
    }
    if (!open_inlet) {
      throw std::invalid_argument("the resolved-flow inlet boundary is entirely blocked");
    }
  }

  // Flow driven by the pressures a FlowBoundary holds beyond the exterior
  // faces it opens. `known_pressure`, when given, holds one pressure per site
  // that is close to the answer; the system then solves for the correction to
  // it, which converges in fewer iterations and, as for the single-axis
  // system, keeps the differences of nearly equal pressures out of binary32.
  //
  // `cells` adds the drag of the device's cells to `drag`, and the force they
  // exert besides to the forcing.
  //
  // `inertia` adds to the drag of every face that carries flow. A fluid step
  // of length dt sets it to the density over the viscosity and dt, times the
  // weight its time difference gives the new velocity.
  ResolvedFlowSystem(const SignalGridSpec& spec, std::span<const float> drag,
                     const FlowBoundary& boundary, std::span<const double> known_pressure = {},
                     const FlowDrag& cells = {}, float inertia = 0.0F)
      : spec_(spec),
        layout_(spec),
        fluid_(layout_.site_count(), 1),
        drag_(layout_.site_count()),
        active_(layout_.total_face_count()),
        exists_(layout_.total_face_count()),
        face_drag_(layout_.total_face_count()),
        diagonal_(layout_.total_face_count()),
        force_(layout_.total_face_count()),
        flux_weight_(layout_.total_face_count(), 1.0F) {
    if (!std::isfinite(inertia) || inertia < 0.0F) {
      throw std::invalid_argument("resolved-flow inertia must be finite and non-negative");
    }
    if (boundary.open.size() != layout_.total_face_count() ||
        boundary.pressure.size() != layout_.total_face_count()) {
      throw std::logic_error("flow boundary does not match the grid's faces");
    }
    if (!known_pressure.empty() && known_pressure.size() != layout_.site_count()) {
      throw std::logic_error("a known pressure must hold one value per grid site");
    }
    if (!drag.empty()) {
      if (drag.size() != layout_.site_count()) {
        throw std::invalid_argument("resolved-flow drag must hold one value per grid site");
      }
      std::copy(drag.begin(), drag.end(), drag_.begin());
    }
    if ((!cells.drag.empty() && cells.drag.size() != layout_.site_count()) ||
        (!cells.source.empty() && cells.source.size() != layout_.site_count())) {
      throw std::invalid_argument("the drag of cells must hold one value per grid site");
    }
    for (std::size_t site = 0; site < cells.drag.size(); ++site) {
      drag_[site] += cells.drag[site];
    }
    for (std::size_t site = 0; site < layout_.site_count(); ++site) {
      fluid_[site] = spec_.solid_site(site) ? 0 : 1;
      if (!std::isfinite(drag_[site]) || drag_[site] < 0.0F) {
        throw std::invalid_argument("resolved-flow drag values must be finite and non-negative");
      }
      if (fluid_[site] == 0) {
        drag_[site] = 0.0F;
      }
    }

    const WallGeometry walls(spec_, layout_);
    for (std::size_t index = 0; index < layout_.total_face_count(); ++index) {
      const auto [component, face] = layout_.face_coordinates(index);
      const auto lower = layout_.adjacent_site(component, face, -1);
      const auto upper = layout_.adjacent_site(component, face, 1);
      const auto lower_fluid = lower.has_value() && fluid_[*lower] != 0;
      const auto upper_fluid = upper.has_value() && fluid_[*upper] != 0;
      exists_[index] = lower_fluid || upper_fluid ? 1 : 0;
      const auto exterior = !lower.has_value() || !upper.has_value();
      const auto active = exterior ? boundary.open[index] != 0 && (lower_fluid || upper_fluid)
                                   : lower_fluid && upper_fluid;
      active_[index] = active ? 1 : 0;
      if (!active) {
        continue;
      }
      float sum = 0.0F;
      float count = 0.0F;
      if (lower_fluid) {
        sum += drag_[*lower];
        count += 1.0F;
      }
      if (upper_fluid) {
        sum += drag_[*upper];
        count += 1.0F;
      }
      face_drag_[index] = (sum / count) + inertia;
      diagonal_[index] = face_drag_[index];
      for (std::size_t axis_index = 0; axis_index < 3; ++axis_index) {
        if (layout_.dimensions()[axis_index] > 1) {
          diagonal_[index] +=
              2.0F / (layout_.spacing()[axis_index] * layout_.spacing()[axis_index]);
        }
      }
      // The system's pressure gradient takes a missing side as zero. The
      // forcing is what remains: the gradient of the known pressure, with the
      // boundary's pressure standing on the missing side of an exterior face.
      const auto known = [&](const std::optional<std::size_t>& site) {
        if (!site.has_value()) {
          return static_cast<double>(boundary.pressure[index]);
        }
        return known_pressure.empty() ? 0.0 : known_pressure[*site];
      };
      force_[index] = static_cast<float>(-(known(upper) - known(lower)) /
                                         static_cast<double>(layout_.spacing()[component]));
      flux_weight_[index] = static_cast<float>(walls.flux_weight(index));
      // The force of the cells beside a face is the mean of that at its
      // fluid sites, as its drag is.
      if (!cells.source.empty()) {
        float pushed = 0.0F;
        if (lower_fluid) {
          pushed += cells.source[*lower][component];
        }
        if (upper_fluid) {
          pushed += cells.source[*upper][component];
        }
        force_[index] += pushed / count;
      }
    }
    if (!walls.stated()) {
      return;
    }
    // The momentum operator holds a wall half a spacing or a whole one from a
    // face. Where the grid states the wall's distance, the difference joins
    // the face's drag, and the diagonal is the operator's own.
    wall_drag_.assign(layout_.total_face_count(), 0.0F);
    for (std::size_t index = 0; index < layout_.total_face_count(); ++index) {
      if (active_[index] == 0) {
        continue;
      }
      const auto component = layout_.face_coordinates(index).first;
      double moved = 0.0;
      double held = 0.0;
      for (std::size_t axis = 0; axis < 3; ++axis) {
        if (layout_.dimensions()[axis] == 1) {
          continue;
        }
        const auto weight =
            1.0 / (static_cast<double>(layout_.spacing()[axis]) * layout_.spacing()[axis]);
        for (const auto side : {-1, 1}) {
          const auto neighbor = layout_.neighbor_face(index, axis, side);
          if (neighbor.has_value() && active_[*neighbor] != 0) {
            held += weight;
            continue;
          }
          const auto faces = face_hold(index, component, axis, side);
          const auto stands = wall_hold(index, axis, side);
          moved += (stands - faces) * weight;
          held += stands * weight;
        }
      }
      wall_drag_[index] = static_cast<float>(moved);
      diagonal_[index] = static_cast<float>(static_cast<double>(face_drag_[index]) + held);
      face_drag_[index] += wall_drag_[index];
    }
  }

  // What a face that carries no flow adds to the diagonal of the face beside
  // it along `axis`, as a multiple of the inverse square of that axis's
  // spacing: the inverse of the wall's distance in spacings.
  [[nodiscard]] double wall_hold(std::size_t index, std::size_t axis, int side) const {
    const auto reach = WallGeometry(spec_, layout_).reach(index, axis, side);
    return reach.has_value() ? 1.0 / *reach
                             : face_hold(index, layout_.face_coordinates(index).first, axis, side);
  }

  // The part of a face's drag that places its walls where the grid states
  // them. Zero for a grid that states no distance.
  [[nodiscard]] float wall_drag(std::size_t index) const noexcept {
    return wall_drag_.empty() ? 0.0F : wall_drag_[index];
  }

  // What multiplies each face's velocity in the divergence: the volume the
  // face carries through a whole face of the grid, per unit velocity.
  [[nodiscard]] const std::vector<float>& flux_weight() const noexcept {
    return flux_weight_;
  }

  // The volume each face carries through a whole face of the grid, from the
  // velocity at its center.
  [[nodiscard]] std::vector<float> flux(std::span<const float> velocity) const {
    std::vector<float> result(velocity.begin(), velocity.end());
    for (std::size_t index = 0; index < result.size(); ++index) {
      result[index] *= flux_weight_[index];
    }
    return result;
  }

  // The velocity at each face's center, from the volume the face carries.
  [[nodiscard]] std::vector<float> point_velocity(std::span<const float> flux) const {
    std::vector<float> result(flux.begin(), flux.end());
    for (std::size_t index = 0; index < result.size(); ++index) {
      result[index] /= flux_weight_[index];
    }
    return result;
  }

  [[nodiscard]] const FlowGridLayout& layout() const noexcept {
    return layout_;
  }
  [[nodiscard]] const std::vector<std::uint8_t>& fluid() const noexcept {
    return fluid_;
  }
  [[nodiscard]] const std::vector<std::uint8_t>& active() const noexcept {
    return active_;
  }
  [[nodiscard]] const std::vector<std::uint8_t>& exists() const noexcept {
    return exists_;
  }
  [[nodiscard]] const std::vector<float>& face_drag() const noexcept {
    return face_drag_;
  }
  [[nodiscard]] const std::vector<float>& diagonal() const noexcept {
    return diagonal_;
  }
  [[nodiscard]] const std::vector<float>& force() const noexcept {
    return force_;
  }

  void apply_momentum(std::span<const double> input, std::vector<double>& output) const {
    if (input.size() != layout_.total_face_count()) {
      throw std::invalid_argument("resolved-flow face vector has the wrong size");
    }
    output.assign(input.size(), 0.0);
    parallel_for(input.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
      for (std::size_t index = begin; index < end; ++index) {
        if (active_[index] == 0) {
          continue;
        }
        const auto component = layout_.face_coordinates(index).first;
        auto result = static_cast<double>(face_drag_[index]) * input[index];
        for (std::size_t axis = 0; axis < 3; ++axis) {
          if (layout_.dimensions()[axis] == 1) {
            continue;
          }
          const auto inverse_square =
              1.0 / (static_cast<double>(layout_.spacing()[axis]) * layout_.spacing()[axis]);
          for (const auto offset : {-1, 1}) {
            const auto neighbor_index = layout_.neighbor_face(index, axis, offset);
            auto neighbor = 0.0;
            if (axis == component) {
              neighbor = neighbor_index.has_value() ? input[*neighbor_index] : input[index];
            } else if (neighbor_index.has_value() && exists_[*neighbor_index] != 0) {
              neighbor = input[*neighbor_index];
            } else {
              neighbor = -input[index];
            }
            result -= (neighbor - input[index]) * inverse_square;
          }
        }
        output[index] = result;
      }
    });
  }

  [[nodiscard]] std::vector<double> gradient(std::span<const double> pressure) const {
    if (pressure.size() != layout_.site_count()) {
      throw std::invalid_argument("resolved-flow pressure vector has the wrong size");
    }
    std::vector<double> result(layout_.total_face_count(), 0.0);
    parallel_for(result.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
      for (std::size_t index = begin; index < end; ++index) {
        if (active_[index] == 0) {
          continue;
        }
        const auto [component, face] = layout_.face_coordinates(index);
        const auto lower = layout_.adjacent_site(component, face, -1);
        const auto upper = layout_.adjacent_site(component, face, 1);
        const auto lower_value = lower.has_value() && fluid_[*lower] != 0 ? pressure[*lower] : 0.0;
        const auto upper_value = upper.has_value() && fluid_[*upper] != 0 ? pressure[*upper] : 0.0;
        result[index] = (upper_value - lower_value) / layout_.spacing()[component];
      }
    });
    return result;
  }

  // The divergence of the volume the faces carry, from the velocities at
  // their centers.
  [[nodiscard]] std::vector<double> divergence(std::span<const double> velocity) const {
    return weighted_divergence(velocity, true);
  }

  // The divergence of volumes carried through whole faces of the grid.
  [[nodiscard]] std::vector<double> flux_divergence(std::span<const double> flux) const {
    return weighted_divergence(flux, false);
  }

  [[nodiscard]] std::vector<float> pressure_diagonal() const {
    std::vector<float> result(layout_.site_count(), 0.0F);
    for (std::size_t site = 0; site < result.size(); ++site) {
      if (fluid_[site] != 0) {
        const auto coordinates = layout_.site_coordinates(site);
        for (std::size_t axis = 0; axis < 3; ++axis) {
          auto upper = coordinates;
          ++upper[axis];
          for (const auto face :
               {layout_.face_index(axis, coordinates[0], coordinates[1], coordinates[2]),
                layout_.face_index(axis, upper[0], upper[1], upper[2])}) {
            if (active_[face] && diagonal_[face] > 0.0F) {
              result[site] += flux_weight_[face] /
                              (diagonal_[face] * layout_.spacing()[axis] * layout_.spacing()[axis]);
            }
          }
        }
      }
    }
    return result;
  }

 private:
  [[nodiscard]] std::vector<double> weighted_divergence(std::span<const double> velocity,
                                                        bool weighted) const {
    if (velocity.size() != layout_.total_face_count()) {
      throw std::invalid_argument("resolved-flow velocity vector has the wrong size");
    }
    std::vector<double> result(layout_.site_count(), 0.0);
    parallel_for(result.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
      for (std::size_t site = begin; site < end; ++site) {
        if (fluid_[site] == 0) {
          continue;
        }
        const auto coordinates = layout_.site_coordinates(site);
        for (std::size_t component = 0; component < 3; ++component) {
          auto upper = coordinates;
          ++upper[component];
          const auto upper_face = layout_.face_index(component, upper[0], upper[1], upper[2]);
          const auto lower_face =
              layout_.face_index(component, coordinates[0], coordinates[1], coordinates[2]);
          const auto upper_weight = weighted ? static_cast<double>(flux_weight_[upper_face]) : 1.0;
          const auto lower_weight = weighted ? static_cast<double>(flux_weight_[lower_face]) : 1.0;
          result[site] +=
              ((upper_weight * velocity[upper_face]) - (lower_weight * velocity[lower_face])) /
              layout_.spacing()[component];
        }
      }
    });
    return result;
  }

  // What a face that carries no flow adds to the diagonal of the face beside
  // it where walls follow the faces between solid and fluid sites. Along its
  // own axis a face meets such a face as a held zero, and the grid's end as
  // its own value. Across it, a face that exists holds zero, and a wall holds
  // the opposite value.
  [[nodiscard]] double face_hold(std::size_t index, std::size_t component, std::size_t axis,
                                 int side) const {
    const auto neighbor = layout_.neighbor_face(index, axis, side);
    if (axis == component) {
      return neighbor.has_value() ? 1.0 : 0.0;
    }
    return neighbor.has_value() && exists_[*neighbor] != 0 ? 1.0 : 2.0;
  }

 public:
  // What the divergence of the velocity, times the scale that balances the
  // block system, is to equal at every site. Empty where that is zero, as it
  // is for every flow, and held only by the system of a correction.
  [[nodiscard]] const std::vector<float>& continuity() const noexcept {
    return continuity_;
  }

  // The scale that balances the continuity rows against the momentum rows.
  [[nodiscard]] double continuity_scale() const noexcept {
    return 1.0 / *std::min_element(layout_.spacing().begin(), layout_.spacing().end());
  }

  // This system with another right-hand side: the system a correction to a
  // solution of this one obeys, whose right-hand side is that solution's
  // residual.
  [[nodiscard]] ResolvedFlowSystem corrected(std::span<const double> force,
                                             std::span<const double> continuity) const {
    if (force.size() != layout_.total_face_count() || continuity.size() != layout_.site_count()) {
      throw std::invalid_argument("a resolved-flow residual has the wrong size");
    }
    auto system = *this;
    for (std::size_t index = 0; index < force.size(); ++index) {
      system.force_[index] = active_[index] != 0 ? static_cast<float>(force[index]) : 0.0F;
    }
    system.continuity_.assign(continuity.size(), 0.0F);
    for (std::size_t site = 0; site < continuity.size(); ++site) {
      system.continuity_[site] = fluid_[site] != 0 ? static_cast<float>(continuity[site]) : 0.0F;
    }
    return system;
  }

  // This system with more forcing on every face that carries flow.
  [[nodiscard]] ResolvedFlowSystem forced(std::span<const double> force) const {
    auto system = *this;
    system.add_force(force);
    return system;
  }

  // Adds to the forcing of every face that carries flow.
  void add_force(std::span<const double> force) {
    if (force.size() != layout_.total_face_count()) {
      throw std::invalid_argument("resolved-flow face vector has the wrong size");
    }
    for (std::size_t index = 0; index < force_.size(); ++index) {
      if (active_[index] != 0) {
        force_[index] = static_cast<float>(static_cast<double>(force_[index]) + force[index]);
      }
    }
  }

  // The divergence of the flux of momentum, div(u u), at every face that
  // carries flow. Each face's velocity is carried through the sides of its
  // own control volume, which is the grid's shifted half a site along the
  // face's axis. A side takes its value from the upwind face with the van
  // Leer increment that transport takes. A wall beside a face carries
  // nothing, and an open exterior face carries its own velocity out or in.
  void convection(std::span<const double> velocity, std::vector<double>& output) const {
    if (velocity.size() != layout_.total_face_count()) {
      throw std::invalid_argument("resolved-flow face vector has the wrong size");
    }
    output.assign(velocity.size(), 0.0);
    parallel_for(velocity.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
      for (std::size_t index = begin; index < end; ++index) {
        if (active_[index] == 0) {
          continue;
        }
        const auto [component, at] = layout_.face_coordinates(index);
        const auto dimensions = layout_.face_dimensions(component);
        double result = 0.0;
        for (std::size_t axis = 0; axis < 3; ++axis) {
          if (layout_.dimensions()[axis] == 1) {
            continue;
          }
          const auto through_end = axis == component ? velocity[index] * velocity[index] : 0.0;
          auto below = at;
          const auto upper = at[axis] + 1 < dimensions[axis]
                                 ? momentum_flux(velocity, component, at, axis)
                                 : through_end;
          const auto lower = at[axis] > 0
                                 ? momentum_flux(velocity, component, (--below[axis], below), axis)
                                 : through_end;
          result += (upper - lower) / static_cast<double>(layout_.spacing()[axis]);
        }
        output[index] = result;
      }
    });
  }

  // The sites whose pressure an open face holds: those a path of active faces
  // joins to an open exterior face. The pressure of every other fluid site is
  // free to within a constant over its pocket.
  [[nodiscard]] std::vector<std::uint8_t> held_sites() const {
    std::vector<std::uint8_t> held(layout_.site_count(), 0);
    std::vector<std::size_t> pending;
    const auto reach = [&](const std::optional<std::size_t>& site) {
      if (site.has_value() && fluid_[*site] != 0 && held[*site] == 0) {
        held[*site] = 1;
        pending.push_back(*site);
      }
    };
    for (std::size_t index = 0; index < layout_.total_face_count(); ++index) {
      if (active_[index] == 0) {
        continue;
      }
      const auto [component, face] = layout_.face_coordinates(index);
      const auto lower = layout_.adjacent_site(component, face, -1);
      const auto upper = layout_.adjacent_site(component, face, 1);
      if (!lower.has_value() || !upper.has_value()) {
        reach(lower);
        reach(upper);
      }
    }
    while (!pending.empty()) {
      const auto site = pending.back();
      pending.pop_back();
      const auto coordinates = layout_.site_coordinates(site);
      for (std::size_t axis = 0; axis < 3; ++axis) {
        auto upper = coordinates;
        ++upper[axis];
        const auto lower_face =
            layout_.face_index(axis, coordinates[0], coordinates[1], coordinates[2]);
        const auto upper_face = layout_.face_index(axis, upper[0], upper[1], upper[2]);
        if (active_[lower_face] != 0) {
          reach(layout_.neighbor_site(site, axis, -1));
        }
        if (active_[upper_face] != 0) {
          reach(layout_.neighbor_site(site, axis, 1));
        }
      }
    }
    return held;
  }

  // The open faces of the lower end of the flow axis. Only a system built for
  // one axis has them.
  [[nodiscard]] std::vector<std::uint8_t> open_inlet_faces() const {
    if (!flow_axis_.has_value()) {
      throw std::logic_error("a port flow system has no inlet axis");
    }
    std::vector<std::uint8_t> result(layout_.total_face_count(), 0);
    const auto component = *flow_axis_;
    for (std::size_t index = layout_.face_offsets()[component];
         index < layout_.face_offsets()[component] + layout_.face_counts()[component]; ++index) {
      const auto [face_component, face] = layout_.face_coordinates(index);
      if (face_component == component && face[component] == 0 && active_[index] != 0) {
        result[index] = 1;
      }
    }
    return result;
  }

  // The fewest voxels across any gap between walls. A system built for one
  // axis measures across the other two. A port flow system measures along
  // every axis and passes over a run of fluid that ends at an open face,
  // which is a way through and not a gap.
  [[nodiscard]] std::uint32_t minimum_gap_voxels() const {
    std::uint32_t shortest = 0;
    for (std::size_t axis = 0; axis < 3; ++axis) {
      if ((flow_axis_.has_value() && axis == *flow_axis_) || layout_.dimensions()[axis] <= 1) {
        continue;
      }
      const auto first_axis = (axis + 1) % 3;
      const auto second_axis = (axis + 2) % 3;
      for (std::uint32_t first = 0; first < layout_.dimensions()[first_axis]; ++first) {
        for (std::uint32_t second = 0; second < layout_.dimensions()[second_axis]; ++second) {
          std::array<std::uint32_t, 3> coordinates{};
          coordinates[first_axis] = first;
          coordinates[second_axis] = second;
          const auto open_face = [&](std::uint32_t along) {
            auto face = coordinates;
            face[axis] = along;
            return active_[layout_.face_index(axis, face[0], face[1], face[2])] != 0;
          };
          std::uint32_t run = 0;
          bool through = false;
          const auto close = [&] {
            if (run != 0 && !through) {
              shortest = shortest == 0 ? run : std::min(shortest, run);
            }
            run = 0;
            through = false;
          };
          for (std::uint32_t along = 0; along < layout_.dimensions()[axis]; ++along) {
            coordinates[axis] = along;
            if (fluid_[layout_.site_index(coordinates[0], coordinates[1], coordinates[2])] != 0) {
              through = through || (along == 0 && open_face(0));
              ++run;
            } else {
              close();
            }
          }
          through = through || (run != 0 && open_face(layout_.dimensions()[axis]));
          close();
        }
      }
    }
    return shortest;
  }

 private:
  const SignalGridSpec& spec_;
  FlowGridLayout layout_;
  std::vector<std::uint8_t> fluid_;
  std::vector<float> drag_;
  std::vector<std::uint8_t> active_;
  std::vector<std::uint8_t> exists_;
  std::vector<float> face_drag_;
  std::vector<float> diagonal_;
  std::vector<float> force_;
  std::vector<float> flux_weight_;
  std::vector<float> wall_drag_;
  std::vector<float> continuity_;
  std::optional<std::size_t> flow_axis_;

  // What the velocity of `component` carries of itself through the side
  // that the control volume of its face at `at` shares with that of the next
  // face along `axis`.
  [[nodiscard]] double momentum_flux(std::span<const double> velocity, std::size_t component,
                                     const std::array<std::uint32_t, 3>& at,
                                     std::size_t axis) const {
    auto next = at;
    ++next[axis];
    const auto here = layout_.face_index(component, at[0], at[1], at[2]);
    const auto there = layout_.face_index(component, next[0], next[1], next[2]);
    const auto dimensions = layout_.face_dimensions(component);
    double carrier = 0.0;
    if (axis == component) {
      carrier = 0.5 * (velocity[here] + velocity[there]);
    } else {
      // A wall lies between two faces unless fluid touches both.
      if (exists_[here] == 0 || exists_[there] == 0) {
        return 0.0;
      }
      // The side spans the faces of `axis` above the two sites beside the
      // face, or above the one site an exterior face has.
      double sum = 0.0;
      double count = 0.0;
      for (const auto side : {-1, 0}) {
        auto site = at;
        if (side < 0) {
          if (at[component] == 0) {
            continue;
          }
          --site[component];
        } else if (at[component] >= layout_.dimensions()[component]) {
          continue;
        }
        ++site[axis];
        sum += velocity[layout_.face_index(axis, site[0], site[1], site[2])];
        count += 1.0;
      }
      carrier = sum / count;
    }
    const auto forward = carrier >= 0.0;
    const auto upwind = velocity[forward ? here : there];
    const auto downwind = velocity[forward ? there : here];
    auto far = upwind;
    auto beyond = forward ? at : next;
    const auto inside = forward ? at[axis] > 0 : next[axis] + 1 < dimensions[axis];
    if (inside) {
      beyond[axis] = forward ? beyond[axis] - 1 : beyond[axis] + 1;
      const auto index = layout_.face_index(component, beyond[0], beyond[1], beyond[2]);
      if (axis == component || exists_[index] != 0) {
        far = velocity[index];
      }
    }
    const auto ahead = downwind - upwind;
    const auto behind = upwind - far;
    auto increment = 0.0;
    if (ahead != 0.0 && behind * ahead > 0.0) {
      const auto ratio = behind / ahead;
      increment = 0.5 * (2.0 * ratio / (1.0 + ratio)) * ahead;
    }
    return carrier * (upwind + increment);
  }

  [[nodiscard]] static const SignalGridSpec& checked(const SignalGridSpec& spec, FlowAxis axis) {
    validate_flow_grid(spec, axis);
    return spec;
  }
};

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

// What the wall shear of a grid's velocity field is measured from: the
// velocity at the center of every face, and for every site the distance of
// its center from a solid wall beside it. The distance is zero where no solid
// site stands beside a site and on a grid that states no distance, whose
// walls stand half a spacing from a site's center.
struct WallShearInputs {
  std::vector<float> velocity;
  std::vector<float> reach;
};

[[nodiscard]] inline WallShearInputs wall_shear_inputs(const SignalGridSpec& spec,
                                                       const FlowGridLayout& layout) {
  const auto& field = *spec.velocity_field;
  WallShearInputs inputs;
  inputs.velocity.reserve(layout.total_face_count());
  inputs.velocity.insert(inputs.velocity.end(), field.x_faces.begin(), field.x_faces.end());
  inputs.velocity.insert(inputs.velocity.end(), field.y_faces.begin(), field.y_faces.end());
  inputs.velocity.insert(inputs.velocity.end(), field.z_faces.begin(), field.z_faces.end());
  inputs.reach.assign(layout.site_count(), 0.0F);
  const WallGeometry walls(spec, layout);
  if (!walls.stated()) {
    return inputs;
  }
  // The field holds what each face carries through a whole face of the grid.
  for (std::size_t index = 0; index < inputs.velocity.size(); ++index) {
    if (inputs.velocity[index] != 0.0F) {
      inputs.velocity[index] = static_cast<float>(static_cast<double>(inputs.velocity[index]) /
                                                  walls.flux_weight(index));
    }
  }
  const auto nearest = wall_reach_floor * static_cast<double>(*std::min_element(
                                              layout.spacing().begin(), layout.spacing().end()));
  for (std::size_t site = 0; site < inputs.reach.size(); ++site) {
    if (spec.solid_site(site)) {
      continue;
    }
    for (std::size_t axis = 0; axis < 3; ++axis) {
      for (const auto offset : {-1, 1}) {
        const auto neighbor = layout.neighbor_site(site, axis, offset);
        if (layout.dimensions()[axis] > 1 && neighbor.has_value() && spec.solid_site(*neighbor)) {
          inputs.reach[site] =
              static_cast<float>(std::max(static_cast<double>(spec.wall_distance[site]), nearest));
        }
      }
    }
  }
  return inputs;
}

// The largest shear stress a wall exerts on the fluid of one site. A wall is a
// solid neighbor or an exterior face that carries no flow and is not
// periodic. The velocity along a wall is the mean of the site's two opposing
// faces in each tangential direction, and it falls to zero at the wall, half
// a spacing from the site's center. That slope is the stress the resolved
// momentum operator exerts through its reflected wall values, so the wall
// stresses of a solved field balance its pressure forces. Where `reach`
// states how far a solid wall stands from the site's center, the stress is
// that of the whole velocity falling to zero over that distance.
[[nodiscard]] inline float site_wall_shear(const SignalGridSpec& spec, const FlowGridLayout& layout,
                                           const std::array<std::span<const float>, 3>& faces,
                                           std::size_t site, float viscosity, float reach = 0.0F) {
  if (spec.solid_site(site)) {
    return 0.0F;
  }
  const auto dimensions = layout.dimensions();
  const auto at = layout.site_coordinates(site);
  std::array<float, 3> center{};
  for (std::size_t component = 0; component < 3; ++component) {
    auto upper = at;
    ++upper[component];
    const auto low = layout.local_face_index(component, at[0], at[1], at[2]);
    const auto high = layout.local_face_index(component, upper[0], upper[1], upper[2]);
    center[component] = 0.5F * (faces[component][low] + faces[component][high]);
  }
  const std::array<const GridBoundary*, 6> boundaries{&spec.x_lower, &spec.x_upper, &spec.y_lower,
                                                      &spec.y_upper, &spec.z_lower, &spec.z_upper};
  float largest = 0.0F;
  for (std::size_t normal = 0; normal < 3; ++normal) {
    // A single layer of sites is a direction of invariance with no walls.
    if (dimensions[normal] == 1) {
      continue;
    }
    for (const auto offset : {-1, 1}) {
      const auto neighbor = layout.neighbor_site(site, normal, offset);
      bool wall = false;
      if (neighbor.has_value()) {
        wall = spec.solid_site(*neighbor);
      } else if (boundaries[(2 * normal) + (offset < 0 ? 0 : 1)]->kind !=
                 GridBoundaryKind::periodic) {
        auto face = at;
        if (offset > 0) {
          ++face[normal];
        }
        wall = faces[normal][layout.local_face_index(normal, face[0], face[1], face[2])] == 0.0F;
      }
      if (!wall) {
        continue;
      }
      if (neighbor.has_value() && reach > 0.0F) {
        const auto square =
            (center[0] * center[0]) + (center[1] * center[1]) + (center[2] * center[2]);
        largest = std::max(largest, viscosity * std::sqrt(square) / reach);
        continue;
      }
      float square = 0.0F;
      for (std::size_t tangent = 0; tangent < 3; ++tangent) {
        if (tangent != normal) {
          square += center[tangent] * center[tangent];
        }
      }
      largest = std::max(largest, 2.0F * viscosity * std::sqrt(square) / layout.spacing()[normal]);
    }
  }
  return largest;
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

// The reduction of a shallow flow along one axis, after the checks that it
// states a solvable flow before and after columns without conductance close.
[[nodiscard]] inline ShallowFlowReduction reduce_shallow_flow(const SignalGridSpec& spec,
                                                              std::span<const float> mobility,
                                                              FlowAxis axis,
                                                              const FlowDrag& cells = {}) {
  validate_flow_grid(spec, axis);
  if (axis == FlowAxis::z) {
    throw std::invalid_argument(
        "shallow flow is depth-integrated along z; flow axis must be x or y");
  }
  ShallowFlowReduction reduction(spec, mobility, cells);
  validate_flow_grid(reduction.grid(), axis);
  return reduction;
}

// One solved depth-averaged pressure system: the velocity on every face of
// its grid and the pressure at every site of it.
struct DepthSystemSolve {
  std::vector<float> velocity;
  std::vector<double> pressure;
};

// A shallow flow driven through ports: the reduction to columns, the ports on
// the grid of columns, and the faces each port carries flow through.
class ShallowPortFlow {
 public:
  ShallowPortFlow(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                  std::span<const float> mobility, const FlowDrag& cells = {})
      : ports_(ports.begin(), ports.end()), reduction_(checked(spec, ports), mobility, cells) {
    reduced_ports_ = reduction_.reduced_ports(ports_);
    validate_flow_ports(reduction_.grid(), reduced_ports_);
    for (const auto& port : ports_) {
      faces_.push_back(
          make_port_faces(reduction_.original_layout(), port, reduction_.open_port_faces(port)));
    }
  }

  [[nodiscard]] const ShallowFlowReduction& reduction() const noexcept {
    return reduction_;
  }

  // The combined field over the original grid. `solve_system(system)` solves
  // one pressure system and returns its DepthSystemSolve on the grid of
  // columns.
  template <typename SolveSystem>
  [[nodiscard]] PortFlowSolution solve(float viscosity, SolveSystem&& solve_system,
                                       bool keep_basis = false) const {
    // What the cells drive with every port held at zero pressure.
    std::optional<PortFlowSolve> driven;
    if (!reduction_.column_force().empty()) {
      const std::vector<float> at_rest(ports_.size(), 0.0F);
      const auto boundary =
          port_flow_boundary(reduction_.reduced_layout(), reduced_ports_, at_rest);
      auto flux = reduction_.body_flux(reduction_.column_force(), boundary);
      const DepthAveragedFlowSystem forced(reduction_.grid(), reduction_.conductance(), boundary,
                                           flux);
      const DepthSystemSolve correction = solve_system(forced);
      for (std::size_t face = 0; face < flux.size(); ++face) {
        flux[face] += correction.velocity[face];
      }
      driven = PortFlowSolve{.velocity = reduction_.lift(flux),
                             .pressure = reduction_.lift_pressure(correction.pressure)};
    }
    return superpose_port_flows(
        ports_, faces_, reduction_.pressure_scale(viscosity),
        [&](std::span<const float> pressures) {
          const DepthAveragedFlowSystem system(
              reduction_.grid(), reduction_.conductance(),
              port_flow_boundary(reduction_.reduced_layout(), reduced_ports_, pressures));
          const DepthSystemSolve solved = solve_system(system);
          return PortFlowSolve{.velocity = reduction_.lift(solved.velocity),
                               .pressure = reduction_.lift_pressure(solved.pressure)};
        },
        std::move(driven), keep_basis);
  }

 private:
  [[nodiscard]] static const SignalGridSpec& checked(const SignalGridSpec& spec,
                                                     std::span<const FlowPort> ports) {
    validate_flow_ports(spec, ports);
    return spec;
  }

  std::vector<FlowPort> ports_;
  ShallowFlowReduction reduction_;
  std::vector<FlowPort> reduced_ports_;
  std::vector<PortFaces> faces_;
};

// The pressures of one depth-averaged pressure system, solved on the host in
// double precision.
[[nodiscard]] std::vector<double> solve_depth_averaged_pressure(
    const DepthAveragedFlowSystem& system, float tolerance, std::uint32_t max_iterations);

// The depth-averaged pressure that holds each port at the given pressure, at
// every site of the grid. It is empty for a geometry that shallow flow does
// not describe: columns that are not contiguous above one floor, or a port in
// a z face or short of its columns' depth.
[[nodiscard]] inline std::vector<double> shallow_port_pressure(const SignalGridSpec& spec,
                                                               std::span<const FlowPort> ports,
                                                               std::span<const float> pressures) {
  try {
    const ShallowFlowReduction reduction(spec, {});
    const auto reduced_ports = reduction.reduced_ports(ports);
    const DepthAveragedFlowSystem system(
        reduction.grid(), reduction.conductance(),
        port_flow_boundary(reduction.reduced_layout(), reduced_ports, pressures));
    const auto columns = solve_depth_averaged_pressure(system, 1.0e-6F, 50'000);
    std::vector<double> lifted(spec.site_count());
    for (std::size_t site = 0; site < lifted.size(); ++site) {
      lifted[site] = columns[site / spec.shape.z];
    }
    return lifted;
  } catch (const std::invalid_argument&) {
    return {};
  }
}

// How far one resolved block solve iterates.
// What preconditions the pressure of a resolved block system. The Schur
// complement D A^-1 G is taken as L (D M^-1 A M^-1 G)^-1 L, the least-squares
// commutator, with M the momentum diagonal and L = D M^-1 G, whose diagonal
// is `diagonal`. `held` is one at the sites whose pressure an open face holds
// and zero elsewhere; L is solved over those. `free_diagonal` is `diagonal`
// at the other fluid sites and zero at the held, where it scales the pressure
// of pockets no face opens.
struct PressurePreconditioner {
  std::vector<float> diagonal;
  std::vector<float> held;
  std::vector<float> free_diagonal;
};

[[nodiscard]] inline PressurePreconditioner pressure_preconditioner(
    const ResolvedFlowSystem& system) {
  PressurePreconditioner result{
      .diagonal = system.pressure_diagonal(), .held = {}, .free_diagonal = {}};
  const auto held = system.held_sites();
  result.held.assign(held.begin(), held.end());
  result.free_diagonal = result.diagonal;
  for (std::size_t site = 0; site < held.size(); ++site) {
    if (held[site] != 0) {
      result.free_diagonal[site] = 0.0F;
    }
  }
  return result;
}

struct ResolvedSolveControls {
  float relative_tolerance{1.0e-6F};
  std::uint32_t max_outer_iterations{500};
  float inner_relative_tolerance{1.0e-2F};
  std::uint32_t max_inner_iterations{50'000};
};

// One solved resolved system: what every face carries through a whole face of
// the grid, as solved and before any scaling, and how the solve went. A
// backend's own solve gives the velocity at each face's center instead.
struct ResolvedSystemSolve {
  std::vector<float> velocity;
  // The solved pressure at every site: the correction to the system's known
  // pressure.
  std::vector<float> pressure;
  std::uint32_t outer_iterations{0};
  std::uint64_t inner_iterations{0};
  float relative_residual{0.0F};
  float momentum_relative_residual{0.0F};
  double divergence_rms{0.0};
};

// The tolerance each solve on a backend is held to inside a refined solve. A
// backend that holds its vectors in binary32 cannot bring the residual of a
// large system far below this, whatever it is asked.
inline constexpr float refinement_tolerance = 1.0e-3F;
inline constexpr std::uint32_t refinement_passes = 12;

// Solves a block system to its tolerance by refinement. The residual of the
// solution so far is computed here in binary64, a backend solves for the
// correction that residual asks for, to `refinement_tolerance`, and the
// correction is added in binary64. The residual that judges convergence is
// then never one a backend rounded, so the tolerance a solve can reach does
// not depend on the precision of the backend's vectors.
// `solve_system(system, controls)` solves one block system on a backend.
template <typename SolveSystem>
[[nodiscard]] ResolvedSystemSolve solve_refined(const ResolvedFlowSystem& system,
                                                const ResolvedSolveControls& controls,
                                                SolveSystem&& solve_system) {
  const auto face_count = system.layout().total_face_count();
  const auto site_count = system.layout().site_count();
  const auto scale = system.continuity_scale();
  auto inner = controls;
  inner.relative_tolerance = std::max(controls.relative_tolerance, refinement_tolerance);
  std::vector<double> velocity(face_count, 0.0);
  std::vector<double> pressure(site_count, 0.0);
  std::vector<double> momentum(face_count, 0.0);
  std::vector<double> continuity(site_count, 0.0);
  double force_square = 0.0;
  for (std::size_t face = 0; face < face_count; ++face) {
    force_square += static_cast<double>(system.force()[face]) * system.force()[face];
  }
  ResolvedSystemSolve result;
  double momentum_square = 0.0;
  double continuity_square = 0.0;
  // The residual of the solution so far, and its squares.
  const auto measure = [&] {
    std::vector<double> applied;
    system.apply_momentum(velocity, applied);
    const auto gradient = system.gradient(pressure);
    const auto divergence = system.divergence(velocity);
    momentum_square = 0.0;
    continuity_square = 0.0;
    for (std::size_t face = 0; face < face_count; ++face) {
      momentum[face] = system.active()[face] != 0 ? static_cast<double>(system.force()[face]) -
                                                        applied[face] - gradient[face]
                                                  : 0.0;
      momentum_square += momentum[face] * momentum[face];
    }
    for (std::size_t site = 0; site < site_count; ++site) {
      continuity[site] = system.fluid()[site] != 0 ? -scale * divergence[site] : 0.0;
      continuity_square += continuity[site] * continuity[site];
    }
  };
  if (force_square == 0.0) {
    result.velocity.assign(face_count, 0.0F);
    result.pressure.assign(site_count, 0.0F);
    return result;
  }
  for (std::uint32_t pass = 0;; ++pass) {
    if (pass != 0) {
      measure();
      const auto residual = std::sqrt((momentum_square + continuity_square) / force_square);
      if (!std::isfinite(residual)) {
        throw std::runtime_error("resolved-flow refinement produced a non-finite residual");
      }
      result.relative_residual = static_cast<float>(residual);
      if (residual <= static_cast<double>(controls.relative_tolerance)) {
        break;
      }
      if (pass == refinement_passes) {
        throw std::runtime_error("resolved-flow refinement did not converge: relative residual " +
                                 std::to_string(residual));
      }
    }
    const ResolvedSystemSolve solved =
        pass == 0 ? solve_system(system, inner)
                  : solve_system(system.corrected(momentum, continuity), inner);
    for (std::size_t face = 0; face < face_count; ++face) {
      velocity[face] += static_cast<double>(solved.velocity[face]);
    }
    for (std::size_t site = 0; site < site_count; ++site) {
      pressure[site] += static_cast<double>(solved.pressure[site]);
    }
    result.outer_iterations += solved.outer_iterations;
    result.inner_iterations += solved.inner_iterations;
  }
  std::size_t fluid_count = 0;
  for (std::size_t site = 0; site < site_count; ++site) {
    fluid_count += system.fluid()[site] != 0 ? 1 : 0;
  }
  result.momentum_relative_residual = static_cast<float>(std::sqrt(momentum_square / force_square));
  result.divergence_rms =
      fluid_count == 0 ? 0.0
                       : std::sqrt(continuity_square / static_cast<double>(fluid_count)) / scale;
  result.velocity.resize(face_count);
  for (std::size_t face = 0; face < face_count; ++face) {
    result.velocity[face] =
        static_cast<float>(velocity[face] * static_cast<double>(system.flux_weight()[face]));
  }
  result.pressure.assign(pressure.begin(), pressure.end());
  return result;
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

// For a moving population the flow is affine in the pressure drop. Project
// the body-driven flux at zero boundary pressure, then adjust only the
// pressure-driven solution to meet the imposed mean inlet speed.
template <typename SolveSystem>
DepthAveragedFlowResult solve_shallow_axis_flow(const SignalGridSpec& spec,
                                                std::span<const float> mobility,
                                                const DepthAveragedFlowParameters& parameters,
                                                SolveSystem&& solve_system) {
  parameters.validate();
  const auto reduction = reduce_shallow_flow(spec, mobility, parameters.axis, parameters.cells);
  const auto axis = static_cast<std::size_t>(parameters.axis);
  auto boundary = axis_flow_boundary(reduction.reduced_layout(), axis);
  DepthAveragedFlowReport report;
  const DepthAveragedFlowSystem system(reduction.grid(), reduction.conductance(), boundary);
  const DepthSystemSolve driven_by_pressure = solve_system(system, report);
  const auto pressure_velocity = reduction.lift(driven_by_pressure.velocity);
  std::vector<float> driven;
  std::vector<double> forced_pressure;
  if (!reduction.column_force().empty()) {
    auto flux = reduction.body_flux(reduction.column_force(), boundary);
    std::fill(boundary.pressure.begin(), boundary.pressure.end(), 0.0F);
    const DepthAveragedFlowSystem forced(reduction.grid(), reduction.conductance(), boundary, flux);
    const DepthSystemSolve correction = solve_system(forced, report);
    for (std::size_t i = 0; i < flux.size(); ++i) flux[i] += correction.velocity[i];
    driven = reduction.lift(flux);
    forced_pressure = correction.pressure;
  }
  auto scaled =
      scale_velocity(spec, reduction.original_layout(), pressure_velocity,
                     reduction.open_inlet_faces(axis), parameters.mean_inlet_speed, driven);
  auto columns = driven_by_pressure.pressure;
  for (std::size_t column = 0; column < columns.size(); ++column) {
    columns[column] = columns[column] * static_cast<double>(scaled.factor) +
                      (forced_pressure.empty() ? 0.0 : forced_pressure[column]);
  }
  const auto lifted = reduction.lift_pressure(columns);
  const auto pressure_scale = reduction.pressure_scale(parameters.viscosity);
  std::vector<float> pressure(lifted.size());
  for (std::size_t site = 0; site < lifted.size(); ++site) {
    pressure[site] = static_cast<float>(lifted[site] * pressure_scale);
  }
  report.mean_inlet_speed = parameters.mean_inlet_speed;
  report.max_speed = scaled.max_speed;
  return {.field = std::move(scaled.field), .pressure = std::move(pressure), .report = report};
}

// Resolved flow along one axis, scaled to the stated mean inlet speed.
// `solve_system(system, controls)` solves one block system on a backend.
template <typename SolveSystem>
[[nodiscard]] ResolvedFlowResult solve_resolved_axis_flow(const SignalGridSpec& spec,
                                                          std::span<const float> drag,
                                                          const ResolvedFlowParameters& parameters,
                                                          SolveSystem&& solve_system) {
  parameters.validate();
  const ResolvedFlowSystem system(spec, drag, parameters.axis, parameters.cells);
  const ResolvedSolveControls controls{
      .relative_tolerance = parameters.relative_tolerance,
      .max_outer_iterations = parameters.max_outer_iterations,
      .inner_relative_tolerance = parameters.inner_relative_tolerance,
      .max_inner_iterations = parameters.max_inner_iterations,
  };
  ResolvedSystemSolve solved = solve_refined(system, controls, solve_system);
  // What the cells drive with both faces at zero pressure adds to the flow
  // the pressure drop drives, and only the latter is scaled to the stated
  // speed.
  ResolvedSystemSolve driven;
  if (!parameters.cells.source.empty()) {
    auto boundary = axis_flow_boundary(system.layout(), static_cast<std::size_t>(parameters.axis));
    std::fill(boundary.pressure.begin(), boundary.pressure.end(), 0.0F);
    const ResolvedFlowSystem forced(spec, drag, boundary, {}, parameters.cells);
    driven = solve_refined(forced, controls, solve_system);
    solved.outer_iterations += driven.outer_iterations;
    solved.inner_iterations += driven.inner_iterations;
    solved.relative_residual = std::max(solved.relative_residual, driven.relative_residual);
    solved.momentum_relative_residual =
        std::max(solved.momentum_relative_residual, driven.momentum_relative_residual);
  }
  const auto scaled =
      scale_velocity(spec, system.layout(), solved.velocity, system.open_inlet_faces(),
                     parameters.mean_inlet_speed, driven.velocity);
  // The solved pressure is the correction to the linear profile that falls
  // from one, a spacing before the first site, to zero a spacing past the
  // last.
  const auto component = static_cast<std::size_t>(parameters.axis);
  const auto count = static_cast<double>(system.layout().dimensions()[component]);
  const auto to_pascal = static_cast<double>(scaled.factor) * parameters.viscosity;
  std::vector<float> pressure(system.layout().site_count(), 0.0F);
  for (std::size_t site = 0; site < pressure.size(); ++site) {
    if (system.fluid()[site] == 0) {
      continue;
    }
    const auto along = static_cast<double>(system.layout().site_coordinates(site)[component]);
    const auto linear = 1.0 - ((along + 1.0) / (count + 1.0));
    pressure[site] =
        static_cast<float>((linear + static_cast<double>(solved.pressure[site])) * to_pascal);
    if (!driven.pressure.empty()) {
      pressure[site] += driven.pressure[site] * parameters.viscosity;
    }
  }
  return {
      .field = scaled.field,
      .pressure = std::move(pressure),
      .report = {.outer_iterations = solved.outer_iterations,
                 .inner_iterations = solved.inner_iterations,
                 .relative_residual = solved.relative_residual,
                 .momentum_relative_residual = solved.momentum_relative_residual,
                 .divergence_rms = static_cast<float>(
                     (solved.divergence_rms * std::abs(scaled.factor)) + driven.divergence_rms),
                 .mean_inlet_speed = parameters.mean_inlet_speed,
                 .max_speed = scaled.max_speed,
                 .min_gap_voxels = system.minimum_gap_voxels()},
  };
}

// Resolved flow driven through ports, as the combination of one block solve
// for each speed port. `solve_system(system, controls)` solves one block
// system on a backend.
template <typename SolveSystem>
[[nodiscard]] ResolvedPortFlowResult solve_resolved_port_flow(
    const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
    const ResolvedPortFlowParameters& parameters, SolveSystem&& solve_system) {
  parameters.validate();
  validate_flow_ports(spec, ports);
  const FlowGridLayout layout(spec);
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
  const ResolvedSolveControls controls{
      .relative_tolerance = parameters.relative_tolerance,
      .max_outer_iterations = parameters.max_outer_iterations,
      .inner_relative_tolerance = parameters.inner_relative_tolerance,
      .max_inner_iterations = parameters.max_inner_iterations,
  };
  ResolvedPortFlowReport report;
  const auto measure = [&](const ResolvedSystemSolve& solved) {
    report.outer_iterations += solved.outer_iterations;
    report.inner_iterations += solved.inner_iterations;
    report.relative_residual = std::max(report.relative_residual, solved.relative_residual);
    report.momentum_relative_residual =
        std::max(report.momentum_relative_residual, solved.momentum_relative_residual);
  };
  // The cells' drag is part of every solve. What their force drives with
  // every port at zero pressure adds to the flow the ports drive.
  const FlowDrag dragging{.drag = parameters.cells.drag, .source = {}};
  std::optional<PortFlowSolve> by_cells;
  if (!parameters.cells.source.empty()) {
    const std::vector<float> at_rest(ports.size(), 0.0F);
    const ResolvedFlowSystem forced(spec, drag, port_flow_boundary(layout, ports, at_rest), {},
                                    parameters.cells);
    ResolvedSystemSolve solved = solve_refined(forced, controls, solve_system);
    measure(solved);
    by_cells = PortFlowSolve{
        .velocity = std::move(solved.velocity),
        .pressure = std::vector<double>(solved.pressure.begin(), solved.pressure.end())};
  }
  // The block system is solved at unit viscosity, so its pressures are in
  // units of the viscosity.
  const auto solution = superpose_port_flows(
      ports, faces, static_cast<double>(parameters.viscosity),
      [&](std::span<const float> pressures) {
        // Where the geometry allows, solve for the correction to the shallow
        // flow's pressure, which already carries the drop along each channel.
        const auto known = shallow_port_pressure(spec, ports, pressures);
        const ResolvedFlowSystem system(spec, drag, port_flow_boundary(layout, ports, pressures),
                                        known, dragging);
        ResolvedSystemSolve solved = solve_refined(system, controls, solve_system);
        measure(solved);
        PortFlowSolve result{.velocity = std::move(solved.velocity),
                             .pressure = std::vector<double>(spec.site_count(), 0.0)};
        for (std::size_t site = 0; site < result.pressure.size(); ++site) {
          if (system.fluid()[site] != 0) {
            result.pressure[site] =
                static_cast<double>(solved.pressure[site]) + (known.empty() ? 0.0 : known[site]);
          }
        }
        return result;
      },
      std::move(by_cells), parameters.keep_basis);

  // The divergence of the combined field and the gaps of the geometry do not
  // depend on the pressures the ports hold.
  const std::vector<float> at_rest(ports.size(), 0.0F);
  const ResolvedFlowSystem system(spec, drag, port_flow_boundary(layout, ports, at_rest), {},
                                  dragging);
  const std::vector<double> velocity(solution.velocity.begin(), solution.velocity.end());
  const auto divergence = system.flux_divergence(velocity);
  double square_sum = 0.0;
  std::size_t fluid_count = 0;
  for (std::size_t site = 0; site < divergence.size(); ++site) {
    if (system.fluid()[site] != 0) {
      square_sum += divergence[site] * divergence[site];
      ++fluid_count;
    }
  }
  report.solves = solution.solves;
  report.divergence_rms =
      fluid_count == 0
          ? 0.0F
          : static_cast<float>(std::sqrt(square_sum / static_cast<double>(fluid_count)));
  report.max_speed = solution.max_speed;
  report.min_gap_voxels = system.minimum_gap_voxels();
  return {
      .field = make_velocity_field(spec, layout, solution.velocity),
      .pressure = solution.pressure,
      .report = report,
      .ports = solution.ports,
      .basis = std::move(solution.basis),
  };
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

// Advances a flow with inertia through ports. Each fluid step solves the
// block system of the resolved flow with the fluid's inertia added to its
// drag, and what the step inherits on its right-hand side: the velocities
// before it and the momentum they carry, which `convect(system, velocity)`
// gives on a backend as div(u u) at every face. The first step from a state
// differences time backward over one step, and each later step of the same
// length over two, with the momentum flux extrapolated to the new time.
//
// A step is linear in the pressures its ports hold, so it is the same
// combination as a Stokes port flow: one solve for every port held alone at
// unit pressure, which serves every step of one length, and one solve a step
// for what the step inherits with every port at zero.
template <typename SolveSystem, typename Convect>
[[nodiscard]] InertialFlowResult advance_inertial_port_flow(
    const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
    const FlowState& state, const InertialFlowParameters& parameters, SolveSystem&& solve_system,
    Convect&& convect) {
  parameters.validate();
  validate_flow_ports(spec, ports, !parameters.cells.source.empty() || !state.velocity.empty());
  const FlowGridLayout layout(spec);
  const auto face_count = layout.total_face_count();
  if ((!state.velocity.empty() && state.velocity.size() != face_count) ||
      (!state.previous_velocity.empty() && state.previous_velocity.size() != face_count)) {
    throw std::invalid_argument("a flow state must hold one velocity per grid face");
  }
  const auto faces = open_port_faces(spec, layout, ports);
  const ResolvedSolveControls controls{
      .relative_tolerance = parameters.relative_tolerance,
      .max_outer_iterations = parameters.max_outer_iterations,
      .inner_relative_tolerance = parameters.inner_relative_tolerance,
      .max_inner_iterations = parameters.max_inner_iterations,
  };
  InertialFlowReport report;
  const auto measure = [&](const ResolvedSystemSolve& solved) {
    ++report.solves;
    report.outer_iterations += solved.outer_iterations;
    report.inner_iterations += solved.inner_iterations;
    report.relative_residual = std::max(report.relative_residual, solved.relative_residual);
    report.momentum_relative_residual =
        std::max(report.momentum_relative_residual, solved.momentum_relative_residual);
  };
  const std::vector<float> at_rest(ports.size(), 0.0F);
  const auto closed = port_flow_boundary(layout, ports, at_rest);
  const FlowDrag dragging{.drag = parameters.cells.drag, .source = {}};
  // The geometry of every step: which faces carry flow.
  const ResolvedFlowSystem geometry(spec, drag, closed, {}, dragging);
  const auto viscosity = static_cast<double>(parameters.viscosity);
  const auto density = static_cast<double>(parameters.density);
  const auto spacing =
      static_cast<double>(*std::min_element(layout.spacing().begin(), layout.spacing().end()));

  std::vector<float> velocity = state.velocity;
  velocity.resize(face_count, 0.0F);
  std::vector<float> previous = state.previous_velocity;
  auto previous_step = static_cast<double>(state.time_step);
  std::vector<float> carried;
  std::vector<float> previous_carried;
  const auto fastest = [&] {
    float speed = 0.0F;
    for (const auto value : velocity) {
      speed = std::max(speed, std::abs(value));
    }
    return static_cast<double>(speed);
  };

  FlowPortBasis basis;
  double basis_inertia = -1.0;
  // The system every step of one length solves, but for what the step
  // inherits. A backend keeps what it holds of a system between solves of
  // one operator, so the steps and the momentum flux share this one's.
  std::optional<ResolvedFlowSystem> stepping;
  PortFlowSolution solution;
  const auto duration = static_cast<double>(parameters.duration);
  double remaining = duration;
  double passed = 0.0;
  while (remaining > 1.0e-6 * duration) {
    if (report.steps >= parameters.max_steps) {
      throw std::runtime_error("inertial flow did not cover its duration within the step limit");
    }
    auto step = duration;
    if (density > 0.0) {
      if (parameters.time_step > 0.0F) {
        step = static_cast<double>(parameters.time_step);
      } else {
        const auto speed = fastest();
        const auto limit =
            speed > 0.0 ? static_cast<double>(parameters.courant) * spacing / speed : duration;
        while (step > limit) {
          step *= 0.5;
        }
      }
      // A step that overshoots the rest by more than rounding is cut to it.
      if (step > remaining * (1.0 + 1.0e-5)) {
        step = remaining;
      }
    }
    const auto second_order =
        density > 0.0 && !previous.empty() && std::abs(previous_step - step) <= 1.0e-4 * step;
    const auto rate = density / (viscosity * step);
    const auto inertia = density > 0.0 ? (second_order ? 1.5 : 1.0) * rate : 0.0;
    if (inertia != basis_inertia) {
      std::uint32_t solves = 0;
      basis = port_flow_basis(
          faces, viscosity,
          [&](std::span<const float> pressures) {
            const auto known = shallow_port_pressure(spec, ports, pressures);
            const ResolvedFlowSystem system(spec, drag,
                                            port_flow_boundary(layout, ports, pressures), known,
                                            dragging, static_cast<float>(inertia));
            ResolvedSystemSolve solved = solve_refined(system, controls, solve_system);
            measure(solved);
            PortFlowSolve result{.velocity = std::move(solved.velocity),
                                 .pressure = std::vector<double>(spec.site_count(), 0.0)};
            for (std::size_t site = 0; site < result.pressure.size(); ++site) {
              if (system.fluid()[site] != 0) {
                result.pressure[site] = static_cast<double>(solved.pressure[site]) +
                                        (known.empty() ? 0.0 : known[site]);
              }
            }
            return result;
          },
          {}, solves);
      basis_inertia = inertia;
      stepping.emplace(spec, drag, closed, std::span<const double>{}, parameters.cells,
                       static_cast<float>(inertia));
    }
    // What the step inherits, and the flow it drives with every port at zero.
    std::vector<double> inherited(face_count, 0.0);
    if (density > 0.0) {
      // Inertia and the momentum flux are those of the velocity at each
      // face's center, which the state holds as the volume the face carries.
      const auto moving = geometry.point_velocity(velocity);
      const auto moved_before =
          second_order ? geometry.point_velocity(previous) : std::vector<float>{};
      if (second_order && previous_carried.empty()) {
        previous_carried = convect(*stepping, std::span<const float>(moved_before));
      }
      carried = convect(*stepping, std::span<const float>(moving));
      const auto ratio = density / viscosity;
      for (std::size_t face = 0; face < face_count; ++face) {
        if (second_order) {
          inherited[face] = rate * (2.0 * moving[face] - 0.5 * moved_before[face]) -
                            ratio * (2.0 * carried[face] -
                                     (previous_carried.empty() ? 0.0 : previous_carried[face]));
        } else {
          inherited[face] = rate * moving[face] - ratio * carried[face];
        }
      }
    }
    if (density > 0.0 || !parameters.cells.source.empty()) {
      const auto forced = stepping->forced(inherited);
      ResolvedSystemSolve solved = solve_refined(forced, controls, solve_system);
      measure(solved);
      basis.driven_velocity = std::move(solved.velocity);
      basis.driven_pressure.assign(solved.pressure.begin(), solved.pressure.end());
    }
    solution = combine_port_flows(basis, ports);
    double moved = 0.0;
    double size = 0.0;
    for (std::size_t face = 0; face < face_count; ++face) {
      const auto difference = static_cast<double>(solution.velocity[face]) - velocity[face];
      moved += difference * difference;
      size += static_cast<double>(solution.velocity[face]) * solution.velocity[face];
    }
    report.change = size > 0.0 ? static_cast<float>(std::sqrt(moved / size)) : 0.0F;
    previous = std::move(velocity);
    previous_carried = std::move(carried);
    previous_step = step;
    velocity = solution.velocity;
    ++report.steps;
    report.time_step = static_cast<float>(step);
    remaining -= step;
    passed += step;
    if (density == 0.0) {
      report.steady = true;
      passed = duration;
      break;
    }
    if (parameters.steady_tolerance > 0.0F &&
        static_cast<double>(report.change) <=
            static_cast<double>(parameters.steady_tolerance) * step) {
      report.steady = true;
      passed = duration;
      break;
    }
  }

  const std::vector<double> field(velocity.begin(), velocity.end());
  const auto divergence = geometry.flux_divergence(field);
  double square_sum = 0.0;
  std::size_t fluid_count = 0;
  for (std::size_t site = 0; site < divergence.size(); ++site) {
    if (geometry.fluid()[site] != 0) {
      square_sum += divergence[site] * divergence[site];
      ++fluid_count;
    }
  }
  report.divergence_rms =
      fluid_count == 0
          ? 0.0F
          : static_cast<float>(std::sqrt(square_sum / static_cast<double>(fluid_count)));
  report.max_speed = solution.max_speed;
  FlowState advanced{
      .velocity = velocity,
      .previous_velocity = density > 0.0 ? std::move(previous) : std::vector<float>{},
      .time_step = density > 0.0 ? static_cast<float>(previous_step) : 0.0F,
      .time = state.time + passed};
  return {
      .field = make_velocity_field(spec, layout, velocity),
      .pressure = std::move(solution.pressure),
      .state = std::move(advanced),
      .report = report,
      .ports = std::move(solution.ports),
  };
}

}  // namespace microsimulator::detail

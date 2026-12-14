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
#include <type_traits>
#include <utility>
#include <vector>

#include "core/flow_grid.hpp"
#include "core/parallel.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::detail {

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
    layers_.resize(columns);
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
          ++layers_[column];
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
  const std::vector<float>& heights() const {
    return heights_;
  }
  const std::vector<std::uint32_t>& layers() const {
    return layers_;
  }
  std::uint32_t bottom() const {
    return bottom_;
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
    // Each horizontal face of the reduced grid maps to one contiguous
    // z-run. Both columns start at the common floor, so only their shared
    // fluid layers carry the flux. An exterior face has just one column.
    const auto depth = original_.shape.z;
    for (std::size_t index = 0; index < reduced_layout_.face_offsets()[2]; ++index) {
      const auto [component, face] = reduced_layout_.face_coordinates(index);
      const auto lower = reduced_layout_.adjacent_site(component, face, -1);
      const auto upper = reduced_layout_.adjacent_site(component, face, 1);
      const auto lo = lower ? *lower : *upper;
      const auto hi = upper ? *upper : lo;
      const auto height = std::min(heights_[lo], heights_[hi]);
      if (height > 0.0F) {
        std::fill_n(velocity.data() + index * depth + bottom_, std::min(layers_[lo], layers_[hi]),
                    flux[index] / height);
      }
    }
    std::vector<double> horizontal(depth);
    // Integrate horizontal divergence upward, spreading the small column
    // pressure residual uniformly over depth so both floor and roof stay closed.
    for (std::uint32_t x = 0; x < original_.shape.x; ++x) {
      for (std::uint32_t y = 0; y < original_.shape.y; ++y) {
        const auto layers = layers_[reduced_layout_.site_index(x, y, 0)];
        if (layers < 2) continue;
        double sum = 0.0;
        for (std::uint32_t z = bottom_; z < bottom_ + layers; ++z) {
          const double dx = (velocity[original_layout_.face_index(0, x + 1, y, z)] -
                             velocity[original_layout_.face_index(0, x, y, z)]) /
                            original_.spacing.x;
          const double dy = (velocity[original_layout_.face_index(1, x, y + 1, z)] -
                             velocity[original_layout_.face_index(1, x, y, z)]) /
                            original_.spacing.y;
          horizontal[z - bottom_] = dx + dy;
          sum += dx + dy;
        }
        const double mean = sum / static_cast<double>(layers);
        double vertical = 0.0;
        for (std::size_t k = 0; k + 1 < layers; ++k) {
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
    const auto dims = original_layout_.face_dimensions(axis);
    for (std::uint32_t x = 0; x < (axis == 0 ? 1u : dims[0]); ++x) {
      for (std::uint32_t y = 0; y < (axis == 1 ? 1u : dims[1]); ++y) {
        const auto column = reduced_layout_.site_index(x, y, 0);
        if (conductance_[column] > 0.0F) {
          const auto first = original_layout_.face_index(axis, x, y, bottom_);
          std::fill_n(result.data() + first, layers_[column], std::uint8_t{1});
        }
      }
    }
    return result;
  }

 private:
  const SignalGridSpec& original_;
  FlowGridLayout original_layout_;
  SignalGridSpec grid_;
  FlowGridLayout reduced_layout_;
  std::vector<float> heights_, conductance_;
  std::vector<std::uint32_t> layers_;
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

// The operator of a depth-averaged system on a vector over its active sites:
// at each, its boundary conductance times its value, plus, for each of its six
// slots that names a neighbor, the slot's conductance over the square of the
// spacing along its axis times the difference of the two values.
inline void apply_depth_operator(const FlowGridLayout& layout,
                                 std::span<const std::uint32_t> neighbors,
                                 std::span<const float> slot_conductance,
                                 std::span<const float> boundary_conductance,
                                 std::span<const double> input, std::vector<double>& output) {
  if (input.size() != boundary_conductance.size()) {
    throw std::invalid_argument("depth-averaged flow vector has the wrong size");
  }
  output.resize(input.size());
  std::array<double, 3> inverse_square{};
  for (std::size_t component = 0; component < 3; ++component) {
    inverse_square[component] =
        1.0 / (static_cast<double>(layout.spacing()[component]) * layout.spacing()[component]);
  }
  parallel_for(input.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t index = begin; index < end; ++index) {
      double result = static_cast<double>(boundary_conductance[index]) * input[index];
      for (std::size_t slot = 0; slot < 6; ++slot) {
        const auto neighbor = neighbors[(6 * index) + slot];
        if (neighbor == ActiveDepthSystem::no_neighbor) {
          continue;
        }
        const auto conductance =
            static_cast<double>(slot_conductance[(6 * index) + slot]) * inverse_square[slot / 2];
        result += conductance * (input[index] - input[neighbor]);
      }
      output[index] = result;
    }
  });
}

// The pressure at every site of a grid, from the pressures of a system's
// active sites, each written to the site it names; it is zero elsewhere.
[[nodiscard]] inline std::vector<double> scatter_depth_pressure(
    const FlowGridLayout& layout, std::span<const std::uint32_t> sites,
    std::span<const double> pressure) {
  if (pressure.size() != sites.size()) {
    throw std::invalid_argument("depth-averaged pressure vector has the wrong size");
  }
  std::vector<double> result(layout.site_count(), 0.0);
  for (std::size_t index = 0; index < pressure.size(); ++index) {
    result[sites[index]] = pressure[index];
  }
  return result;
}

// The depth-averaged velocity on every face of a grid, from the pressure and
// the mobility at every site: between two sites, the harmonic mean of their
// mobilities times the fall of the pressure over the spacing; on a face of
// the grid's boundary, the face's conductance times the pressure beyond it
// less the pressure of its site.
[[nodiscard]] inline std::vector<float> depth_velocity(const FlowGridLayout& layout,
                                                       std::span<const float> mobility,
                                                       std::span<const float> face_conductance,
                                                       std::span<const float> face_pressure,
                                                       std::span<const double> pressure) {
  if (pressure.size() != layout.site_count()) {
    throw std::invalid_argument("depth-averaged pressure vector has the wrong size");
  }
  std::vector<float> result(layout.total_face_count(), 0.0F);
  parallel_for(result.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t face_index = begin; face_index < end; ++face_index) {
      const auto [component, face] = layout.face_coordinates(face_index);
      const auto lower = layout.adjacent_site(component, face, -1);
      const auto upper = layout.adjacent_site(component, face, 1);
      const auto spacing = static_cast<double>(layout.spacing()[component]);
      double value = 0.0;
      if (lower.has_value() && upper.has_value()) {
        const auto face_mobility = harmonic_mean(mobility[*lower], mobility[*upper]);
        value =
            -static_cast<double>(face_mobility) * (pressure[*upper] - pressure[*lower]) / spacing;
      } else {
        const auto site = upper.has_value() ? *upper : *lower;
        value = static_cast<double>(face_conductance[face_index]) *
                (static_cast<double>(face_pressure[face_index]) - pressure[site]);
      }
      result[face_index] = static_cast<float>(value);
    }
  });
  return result;
}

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
          right_hand_side_[site] += flux_difference(body_flux, coordinates, component);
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

  // The body-driven correction has the same open faces and conductances
  // as the pressure solve. Only its boundary pressure and forcing change.
  void drive_by_flux(std::span<const float> flux) {
    if (flux.size() != layout_.total_face_count())
      throw std::logic_error("body flux does not match the grid's faces");
    std::fill(face_pressure_.begin(), face_pressure_.end(), 0.0F);
    std::fill(right_hand_side_.begin(), right_hand_side_.end(), 0.0F);
    for (std::size_t i = 0; i < active_.size(); ++i) {
      const auto site = active_.sites[i];
      const auto coordinates = layout_.site_coordinates(site);
      float value = 0.0F;
      for (std::size_t axis = 0; axis < 3; ++axis)
        value += flux_difference(flux, coordinates, axis);
      active_.right_hand_side[i] = right_hand_side_[site] = value;
    }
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
    apply_depth_operator(layout_, active_.neighbors, active_.conductance,
                         active_.boundary_conductance, input, output);
  }

  // The pressure at every site of the grid, from the pressures of the active
  // sites; it is zero elsewhere.
  [[nodiscard]] std::vector<double> scatter(std::span<const double> pressure) const {
    return scatter_depth_pressure(layout_, active_.sites, pressure);
  }

  // The velocity on every face of the grid, from the pressure at every site.
  [[nodiscard]] std::vector<float> velocity(std::span<const double> pressure) const {
    return depth_velocity(layout_, mobility_, face_conductance_, face_pressure_, pressure);
  }

 private:
  float flux_difference(std::span<const float> flux, std::array<std::uint32_t, 3> face,
                        std::size_t axis) const {
    const auto lo = layout_.face_index(axis, face[0], face[1], face[2]);
    ++face[axis];
    const auto hi = layout_.face_index(axis, face[0], face[1], face[2]);
    return (flux[lo] - flux[hi]) / layout_.spacing()[axis];
  }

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

// For a moving population the flow is affine in the pressure drop. Project
// the body-driven flux at zero boundary pressure, then adjust only the
// pressure-driven solution to meet the imposed mean inlet speed.
template <typename SolveSystem, typename Reconstruct = std::nullptr_t>
DepthAveragedFlowResult solve_shallow_axis_flow(const SignalGridSpec& spec,
                                                std::span<const float> mobility,
                                                const DepthAveragedFlowParameters& parameters,
                                                SolveSystem&& solve_system,
                                                Reconstruct reconstruct = nullptr) {
  parameters.validate();
  const auto reduction = reduce_shallow_flow(spec, mobility, parameters.axis, parameters.cells);
  const auto axis = static_cast<std::size_t>(parameters.axis);
  auto boundary = axis_flow_boundary(reduction.reduced_layout(), axis);
  DepthAveragedFlowReport report;
  DepthAveragedFlowSystem system(reduction.grid(), reduction.conductance(), boundary);
  DepthSystemSolve driven_by_pressure = solve_system(system, report);
  std::vector<float> flux;
  DepthSystemSolve correction;
  if (!reduction.column_force().empty()) {
    flux = reduction.body_flux(reduction.column_force(), boundary);
    system.drive_by_flux(flux);
    correction = solve_system(system, report);
  }
  auto [scaled, columns] = [&]() {
    if constexpr (!std::is_same_v<Reconstruct, std::nullptr_t>) {
      if (!flux.empty()) return reconstruct(reduction, flux);
    }
    const auto pressure_velocity = reduction.lift(driven_by_pressure.velocity);
    std::vector<float> driven;
    if (!flux.empty()) {
      for (std::size_t i = 0; i < flux.size(); ++i) flux[i] += correction.velocity[i];
      driven = reduction.lift(flux);
    }
    auto velocity =
        scale_velocity(spec, reduction.original_layout(), pressure_velocity,
                       reduction.open_inlet_faces(axis), parameters.mean_inlet_speed, driven);
    auto pressure = std::move(driven_by_pressure.pressure);
    for (std::size_t column = 0; column < pressure.size(); ++column) {
      pressure[column] = pressure[column] * static_cast<double>(velocity.factor) +
                         (correction.pressure.empty() ? 0.0 : correction.pressure[column]);
    }
    return std::pair{std::move(velocity), std::move(pressure)};
  }();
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

}  // namespace microsimulator::detail

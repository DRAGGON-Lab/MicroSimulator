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

#include "core/flow_grid.hpp"
#include "core/parallel.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::detail {

// The pressure system of flow between a floor and a ceiling. Every site has the
// mobility of flow between parallel plates as far apart as its column is deep,
// lowered by the drag of the cells there. Where every column has one depth and
// no cell acts, nothing moves along z, and one layer of sites stands for all
// of them. Otherwise the pressure varies along z as well: fluid turns up and
// down near a step over a distance of about the depth, and passes over and
// under cells that hold it back.
class ShallowFlowReduction {
 public:
  ShallowFlowReduction(const SignalGridSpec& spec, const FlowDrag& forcing = {})
      : original_(spec), original_layout_(spec), grid_(spec), reduced_layout_(spec) {
    spec.validate();
    if ((!forcing.drag.empty() && forcing.drag.size() != spec.site_count()) ||
        (!forcing.source.empty() && forcing.source.size() != spec.site_count())) {
      throw std::invalid_argument("flow drag must hold one value per grid site");
    }
    grid_.velocity_field.reset();
    grid_.reaction.reset();
    grid_.z_lower = {};
    grid_.z_upper = {};
    // The system's grid keeps each side's boundary kind, which says where a
    // port may open. Reservoir patches play no part in the flow.
    for (auto* boundary : {&grid_.x_lower, &grid_.x_upper, &grid_.y_lower, &grid_.y_upper}) {
      boundary->patches.clear();
    }
    const auto columns = static_cast<std::size_t>(spec.shape.x) * spec.shape.y;
    std::vector<float> heights(columns, 0.0F);
    std::uint32_t common_bottom = spec.shape.z;
    float max_height = 0.0F;
    bool steps = false;
    for (std::uint32_t x = 0; x < spec.shape.x; ++x) {
      for (std::uint32_t y = 0; y < spec.shape.y; ++y) {
        const auto column = static_cast<std::size_t>(x) * spec.shape.y + y;
        bool started = false, ended = false;
        for (std::uint32_t z = 0; z < spec.shape.z; ++z) {
          const auto site = original_layout_.site_index(x, y, z);
          if (spec.solid_site(site)) {
            if (started) ended = true;
            continue;
          }
          if (ended)
            throw std::invalid_argument(
                "shallow flow needs contiguous fluid columns; use resolved flow");
          if (!started) {
            if (common_bottom == spec.shape.z) common_bottom = z;
            if (z != common_bottom)
              throw std::invalid_argument(
                  "shallow flow needs a common planar floor; use resolved flow");
          }
          started = true;
          heights[column] += spec.spacing.z;
        }
        if (started) {
          steps = steps || (max_height > 0.0F && heights[column] != max_height);
          max_height = std::max(max_height, heights[column]);
        }
      }
    }
    bottom_ = common_bottom;
    max_height_ = max_height;
    // A gap of height H has a mobility that goes as H^2, here relative to that
    // of the tallest column, so it conducts as H^3.
    std::vector<float> mobility(columns, 0.0F);
    for (std::size_t i = 0; i < columns && max_height > 0.0F; ++i) {
      const auto relative_height = heights[i] / max_height;
      mobility[i] = relative_height * relative_height;
    }
    const auto acts = check_forcing(forcing);
    if (!steps && !acts) {
      grid_.shape.z = 1;
    }
    const auto sites = grid_.site_count();
    grid_.obstacles.assign(sites, 1);
    mobility_.assign(sites, 0.0F);
    for (std::size_t site = 0; site < sites; ++site) {
      const auto column = site / grid_.shape.z;
      if (mobility[column] > 0.0F && (grid_.shape.z == 1 || !spec.solid_site(site))) {
        grid_.obstacles[site] = 0;
        mobility_[site] = mobility[column];
      }
    }
    // Cells and porous regions add their drag to that of the floor and roof at
    // the sites where they are. A site in a gap of height H with the drag d has
    // its mobility divided by 1 + H^2 d / 12, and the force of the cells there
    // drives it as a pressure gradient does, in the units of the system.
    if (acts && !forcing.drag.empty()) {
      for (std::size_t site = 0; site < sites; ++site) {
        const auto height = static_cast<double>(heights[site / grid_.shape.z]);
        mobility_[site] = static_cast<float>(static_cast<double>(mobility_[site]) /
                                             (1.0 + (height * height * forcing.drag[site] / 12.0)));
      }
    }
    if (acts && !forcing.source.empty()) {
      const auto scale = static_cast<double>(max_height) * max_height / 12.0;
      force_.assign(sites, {0.0F, 0.0F, 0.0F});
      for (std::size_t site = 0; site < sites; ++site) {
        for (std::size_t axis = 0; axis < 3 && mobility_[site] > 0.0F; ++axis) {
          force_[site][axis] = static_cast<float>(scale * forcing.source[site][axis]);
        }
      }
    }
    reduced_layout_ = FlowGridLayout(grid_);
  }

  // The force of the cells on the fluid at each site, as the pressure gradient
  // that would drive it alike. Empty where no cells act.
  [[nodiscard]] const std::vector<std::array<float, 3>>& force() const noexcept {
    return force_;
  }

  // The grid of the system, solid wherever no fluid flows: the original's
  // sites, or a single layer of them where nothing moves along z.
  const SignalGridSpec& grid() const {
    return grid_;
  }
  const FlowGridLayout& original_layout() const {
    return original_layout_;
  }
  const FlowGridLayout& reduced_layout() const {
    return reduced_layout_;
  }
  // The mobility at every site of the system's grid.
  const std::vector<float>& mobility() const {
    return mobility_;
  }

  // What turns a pressure of the reduced system into Pa. The system's
  // mobility is relative to that of the tallest column, whose gap of height H
  // has the mobility H^2 / (12 viscosity) of flow between parallel plates.
  [[nodiscard]] double pressure_scale(float viscosity) const {
    return 12.0 * static_cast<double>(viscosity) /
           (static_cast<double>(max_height_) * static_cast<double>(max_height_));
  }

  // What the system's sites hold, at every site of the original grid, and zero
  // in solid.
  template <typename Value>
  [[nodiscard]] std::vector<Value> lift_sites(std::span<const Value> solved) const {
    if (solved.size() != mobility_.size()) {
      throw std::logic_error("shallow site values size mismatch");
    }
    std::vector<Value> values(original_layout_.site_count(), Value{0});
    for (std::size_t site = 0; site < values.size(); ++site) {
      if (!original_.solid_site(site)) {
        values[site] = solved[system_site(site)];
      }
    }
    return values;
  }

  // The sites of the original grid that hold fluid.
  [[nodiscard]] std::size_t fluid_sites() const {
    std::size_t count = 0;
    for (std::size_t site = 0; site < original_layout_.site_count(); ++site) {
      count += original_.solid_site(site) ? 0 : 1;
    }
    return count;
  }

  // A port of the original grid as a port of the system's grid. A port must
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
    if (grid_.shape.z == 1) {
      reduced.patch.begin[1] = 0;
      reduced.patch.end[1] = 1;
    }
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
  // of its patch that open onto fluid that flows.
  std::vector<std::size_t> open_port_faces(const FlowPort& port) const {
    std::vector<std::size_t> faces;
    for_each_port_face(original_layout_, port, [&](std::size_t face, std::size_t site) {
      if (!original_.solid_site(site) && mobility_[system_site(site)] > 0.0F) {
        faces.push_back(face);
      }
    });
    return faces;
  }

  // Integrate the imposed pressure-gradient-equivalent body force across each
  // half cell in series. Only open faces carry this part of the velocity.
  std::vector<float> body_velocity(std::span<const std::array<float, 3>> force,
                                   const FlowBoundary& boundary) const {
    if (force.size() != mobility_.size()) {
      throw std::invalid_argument("shallow flow needs one body force per site");
    }
    for (const auto& f : force) {
      if (!std::isfinite(f[0]) || !std::isfinite(f[1]) || !std::isfinite(f[2])) {
        throw std::invalid_argument("shallow-flow body force must be finite");
      }
    }
    std::vector<float> velocity(reduced_layout_.total_face_count());
    for (std::size_t i = 0; i < velocity.size(); ++i) {
      const auto [axis, face] = reduced_layout_.face_coordinates(i);
      const auto lower = reduced_layout_.adjacent_site(axis, face, -1);
      const auto upper = reduced_layout_.adjacent_site(axis, face, 1);
      if (lower && upper) {
        velocity[i] = harmonic_mean(mobility_[*lower], mobility_[*upper]) *
                      (0.5F * force[*lower][axis] + 0.5F * force[*upper][axis]);
      } else if (boundary.open[i]) {
        const auto site = lower ? *lower : *upper;
        velocity[i] = mobility_[site] * force[site][axis];
      }
    }
    return velocity;
  }

  // The velocity on every face of the original grid. A single layer of sites
  // has the velocity of every layer of them.
  std::vector<float> lift(std::vector<float> solved) const {
    if (solved.size() != reduced_layout_.total_face_count()) {
      throw std::logic_error("shallow velocity size mismatch");
    }
    if (grid_.shape.z == original_.shape.z) {
      return solved;
    }
    std::vector<float> velocity(original_layout_.total_face_count(), 0.0F);
    for (std::size_t index = 0; index < velocity.size(); ++index) {
      const auto [component, face] = original_layout_.face_coordinates(index);
      if (component == 2) {
        continue;
      }
      const auto lower = original_layout_.adjacent_site(component, face, -1);
      const auto upper = original_layout_.adjacent_site(component, face, 1);
      if ((lower && original_.solid_site(*lower)) || (upper && original_.solid_site(*upper))) {
        continue;
      }
      velocity[index] = solved[reduced_layout_.face_index(component, face[0], face[1], 0)];
    }
    return velocity;
  }

 private:
  // Whether cells or porous regions act on the fluid anywhere.
  [[nodiscard]] bool check_forcing(const FlowDrag& forcing) const {
    bool acts = false;
    for (std::size_t site = 0; site < forcing.drag.size(); ++site) {
      if (original_.solid_site(site)) {
        continue;
      }
      if (!std::isfinite(forcing.drag[site]) || forcing.drag[site] < 0.0F) {
        throw std::invalid_argument("flow drag must be finite and non-negative");
      }
      acts = acts || forcing.drag[site] > 0.0F;
    }
    for (std::size_t site = 0; site < forcing.source.size() && !acts; ++site) {
      const auto& source = forcing.source[site];
      acts = !original_.solid_site(site) &&
             (source[0] != 0.0F || source[1] != 0.0F || source[2] != 0.0F);
    }
    return acts;
  }
  // The site of the system's grid that stands for a site of the original.
  [[nodiscard]] std::size_t system_site(std::size_t site) const noexcept {
    return grid_.shape.z == original_.shape.z ? site : site / original_.shape.z;
  }

  const SignalGridSpec& original_;
  FlowGridLayout original_layout_;
  SignalGridSpec grid_;
  FlowGridLayout reduced_layout_;
  std::vector<float> mobility_;
  std::vector<std::array<float, 3>> force_;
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

  // This system with another right-hand side over the active sites: the system
  // that a correction to a solution of this one obeys, whose right-hand side is
  // that solution's residual.
  [[nodiscard]] DepthAveragedFlowSystem corrected(std::span<const double> residual) const {
    auto system = *this;
    std::ranges::transform(residual, system.active_.right_hand_side.begin(),
                           [](double value) { return static_cast<float>(value); });
    return system;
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

// One solved depth-averaged pressure system: the velocity on every face of
// its grid, the pressure at every site of it, and how the solve went. `lost`
// is how fast each site loses or gains volume, as a share of the rate that the
// tolerance counts against. A backend's own solve leaves it empty, and its
// residual is relative to the right-hand side.
struct DepthSystemSolve {
  std::vector<float> velocity;
  std::vector<double> pressure;
  std::vector<float> lost{};
  std::uint32_t iterations{0};
  float relative_residual{0.0F};
};

// The most corrections of a depth-averaged solve.
inline constexpr std::uint32_t depth_correction_passes = 8;

// Solves a depth-averaged pressure system until the volume its sites lose is at
// most `tolerance`, in the mean over them, of the rate at which the flow that
// `pressure_size` drives along the grid would cross it. That rate belongs to
// the device and not to its grid, so the tolerance means the same on every
// grid. The residual is computed here in binary64, and a solution that loses
// more is corrected. `solve_system(system, tolerance, max_iterations)` solves
// one system on a backend to a residual relative to its right-hand side.
template <typename SolveSystem>
[[nodiscard]] DepthSystemSolve solve_depth_refined(const DepthAveragedFlowSystem& system,
                                                   double tolerance, double pressure_size,
                                                   std::uint32_t max_iterations,
                                                   SolveSystem&& solve_system) {
  const auto& active = system.active();
  const auto length = grid_extents(system.layout()).length;
  const auto rate = pressure_size / (length * length);
  const auto allowed = tolerance * rate * static_cast<double>(active.size());
  const auto least = static_cast<double>(std::numeric_limits<float>::epsilon());
  DepthSystemSolve result =
      solve_system(system, static_cast<float>(std::max(tolerance, least)), max_iterations);
  std::vector<double> solution(active.size());
  std::vector<double> residual(active.size());
  for (std::uint32_t pass = 0;; ++pass) {
    for (std::size_t index = 0; index < solution.size(); ++index) {
      solution[index] = result.pressure[active.sites[index]];
    }
    system.apply(solution, residual);
    double lost = 0.0;
    for (std::size_t index = 0; index < residual.size(); ++index) {
      residual[index] = static_cast<double>(active.right_hand_side[index]) - residual[index];
      lost += std::abs(residual[index]);
    }
    if (!std::isfinite(lost)) {
      throw std::runtime_error("depth-averaged flow produced a non-finite residual");
    }
    if (lost <= allowed) {
      result.relative_residual =
          lost == 0.0 ? 0.0F : static_cast<float>(tolerance * (lost / allowed));
      break;
    }
    if (pass == depth_correction_passes) {
      throw std::runtime_error("depth-averaged flow did not converge: its sites lose " +
                               std::to_string(lost / allowed) + " times what is allowed");
    }
    const auto share = std::max(correction_margin * (allowed / lost), least);
    const DepthSystemSolve correction =
        solve_system(system.corrected(residual), static_cast<float>(share), max_iterations);
    result.iterations += correction.iterations;
    for (std::size_t site = 0; site < result.pressure.size(); ++site) {
      result.pressure[site] += correction.pressure[site];
    }
    result.velocity = system.velocity(result.pressure);
  }
  result.lost.assign(system.layout().site_count(), 0.0F);
  for (std::size_t index = 0; index < residual.size() && rate > 0.0; ++index) {
    result.lost[active.sites[index]] = static_cast<float>(std::abs(residual[index]) / rate);
  }
  return result;
}

// A shallow flow driven through ports: its pressure system, the ports on the
// grid of the system, and the faces each port carries flow through.
class ShallowPortFlow {
 public:
  ShallowPortFlow(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                  const FlowDrag& forcing = {})
      : ports_(ports.begin(), ports.end()), reduction_(checked(spec, ports), forcing) {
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

  // The combined field over the original grid.
  // `solve_system(system, tolerance, pressure_size)` solves one pressure system
  // and returns its DepthSystemSolve.
  template <typename SolveSystem>
  [[nodiscard]] PortFlowSolution solve(float viscosity, double tolerance,
                                       SolveSystem&& solve_system, bool keep_basis = false) const {
    // What the cells drive with every port held at zero pressure.
    const auto solve_cells = [&](double asked) -> std::optional<PortFlowSolve> {
      if (reduction_.force().empty()) {
        return std::nullopt;
      }
      const std::vector<float> at_rest(ports_.size(), 0.0F);
      const auto boundary =
          port_flow_boundary(reduction_.reduced_layout(), reduced_ports_, at_rest);
      auto velocity = reduction_.body_velocity(reduction_.force(), boundary);
      const DepthAveragedFlowSystem forced(reduction_.grid(), reduction_.mobility(), boundary,
                                           velocity);
      const auto size = driving_pressure_size(reduction_.reduced_layout(), {}, reduction_.force());
      const DepthSystemSolve correction = solve_system(forced, asked, size);
      for (std::size_t face = 0; face < velocity.size(); ++face) {
        velocity[face] += correction.velocity[face];
      }
      return PortFlowSolve{.velocity = reduction_.lift(std::move(velocity)),
                           .pressure = reduction_.lift_sites<double>(correction.pressure),
                           .lost = reduction_.lift_sites<float>(correction.lost),
                           .pressure_size = size};
    };
    return superpose_port_flows(
        ports_, faces_, reduction_.pressure_scale(viscosity), tolerance, reduction_.fluid_sites(),
        [&](std::span<const float> pressures, double asked) {
          const DepthAveragedFlowSystem system(
              reduction_.grid(), reduction_.mobility(),
              port_flow_boundary(reduction_.reduced_layout(), reduced_ports_, pressures));
          const auto size = driving_pressure_size(reduction_.reduced_layout(), pressures, {});
          DepthSystemSolve solved = solve_system(system, asked, size);
          return PortFlowSolve{.velocity = reduction_.lift(std::move(solved.velocity)),
                               .pressure = reduction_.lift_sites<double>(solved.pressure),
                               .lost = reduction_.lift_sites<float>(solved.lost),
                               .pressure_size = size};
        },
        solve_cells, keep_basis);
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
    const ShallowFlowReduction reduction(spec);
    const auto reduced_ports = reduction.reduced_ports(ports);
    const DepthAveragedFlowSystem system(
        reduction.grid(), reduction.mobility(),
        port_flow_boundary(reduction.reduced_layout(), reduced_ports, pressures));
    return reduction.lift_sites<double>(solve_depth_averaged_pressure(system, 1.0e-6F, 50'000));
  } catch (const std::invalid_argument&) {
    return {};
  }
}

}  // namespace microsimulator::detail

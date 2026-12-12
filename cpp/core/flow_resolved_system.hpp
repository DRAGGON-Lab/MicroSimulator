#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "core/flow_depth_system.hpp"
#include "core/flow_grid.hpp"
#include "core/parallel.hpp"
#include "microsimulator/flow.hpp"

namespace microsimulator::detail {

// The nearest a wall is taken to stand to a face's center, and the farthest a
// face reaches for one, in spacings.
inline constexpr double wall_reach_floor = 0.1;
inline constexpr double wall_reach_limit = 1.5;

// The momentum operator of the resolved block system at every face: on a face
// that carries flow, its drag times its velocity less the centered second
// difference along each axis more than one site deep, and zero on any other
// face. Along the face's own axis the difference reads the next face, or the
// face itself at the end of the grid; across it, the next face where that
// face exists, and otherwise the opposite of the face's own value, which holds
// a wall's zero half a spacing away.
inline void apply_resolved_momentum(const FlowGridLayout& layout,
                                    std::span<const std::uint8_t> active,
                                    std::span<const std::uint8_t> exists,
                                    std::span<const float> face_drag, std::span<const double> input,
                                    std::vector<double>& output) {
  const auto faces = layout.total_face_count();
  if (input.size() != faces || active.size() != faces || exists.size() != faces ||
      face_drag.size() != faces) {
    throw std::invalid_argument("resolved-flow face vector has the wrong size");
  }
  output.assign(input.size(), 0.0);
  parallel_for(input.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t index = begin; index < end; ++index) {
      if (active[index] == 0) {
        continue;
      }
      const auto component = layout.face_coordinates(index).first;
      auto result = static_cast<double>(face_drag[index]) * input[index];
      for (std::size_t axis = 0; axis < 3; ++axis) {
        if (layout.dimensions()[axis] == 1) {
          continue;
        }
        const auto inverse_square =
            1.0 / (static_cast<double>(layout.spacing()[axis]) * layout.spacing()[axis]);
        for (const auto offset : {-1, 1}) {
          const auto neighbor_index = layout.neighbor_face(index, axis, offset);
          auto neighbor = 0.0;
          if (axis == component) {
            neighbor = neighbor_index.has_value() ? input[*neighbor_index] : input[index];
          } else if (neighbor_index.has_value() && exists[*neighbor_index] != 0) {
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

// The pressure gradient of the resolved block system at every face: on a face
// that carries flow, the pressure of the site above it less that of the site
// below it along its own axis, over that axis's spacing, where a side that is
// solid or beyond the grid reads zero; zero on any other face.
[[nodiscard]] inline std::vector<double> resolved_gradient(const FlowGridLayout& layout,
                                                           std::span<const std::uint8_t> fluid,
                                                           std::span<const std::uint8_t> active,
                                                           std::span<const double> pressure) {
  if (pressure.size() != layout.site_count()) {
    throw std::invalid_argument("resolved-flow pressure vector has the wrong size");
  }
  if (fluid.size() != layout.site_count() || active.size() != layout.total_face_count()) {
    throw std::invalid_argument("resolved-flow mask has the wrong size");
  }
  std::vector<double> result(layout.total_face_count(), 0.0);
  parallel_for(result.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t index = begin; index < end; ++index) {
      if (active[index] == 0) {
        continue;
      }
      const auto [component, face] = layout.face_coordinates(index);
      const auto lower = layout.adjacent_site(component, face, -1);
      const auto upper = layout.adjacent_site(component, face, 1);
      const auto lower_value = lower.has_value() && fluid[*lower] != 0 ? pressure[*lower] : 0.0;
      const auto upper_value = upper.has_value() && fluid[*upper] != 0 ? pressure[*upper] : 0.0;
      result[index] = (upper_value - lower_value) / layout.spacing()[component];
    }
  });
  return result;
}

// The divergence of the resolved block system at every site: at a fluid site,
// the sum over the axes of the difference of what the site's upper and lower
// faces carry, over the spacing, and zero at a solid site. A face carries its
// value times its weight where `weighted` holds, and its value alone
// otherwise.
inline void apply_resolved_divergence(const FlowGridLayout& layout,
                                      std::span<const std::uint8_t> fluid,
                                      std::span<const float> flux_weight, bool weighted,
                                      std::span<const double> velocity,
                                      std::vector<double>& output) {
  if (velocity.size() != layout.total_face_count()) {
    throw std::invalid_argument("resolved-flow velocity vector has the wrong size");
  }
  output.assign(layout.site_count(), 0.0);
  parallel_for(output.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t site = begin; site < end; ++site) {
      if (fluid[site] == 0) {
        continue;
      }
      const auto coordinates = layout.site_coordinates(site);
      for (std::size_t component = 0; component < 3; ++component) {
        auto upper = coordinates;
        ++upper[component];
        const auto upper_face = layout.face_index(component, upper[0], upper[1], upper[2]);
        const auto lower_face =
            layout.face_index(component, coordinates[0], coordinates[1], coordinates[2]);
        const auto upper_weight = weighted ? static_cast<double>(flux_weight[upper_face]) : 1.0;
        const auto lower_weight = weighted ? static_cast<double>(flux_weight[lower_face]) : 1.0;
        output[site] +=
            ((upper_weight * velocity[upper_face]) - (lower_weight * velocity[lower_face])) /
            layout.spacing()[component];
      }
    }
  });
}

// What the velocity of `component` carries of itself through the side that
// the control volume of its face at `at` shares with that of the next face
// along `axis`.
[[nodiscard]] inline double resolved_momentum_flux(const FlowGridLayout& layout,
                                                   std::span<const std::uint8_t> exists,
                                                   std::span<const double> velocity,
                                                   std::size_t component,
                                                   const std::array<std::uint32_t, 3>& at,
                                                   std::size_t axis) {
  auto next = at;
  ++next[axis];
  const auto here = layout.face_index(component, at[0], at[1], at[2]);
  const auto there = layout.face_index(component, next[0], next[1], next[2]);
  const auto dimensions = layout.face_dimensions(component);
  double carrier = 0.0;
  if (axis == component) {
    carrier = 0.5 * (velocity[here] + velocity[there]);
  } else {
    // A wall lies between two faces unless fluid touches both.
    if (exists[here] == 0 || exists[there] == 0) {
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
      } else if (at[component] >= layout.dimensions()[component]) {
        continue;
      }
      ++site[axis];
      sum += velocity[layout.face_index(axis, site[0], site[1], site[2])];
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
    const auto index = layout.face_index(component, beyond[0], beyond[1], beyond[2]);
    if (axis == component || exists[index] != 0) {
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

// The divergence of the flux of momentum, div(u u), at every face that
// carries flow. Each face's velocity is carried through the sides of its own
// control volume, which is the grid's shifted half a site along the face's
// axis. A side takes its value from the upwind face with the van Leer
// increment that transport takes. A wall beside a face carries nothing, and
// an open exterior face carries its own velocity out or in.
inline void apply_resolved_convection(const FlowGridLayout& layout,
                                      std::span<const std::uint8_t> active,
                                      std::span<const std::uint8_t> exists,
                                      std::span<const double> velocity,
                                      std::vector<double>& output) {
  const auto faces = layout.total_face_count();
  if (velocity.size() != faces || active.size() != faces || exists.size() != faces) {
    throw std::invalid_argument("resolved-flow face vector has the wrong size");
  }
  output.assign(velocity.size(), 0.0);
  parallel_for(velocity.size(), flow_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t index = begin; index < end; ++index) {
      if (active[index] == 0) {
        continue;
      }
      const auto [component, at] = layout.face_coordinates(index);
      const auto dimensions = layout.face_dimensions(component);
      double result = 0.0;
      for (std::size_t axis = 0; axis < 3; ++axis) {
        if (layout.dimensions()[axis] == 1) {
          continue;
        }
        const auto through_end = axis == component ? velocity[index] * velocity[index] : 0.0;
        auto below = at;
        const auto upper =
            at[axis] + 1 < dimensions[axis]
                ? resolved_momentum_flux(layout, exists, velocity, component, at, axis)
                : through_end;
        const auto lower = at[axis] > 0
                               ? resolved_momentum_flux(layout, exists, velocity, component,
                                                        (--below[axis], below), axis)
                               : through_end;
        result += (upper - lower) / static_cast<double>(layout.spacing()[axis]);
      }
      output[index] = result;
    }
  });
}

// The operator of the resolved block system on a vector that holds the
// velocity of every face and then the pressure of every site: the momentum
// operator of the velocity plus the gradient of the pressure at each face, and
// the scale of the continuity rows times the weighted divergence of the
// velocity at each site.
inline void apply_resolved_block_operator(
    const FlowGridLayout& layout, std::span<const std::uint8_t> active,
    std::span<const std::uint8_t> exists, std::span<const float> face_drag,
    std::span<const std::uint8_t> fluid, std::span<const float> weight, double continuity_scale,
    std::span<const double> input, std::vector<double>& output) {
  const auto nu = layout.total_face_count();
  const auto np = layout.site_count();
  if (input.size() != nu + np) {
    throw std::invalid_argument("resolved-flow block vector has the wrong size");
  }
  const auto u = input.first(nu);
  const auto p = input.subspan(nu);
  std::vector<double> momentum;
  apply_resolved_momentum(layout, active, exists, face_drag, u, momentum);
  const auto gradient = resolved_gradient(layout, fluid, active, p);
  std::vector<double> divergence;
  apply_resolved_divergence(layout, fluid, weight, true, u, divergence);
  output.resize(nu + np);
  parallel_for(nu, flow_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t i = begin; i < end; ++i) {
      output[i] = momentum[i] + gradient[i];
    }
  });
  parallel_for(np, flow_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t i = begin; i < end; ++i) {
      output[nu + i] = continuity_scale * divergence[i];
    }
  });
}

// The forcing of the resolved block system at every face: on a face that
// carries flow, the negative gradient of the known pressure, plus the mean
// force of the cells at its fluid sites where cells push; zero on any other
// face. The system's pressure gradient takes a missing side as zero, so the
// forcing is what remains: the gradient of the known pressure, with the
// boundary's pressure standing on the missing side of an exterior face. An
// empty known pressure is zero, and empty `source` pushes nothing.
[[nodiscard]] inline std::vector<float> resolved_force(
    const FlowGridLayout& layout, std::span<const std::uint8_t> fluid,
    std::span<const std::uint8_t> active, std::span<const float> boundary_pressure,
    std::span<const double> known_pressure, std::span<const std::array<float, 3>> source) {
  const auto faces = layout.total_face_count();
  if (fluid.size() != layout.site_count() || active.size() != faces ||
      boundary_pressure.size() != faces) {
    throw std::invalid_argument("resolved-flow forcing input has the wrong size");
  }
  std::vector<float> force(faces, 0.0F);
  for (std::size_t index = 0; index < faces; ++index) {
    if (active[index] == 0) {
      continue;
    }
    const auto [component, face] = layout.face_coordinates(index);
    const auto lower = layout.adjacent_site(component, face, -1);
    const auto upper = layout.adjacent_site(component, face, 1);
    const auto known = [&](const std::optional<std::size_t>& site) {
      if (!site.has_value()) {
        return static_cast<double>(boundary_pressure[index]);
      }
      return known_pressure.empty() ? 0.0 : known_pressure[*site];
    };
    force[index] = static_cast<float>(-(known(upper) - known(lower)) /
                                      static_cast<double>(layout.spacing()[component]));
    // The force of the cells beside a face is the mean of that at its fluid
    // sites, as its drag is.
    if (!source.empty()) {
      const auto lower_fluid = lower.has_value() && fluid[*lower] != 0;
      const auto upper_fluid = upper.has_value() && fluid[*upper] != 0;
      float pushed = 0.0F;
      float count = 0.0F;
      if (lower_fluid) {
        pushed += source[*lower][component];
        count += 1.0F;
      }
      if (upper_fluid) {
        pushed += source[*upper][component];
        count += 1.0F;
      }
      force[index] += pushed / count;
    }
  }
  return force;
}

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
      flux_weight_[index] = static_cast<float>(walls.flux_weight(index));
    }
    force_ =
        resolved_force(layout_, fluid_, active_, boundary.pressure, known_pressure, cells.source);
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
    apply_resolved_momentum(layout_, active_, exists_, face_drag_, input, output);
  }

  [[nodiscard]] std::vector<double> gradient(std::span<const double> pressure) const {
    return resolved_gradient(layout_, fluid_, active_, pressure);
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
    std::vector<double> result;
    apply_resolved_divergence(layout_, fluid_, flux_weight_, weighted, velocity, result);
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
  // carries flow, as `apply_resolved_convection` computes it.
  void convection(std::span<const double> velocity, std::vector<double>& output) const {
    apply_resolved_convection(layout_, active_, exists_, velocity, output);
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

  [[nodiscard]] static const SignalGridSpec& checked(const SignalGridSpec& spec, FlowAxis axis) {
    validate_flow_grid(spec, axis);
    return spec;
  }
};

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

// The length of the next fluid step of an inertial advance over `duration`,
// with `remaining` of it left. A fluid with density takes `time_step` where it
// is positive, and otherwise halves the duration until the fastest fluid,
// whose speed `fastest()` gives, moves at most `courant` times `spacing` in a
// step. A step that overshoots the rest by more than rounding is cut to it. A
// fluid without density takes the whole duration.
template <typename Fastest>
[[nodiscard]] double inertial_step_length(double density, float time_step, float courant,
                                          double spacing, Fastest&& fastest, double duration,
                                          double remaining) {
  auto step = duration;
  if (density > 0.0) {
    if (time_step > 0.0F) {
      step = static_cast<double>(time_step);
    } else {
      const auto speed = fastest();
      const auto limit = speed > 0.0 ? static_cast<double>(courant) * spacing / speed : duration;
      while (step > limit) {
        step *= 0.5;
      }
    }
    // A step that overshoots the rest by more than rounding is cut to it.
    if (step > remaining * (1.0 + 1.0e-5)) {
      step = remaining;
    }
  }
  return step;
}

// The time difference of a fluid step: whether it differences over two steps,
// which a fluid with density does when the step before it had the same length
// to within one part in 10^4, the inertia rho / (mu dt) of the step, and the
// inertia it adds to the momentum operator, that rate times 3/2 over two steps
// and 1 over one.
struct InertialWeight {
  bool second_order{false};
  double rate{0.0};
  double inertia{0.0};
};

[[nodiscard]] inline InertialWeight inertial_weight(double density, double viscosity, double step,
                                                    bool has_previous, double previous_step) {
  const auto second_order =
      density > 0.0 && has_previous && std::abs(previous_step - step) <= 1.0e-4 * step;
  const auto rate = density / (viscosity * step);
  const auto inertia = density > 0.0 ? (second_order ? 1.5 : 1.0) * rate : 0.0;
  return {.second_order = second_order, .rate = rate, .inertia = inertia};
}

// What a fluid step inherits at every face: the inertia of the velocities
// before it, `moving` one step back and `moved_before` two, and the momentum
// flux they carry, `carried` and `previous_carried`. Over two steps the
// velocities enter the backward difference and the flux is extrapolated to
// the new time; over one, each is that of the step before.
inline void inertial_inherited(double density, double viscosity, const InertialWeight& weight,
                               std::span<const float> moving, std::span<const float> moved_before,
                               std::span<const float> carried,
                               std::span<const float> previous_carried,
                               std::span<double> inherited) {
  const auto rate = weight.rate;
  const auto ratio = density / viscosity;
  for (std::size_t face = 0; face < inherited.size(); ++face) {
    if (weight.second_order) {
      inherited[face] =
          rate * (2.0 * moving[face] - 0.5 * moved_before[face]) -
          ratio * (2.0 * carried[face] - (previous_carried.empty() ? 0.0 : previous_carried[face]));
    } else {
      inherited[face] = rate * moving[face] - ratio * carried[face];
    }
  }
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
    const auto step = inertial_step_length(density, parameters.time_step, parameters.courant,
                                           spacing, fastest, duration, remaining);
    const auto weight = inertial_weight(density, viscosity, step, !previous.empty(), previous_step);
    const auto second_order = weight.second_order;
    const auto inertia = weight.inertia;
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
      inertial_inherited(density, viscosity, weight, moving, moved_before, carried,
                         previous_carried, inherited);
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

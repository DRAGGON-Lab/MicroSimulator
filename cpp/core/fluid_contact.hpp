#pragma once

#include <span>
#include <vector>

#include "microsimulator/constraints.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

// The share of a tent's radius that a cell's center may lie deep in a wall
// before the tent has lost all touch with the fluid. The tent through which a
// cell exchanges signals reaches 5/2 of its radius, so there it is one radius.
inline constexpr float tent_fade = 0.4F;

// How deep a point lies in the walls that block signals, which are the boxes and
// cylinders of a simulation whose grid has obstacles: its distance from the
// nearest point of the lattice's box that is outside them all, and at most
// `limit`. Walls that overlap or share a face are one body.
[[nodiscard]] float depth_in_walls(const SignalGridSpec& spec, const ConstraintSet& constraints,
                                   Vec3 center, float limit);

// How much room walls of every kind leave a sphere centered at `center`: one
// where it overlaps none of them, falling with the distance of its center from
// the nearest surface to zero for a center that has reached one.
[[nodiscard]] float room_between_walls(const ConstraintSet& constraints, Vec3 center,
                                       float radius) noexcept;

// How much a cell centered at `center` is in touch with the fluid of a grid:
// one outside the walls that block signals, and falling in a straight line to
// zero where the center lies `reach` deep in them.
[[nodiscard]] float fluid_share(const SignalGridSpec& spec, const ConstraintSet& constraints,
                                Vec3 center, float reach);

// Each cell's touch with the fluid of a grid, by slot. A cell reads and feeds
// the grid about its center where its tent reaches a fluid site, and about the
// nearest fluid site otherwise. One that finds none within its radius and a spacing
// has no touch. Throws where a center lies outside the lattice.
[[nodiscard]] std::vector<FluidContact> fluid_contacts(const SignalGridSpec& spec,
                                                       const ConstraintSet& constraints,
                                                       const WorldState& state);

}  // namespace microsimulator::detail

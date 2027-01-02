#pragma once

#include <span>

#include "microsimulator/constraints.hpp"
#include "microsimulator/contact_dynamics.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {
class MatrixState;

// Lets the world's link groups go and binds new ones over a step of length
// `dt` that began at `time`. `touching` holds the contacts of cells with
// walls within the adhesion's reach, at the geometry the step left.
//
// A group pulled as hard as its links can carry lets go of them all. Each
// other link lets go with the probability its rate gives it over the step,
// at the force the group's tension puts on each of its links. Each free site
// of a pole within reach of a wall binds with the probability of the binding
// rate, which is full at touch and falls in a line to zero at the reach. A group holds the end of
// the cell's centerline at the mean of where that end was as each of its links bound, so that a
// link binds at rest and adds no force.
void advance_links(WorldState& state, const ExternalContactGraph& touching,
                   const Adhesion& adhesion, float dt, double time,
                   const MatrixState* matrix = nullptr, const SignalGridSpec* grid = nullptr,
                   std::span<const Adhesion> materials = {});

// The most that a joint carries: the less of what the types of its two cells
// state.
[[nodiscard]] float joint_strength(const WorldState& state, const Joint& joint,
                                   const ContactDynamicsParameters& parameters);

// Records what each joint carried over a step, where `tensions` is not empty,
// and lets go of the joints that carried more than their strength.
void release_joints(WorldState& state, const ContactDynamicsParameters& parameters,
                    std::span<const float> tensions);

}  // namespace microsimulator::detail

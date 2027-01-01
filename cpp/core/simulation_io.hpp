#pragma once

#include <optional>

#include "core/simulation.hpp"
#include "microsimulator/channels.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/scene.hpp"

// Scene frames of the simulation beneath a model, for the engine's own use and
// its tests. Programs capture a Model.

namespace microsimulator {
namespace detail {
class MatrixState;
}

// Captures a validated frame from the current simulation state. Throws
// ChannelMetadataError when the labels do not match the simulation's channels.
// The staggered velocity field of the same instant may be captured with it.
[[nodiscard]] SceneFrame capture_scene(const Simulation& simulation,
                                       const ChannelMetadata& channel_metadata = {},
                                       std::optional<SignalGridVelocityField>* velocity = nullptr,
                                       const detail::MatrixState* matrix = nullptr);

// A validated frame as a scene document holds it, except that its signal grid
// leaves out `levels`.
[[nodiscard]] JsonValue scene_without_levels(const SceneFrame& frame);

}  // namespace microsimulator

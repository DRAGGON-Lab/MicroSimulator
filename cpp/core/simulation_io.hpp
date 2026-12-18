#pragma once

#include <filesystem>
#include <optional>

#include "core/simulation.hpp"
#include "microsimulator/channels.hpp"
#include "microsimulator/checkpoint_file.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/scene.hpp"

// Checkpoints and scene frames of the simulation beneath a model, for the
// engine's own use and its tests. Programs save, load, and capture a Model.

namespace microsimulator {

// A checkpoint's simulation, continued on a backend, with what the file holds
// beside it.
struct RestoredCheckpoint {
  Simulation simulation;
  JsonValue controller;
  JsonValue provenance;
  // The backend that wrote the checkpoint.
  BackendInfo source_backend;
  ChannelMetadata channel_metadata;
};

// Reads a checkpoint and continues its simulation on the given backend.
[[nodiscard]] RestoredCheckpoint restore_checkpoint(const std::filesystem::path& path,
                                                    Backend backend = {});

// Reads the checkpoint of a bare simulation and continues it on the given
// backend. Throws CheckpointError for a checkpoint that holds a controller or
// channel labels, which a simulation alone would lose.
[[nodiscard]] Simulation load_simulation(const std::filesystem::path& path, Backend backend = {});

// Atomically writes a simulation's checkpoint, with a controller, provenance,
// and channel labels to hold beside it.
void save_simulation(const Simulation& simulation, const std::filesystem::path& path,
                     const JsonValue& provenance = JsonValue::object({}),
                     const JsonValue& controller = JsonValue(),
                     const ChannelMetadata& channel_metadata = {});

// Captures a validated frame from the current simulation state. Throws
// ChannelMetadataError when the labels do not match the simulation's channels.
// The staggered velocity field of the same instant may be captured with it.
[[nodiscard]] SceneFrame capture_scene(const Simulation& simulation,
                                       const ChannelMetadata& channel_metadata = {},
                                       std::optional<SignalGridVelocityField>* velocity = nullptr);

// A validated frame as a scene document holds it, except that its signal grid
// leaves out `levels`.
[[nodiscard]] JsonValue scene_without_levels(const SceneFrame& frame);

}  // namespace microsimulator

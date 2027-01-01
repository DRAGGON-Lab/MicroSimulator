#pragma once

#include "core/simulation.hpp"
#include "microsimulator/channels.hpp"
#include "microsimulator/checkpoint_file.hpp"
#include "microsimulator/model.hpp"

namespace microsimulator::detail {
class MatrixState;

// The simulation beneath a model, for the engine's own use, its language
// bindings, and its tests. Programs reach a model only through Model.
struct ModelAccess {
  [[nodiscard]] static Simulation& simulation(Model& model) noexcept;
  [[nodiscard]] static const Simulation& simulation(const Model& model) noexcept;
  [[nodiscard]] static const MatrixState& matrix(const Model& model) noexcept;
  // The names a definition declares, without building its model.
  [[nodiscard]] static SymbolTable symbols(ModelDefinition definition);
};

// The model's species and signal names, as the labels of its channels.
[[nodiscard]] ChannelMetadata channel_metadata(const Model& model);

// The run a checkpoint's model is one of. Throws CheckpointError for a
// document that holds none.
[[nodiscard]] RunDefinition checkpoint_run(const CheckpointDocument& document);

// The labels of a checkpoint's channels, from the definition of its model.
[[nodiscard]] ChannelMetadata channel_metadata(const CheckpointDocument& document);

}  // namespace microsimulator::detail

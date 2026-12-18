#pragma once

#include "core/simulation.hpp"
#include "microsimulator/channels.hpp"
#include "microsimulator/model.hpp"

namespace microsimulator::detail {

// The simulation beneath a model, for the engine's own use, its language
// bindings, and its tests. Programs reach a model only through Model.
struct ModelAccess {
  [[nodiscard]] static Simulation& simulation(Model& model) noexcept;
  [[nodiscard]] static const Simulation& simulation(const Model& model) noexcept;
};

// The model's species and signal names, as the labels of its channels.
[[nodiscard]] ChannelMetadata channel_metadata(const Model& model);

}  // namespace microsimulator::detail

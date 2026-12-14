#pragma once

#include <cuda_runtime.h>

#include <array>
#include <memory>
#include <vector>

#include "microsimulator/constraints.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/deposition.hpp"
#include "microsimulator/mechanics.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::cuda {
class CellKernelState {
 public:
  struct Impl;
  CellKernelState();
  ~CellKernelState();
  Impl& impl() noexcept {
    return *impl_;
  }

 private:
  std::unique_ptr<Impl> impl_;
};

// Contact buffers are owned by the same stream as the deposition workspace.
struct EnvironmentBuffers {
  const float *x_faces, *y_faces, *z_faces;
  float4* velocity;
  float* crowding;
  float hindrance, max_fraction;
  unsigned* error;
  static constexpr unsigned no_support = 1;
  static constexpr unsigned invalid_crowding = 2;
};

// The caller owns channels and must finish reading status before the
// deposition workspace is reused.
struct DepositTarget {
  float* channels;
  const unsigned* status{};
};

[[nodiscard]] BiomassDeposit deposit_biomass(CellKernelState& storage, const SignalGridSpec& spec,
                                             const DepositCells& cells,
                                             const BiomassDepositParameters& parameters,
                                             cudaStream_t stream,
                                             const EnvironmentBuffers* environment = nullptr,
                                             DepositTarget* target = nullptr);

[[nodiscard]] ContactGraph cell_contacts(CellKernelState& storage, const WorldState& state,
                                         const ContactParameters& parameters, cudaStream_t stream);

[[nodiscard]] ExternalContactGraph external_contacts(CellKernelState& storage,
                                                     const WorldState& state,
                                                     const ConstraintSet& constraints,
                                                     const ConstraintContactParameters& parameters,
                                                     bool every_face, cudaStream_t stream);

[[nodiscard]] std::vector<std::array<float, 6>> flow_drift_rates(CellKernelState& storage,
                                                                 const WorldState& state,
                                                                 const SignalGrid& grid, float dt,
                                                                 cudaStream_t stream);

void advance_flow_drift(CellKernelState& storage, WorldState& state, const SignalGrid& grid,
                        float dt, const FlowDriftParameters& parameters, cudaStream_t stream);

}  // namespace microsimulator::cuda

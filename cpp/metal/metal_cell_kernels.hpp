#pragma once

#include <array>
#include <cstdint>
#include <memory>
#include <vector>

#include "core/kernel_probe.hpp"
#include "microsimulator/constraints.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/deposition.hpp"
#include "microsimulator/mechanics.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::metal {

// The per-cell Metal kernels of one device: biomass deposition, cell and
// external contacts, and flow drift.
class CellKernels {
 public:
  explicit CellKernels(std::uint32_t device_index);
  ~CellKernels();

  CellKernels(const CellKernels&) = delete;
  CellKernels& operator=(const CellKernels&) = delete;

  [[nodiscard]] BiomassDeposit deposit(const SignalGridSpec& spec, const DepositCells& cells,
                                       const BiomassDepositParameters& parameters);
  [[nodiscard]] ContactGraph cell_contacts(const WorldState& state,
                                           const ContactParameters& parameters);
  [[nodiscard]] ExternalContactGraph external_contacts(
      const WorldState& state, const ConstraintSet& constraints,
      const ConstraintContactParameters& parameters, bool every_face);
  [[nodiscard]] std::vector<std::array<float, 6>> flow_drift_rates(const WorldState& state,
                                                                   const SignalGrid& grid,
                                                                   float dt);
  void advance_flow_drift(WorldState& state, const SignalGrid& grid, float dt,
                          const FlowDriftParameters& parameters);

  // A drift kernel run by its name on the inputs of `probe`, as the
  // conformance tests hold it to its specification.
  [[nodiscard]] detail::ProbeOutputs probe(const detail::KernelProbe& probe);

 private:
  // The advance kernel run on the inputs of `probe`.
  [[nodiscard]] detail::ProbeOutputs probe_advance(const detail::KernelProbe& probe);

  struct Impl;
  std::unique_ptr<Impl> impl_;
};

}  // namespace microsimulator::metal

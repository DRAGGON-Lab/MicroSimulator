#pragma once

#include "core/kernel_probe.hpp"
#include "microsimulator/backend.hpp"

namespace microsimulator::test {

// Whether `probe_step` runs `kernel`.
[[nodiscard]] bool is_step_probe(const std::string& kernel);

// Runs stages of a simulation step on a backend through the interfaces that
// the simulation itself runs them by, so that one probe serves every backend:
//
//   contact_substep  the rows, limits, resistance, motion, gaps, and end of a
//                    contact dynamics substep, at multipliers that are given
//   contact_substep_by_steps
//                    the same, with the kernels that solve a large system
//   drift_rates      the velocity and turn that a flow gives each cell
//   cell_growth      the growth of cells that nothing touches, on the host
//   reactions        the reactions of cells over a step, from given streams
//   sharing          the molecules each daughter gets, on the host
//   transport_step   a backward Euler step of a signal grid, solved to rounding
//   transport_step_by_sweeps
//                    the same, with the kernels that solve a large system
//   link_binding     the anchor of a group that new links join, on the host
//   dilution         the dilution of a cell that lengthens, on the host
[[nodiscard]] detail::ProbeOutputs probe_step(ComputeBackend& backend,
                                              const detail::KernelProbe& probe);

}  // namespace microsimulator::test

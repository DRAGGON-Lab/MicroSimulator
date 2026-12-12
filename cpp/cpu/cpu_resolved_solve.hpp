#pragma once

#include "core/flow_resolved_system.hpp"

namespace microsimulator::detail {

// Solves one resolved block system on the CPU, to the controls' inner and
// outer tolerances, by flexible GMRES with the block-triangular
// preconditioner. `solve_refined` refines what it returns to the tolerance a
// solve is asked for.
[[nodiscard]] ResolvedSystemSolve solve_resolved_system(const ResolvedFlowSystem& system,
                                                        const ResolvedSolveControls& parameters);

}  // namespace microsimulator::detail

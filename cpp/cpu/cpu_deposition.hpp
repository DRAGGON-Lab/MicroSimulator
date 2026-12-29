#pragma once

#include "core/matrix.hpp"
#include "microsimulator/deposition.hpp"

namespace microsimulator {

[[nodiscard]] std::vector<detail::MatrixStencil> matrix_stencils(
    const SignalGridSpec& spec, std::span<const FluidContact> contacts,
    std::span<const float> radii);

[[nodiscard]] BiomassDeposit deposit_biomass_cpu(const SignalGridSpec& spec,
                                                 const DepositCells& cells,
                                                 const BiomassDepositParameters& parameters);

}  // namespace microsimulator

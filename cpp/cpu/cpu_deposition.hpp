#pragma once

#include "microsimulator/deposition.hpp"

namespace microsimulator {

[[nodiscard]] BiomassDeposit deposit_biomass_cpu(const SignalGridSpec& spec,
                                                 const DepositCells& cells,
                                                 const BiomassDepositParameters& parameters);

}  // namespace microsimulator

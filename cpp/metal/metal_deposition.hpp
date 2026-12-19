#pragma once

#include <array>
#include <cstdint>
#include <memory>
#include <vector>

#include "microsimulator/deposition.hpp"
#include "microsimulator/signals.hpp"

namespace microsimulator::metal {

// The Metal kernels of one device that deposit biomass on a grid.
class Deposition {
 public:
  explicit Deposition(std::uint32_t device_index);
  ~Deposition();

  Deposition(const Deposition&) = delete;
  Deposition& operator=(const Deposition&) = delete;

  [[nodiscard]] BiomassDeposit deposit(const SignalGridSpec& spec, const DepositCells& cells,
                                       const BiomassDepositParameters& parameters);

 private:
  struct Impl;
  std::unique_ptr<Impl> impl_;
};

}  // namespace microsimulator::metal

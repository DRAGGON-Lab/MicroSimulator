#pragma once

#include "microsimulator/signals.hpp"

namespace microsimulator::detail {

// An immutable field may outlive its solver workspace through a grid copy.
// Implicit transport only needs the minimum diagonal and fixed-face velocities.
struct ResidentVelocity {
  virtual ~ResidentVelocity() = default;
  virtual SignalGridVelocityField download(const SignalGridSpec& spec) const = 0;
  std::vector<float> boundaries;
  float least_diagonal{};
};

struct GridAccess {
  // For operations which do not read the velocity vectors.
  static const SignalGridSpec& metadata(const SignalGrid& grid) {
    return grid.spec_;
  }
  static bool flowing(const SignalGrid& grid) {
    return grid.resident_ || grid.spec_.velocity_field.has_value();
  }
  static const ResidentVelocity* resident(const SignalGrid& grid) {
    return grid.resident_.get();
  }
  static void install(SignalGrid& grid, std::shared_ptr<const ResidentVelocity> field);
  static std::vector<double> boundary_amounts(const SignalGrid& grid, std::span<const float> before,
                                              float dt);
};

}  // namespace microsimulator::detail

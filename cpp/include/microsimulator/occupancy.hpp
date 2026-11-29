#pragma once

#include <array>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

#include "microsimulator/types.hpp"

namespace microsimulator {

struct OccupancyCapsule {
  std::array<float, 3> center;
  std::array<float, 3> direction;
  float length;
  float radius;

  [[nodiscard]] bool operator==(const OccupancyCapsule&) const = default;
};

struct OccupancyFace {
  std::uint32_t first;
  std::uint32_t second;
  float conductance;
  float volume_flux{0};

  [[nodiscard]] bool operator==(const OccupancyFace&) const = default;
};

struct OccupancyReservoir {
  std::uint32_t site;
  float concentration;
  float conductance{0};
  float volume_flux{0};

  [[nodiscard]] bool operator==(const OccupancyReservoir&) const = default;
};

struct OccupancyBalance {
  double before{0}, after{0}, source{0}, reaction{0}, boundary{0};

  [[nodiscard]] bool operator==(const OccupancyBalance&) const = default;
  [[nodiscard]] double residual() const noexcept {
    return after - before - source - reaction - boundary;
  }
};

// How the last backward-Euler solve ended.
struct OccupancyReport {
  std::uint32_t iterations{0};
  double relative_residual{0};

  [[nodiscard]] bool operator==(const OccupancyReport&) const = default;
};

// Throws std::invalid_argument for a capsule whose geometry is not finite, or
// that has a negative length, a radius that is not positive, or no direction.
void validate(const OccupancyCapsule& capsule);

struct OccupancyStep {
  std::vector<float> amount;
  OccupancyBalance balance;
  std::uint32_t iterations{0};
  double relative_residual{0};
};

namespace detail {
class OccupancyDevice;
}

// Standalone native counterpart of ADR 0025's reference. This object does not
// change Simulation, controller staging, flow interpretation, or checkpoints.
// Every operation returns a candidate; caller-owned inputs are never modified.
class OccupancySolver {
 public:
  explicit OccupancySolver(BackendKind backend, std::uint32_t device_index = 0,
                           float epsilon_cutoff = 1e-8F);
  ~OccupancySolver();

  [[nodiscard]] BackendKind backend() const noexcept {
    return backend_;
  }
  [[nodiscard]] std::uint32_t device_index() const noexcept {
    return device_index_;
  }
  [[nodiscard]] float epsilon_cutoff() const noexcept {
    return cutoff_;
  }
  // The report of the last backward-Euler solve that returned a candidate.
  [[nodiscard]] const std::optional<OccupancyReport>& last_report() const noexcept {
    return last_report_;
  }

  OccupancySolver(const OccupancySolver&) = delete;
  OccupancySolver& operator=(const OccupancySolver&) = delete;

  [[nodiscard]] std::vector<float> geometric_porosity(
      const std::vector<std::array<float, 3>>& centers, std::array<float, 3> spacing,
      const std::vector<OccupancyCapsule>& cells, std::uint32_t subdivisions = 8,
      const std::vector<std::uint32_t>& walls = {});
  [[nodiscard]] std::vector<float> accessible_volumes(const std::vector<float>& porosity,
                                                      float voxel_volume);
  [[nodiscard]] std::vector<float> concentration(const std::vector<float>& amount,
                                                 const std::vector<float>& volume);
  [[nodiscard]] OccupancyFace porosity_face(std::uint32_t first, std::uint32_t second,
                                            float epsilon_first, float epsilon_second,
                                            float diffusion, float area, float distance,
                                            float intrinsic_velocity = 0);
  [[nodiscard]] std::vector<float> remap_amounts(
      const std::vector<float>& amount, const std::vector<float>& old_volume,
      const std::vector<float>& new_volume,
      const std::vector<std::pair<std::uint32_t, std::uint32_t>>& neighbors);
  [[nodiscard]] std::vector<float> exchange_weights(const std::vector<float>& kernel,
                                                    const std::vector<float>& volume);
  [[nodiscard]] OccupancyStep backward_euler(
      const std::vector<float>& amount, const std::vector<float>& volume,
      const std::vector<OccupancyFace>& faces, float dt, const std::vector<float>& source = {},
      const std::vector<float>& loss = {}, const std::vector<OccupancyReservoir>& reservoirs = {},
      std::uint32_t max_iterations = 20000, float relative_tolerance = 1e-7F);

 private:
  std::unique_ptr<detail::OccupancyDevice> device_;
  BackendKind backend_;
  std::uint32_t device_index_;
  float cutoff_;
  std::optional<OccupancyReport> last_report_;
};

}  // namespace microsimulator

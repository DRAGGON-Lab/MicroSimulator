#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

#include "core/contact_step_device.hpp"
#include "microsimulator/constraints.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

// The contacts between cells within the activation margin.
[[nodiscard]] ContactGraph find_cell_contacts(ContactStepDevice& device, const WorldState& state,
                                              const ContactParameters& parameters = {});
// One contact per wall a cell end is near; a box or cylinder container
// counts as its nearest face.
[[nodiscard]] ExternalContactGraph find_external_contacts(
    ContactStepDevice& device, const WorldState& state, const ConstraintSet& constraints,
    const ConstraintContactParameters& parameters = {});

// The stages that find contacts on a backend's device, with the room their
// records take. A dynamics step and a query of a state's contacts both run
// them.
class ContactDetection {
 public:
  using Status = std::array<std::uint32_t, MS_STEP_WORDS>;

  ContactDetection(ContactStepDevice& device, std::uint32_t cell_count, std::uint32_t bucket_count,
                   std::uint32_t constraint_count);

  // Uploads the cells, and leaves status clear.
  void load_cells(const std::vector<device::float4>& centers,
                  const std::vector<device::float4>& axes, const std::vector<CellId>& ids);
  void find_cells(const device::ContactStepParams& p, std::uint32_t stage);
  void find_walls(const device::ContactStepParams& p, std::uint32_t stage);
  // Makes room for what a detection that overflowed found.
  void grow(const Status& words);
  [[nodiscard]] Status read_status();

  [[nodiscard]] std::uint32_t touch_capacity() const noexcept {
    return 2 * candidate_capacity + wall_capacity;
  }

  void run(StepKernel kernel, std::uint32_t count, const device::ContactStepParams& p);
  void scan(device::ContactStepParams p, std::uint32_t kind, std::uint32_t stage);
  [[nodiscard]] device::ContactStepParams with_capacities(device::ContactStepParams p) const;

  template <typename T>
  void upload(StepBuffer buffer, const std::vector<T>& values) {
    upload_bytes(buffer, values.data(), values.size() * sizeof(T));
  }
  void upload_bytes(StepBuffer buffer, const void* data, std::size_t bytes, std::size_t offset = 0);

  template <typename T>
  void reserve(StepBuffer buffer, std::size_t count, bool preserve = false) {
    device->reserve(buffer, (count == 0 ? 1 : count) * sizeof(T), preserve);
  }

  template <typename T>
  [[nodiscard]] std::vector<T> download(StepBuffer buffer, std::size_t count) {
    std::vector<T> values(count);
    if (count != 0) {
      device->download(buffer, values.data(), count * sizeof(T));
    }
    return values;
  }

  ContactStepDevice* device;
  device::ContactStepParams params{};
  std::uint32_t candidate_capacity{0};
  std::uint32_t wall_capacity{0};
  std::uint32_t row_capacity{0};

 private:
  void reserve_records();
};

// At least `needed`, with room to spare.
[[nodiscard]] std::uint32_t grown(std::uint32_t needed);

}  // namespace microsimulator::detail

#pragma once

#include <algorithm>
#include <cstdint>
#include <limits>
#include <span>
#include <vector>

#include "core/device_types.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

// The contact witnesses of almost parallel rods can be farther apart than
// the nearest points. Include them both, then test the pair's actual gap.
[[nodiscard]] inline ContactParameters capture_margin(CellGeometryView geometry, float reach) {
  const float longest = geometry.size() ? std::ranges::max(geometry.lengths) : 0.0F;
  return {.activation_margin = std::max(std::numeric_limits<float>::epsilon(),
                                        reach + contact_parallel_sine_threshold * longest)};
}

// Detection orders the one or two witnesses of a pair consecutively.
[[nodiscard]] inline std::span<const CellContact> take_pair(
    std::span<const CellContact>& contacts) {
  const bool two = contacts.size() > 1 && contacts[0].first_id == contacts[1].first_id &&
                   contacts[0].second_id == contacts[1].second_id;
  const auto pair = contacts.first(two ? 2 : 1);
  contacts = contacts.subspan(pair.size());
  return pair;
}

// The number of cells, and of the buckets a detection hashes them into.
struct CellContactPlan {
  std::uint32_t cell_count{0};
  std::uint32_t bucket_count{0};
};

[[nodiscard]] CellContactPlan plan_cell_contacts(const WorldState& state);

// Each cell's center with its length in w, and its axis with its radius in w,
// by slot. There is at least one element.
struct DeviceCells {
  std::vector<device::float4> centers;
  std::vector<device::float4> axes;
};

[[nodiscard]] DeviceCells device_cells(const WorldState& state);

// The contact graph of the records the narrow phase wrote, ordered by the ids
// of the first and second cell and the ordinal. `ids` are the cells' by slot.
[[nodiscard]] ContactGraph finish_cell_contacts(const CellContactPlan& plan,
                                                std::span<const CellId> ids,
                                                std::span<const device::CellContactRecord> records);

}  // namespace microsimulator::detail

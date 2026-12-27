#pragma once

#include <cstdint>
#include <span>
#include <vector>

#include "core/device_types.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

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

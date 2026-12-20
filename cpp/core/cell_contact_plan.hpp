#pragma once

#include <cstdint>
#include <span>
#include <vector>

#include "core/device_types.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

// The cells as every backend's contact kernels read them, and the number of
// buckets they hash the cells into.
struct CellContactPlan {
  std::uint32_t cell_count{0};
  std::uint32_t bucket_count{0};
  // Each cell's center with its length in w, and its axis with its radius
  // in w, by slot.
  std::vector<device::float4> centers;
  std::vector<device::float4> axes;
  std::vector<CellId> ids;
};

[[nodiscard]] CellContactPlan plan_cell_contacts(const WorldState& state);

// The contact graph of the records the narrow phase wrote, ordered by the ids
// of the first and second cell and the ordinal.
[[nodiscard]] ContactGraph finish_cell_contacts(const CellContactPlan& plan,
                                                std::span<const device::CellContactRecord> records);

}  // namespace microsimulator::detail

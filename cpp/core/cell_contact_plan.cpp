#include "core/cell_contact_plan.hpp"

#include <algorithm>
#include <bit>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace microsimulator::detail {

CellContactPlan plan_cell_contacts(const WorldState& state) {
  // A bucket count of twice the cells, rounded up to a power of two, fits the
  // uint32 index space.
  if (state.size() > std::numeric_limits<std::uint32_t>::max() / 4) {
    throw std::overflow_error("cell contact detection exceeds the uint32 index space");
  }
  CellContactPlan plan;
  plan.cell_count = static_cast<std::uint32_t>(state.size());
  plan.bucket_count = std::bit_ceil(std::max<std::uint32_t>(2 * plan.cell_count, 2));
  return plan;
}

DeviceCells device_cells(const WorldState& state) {
  const auto geometry = state.geometry_state();
  DeviceCells cells;
  cells.centers.resize(std::max<std::size_t>(geometry.size(), 1));
  cells.axes.resize(cells.centers.size());
  for (std::size_t slot = 0; slot < geometry.size(); ++slot) {
    cells.centers[slot] = {geometry.position_x[slot], geometry.position_y[slot],
                           geometry.position_z[slot], geometry.lengths[slot]};
    cells.axes[slot] = {geometry.direction_x[slot], geometry.direction_y[slot],
                        geometry.direction_z[slot], geometry.radii[slot]};
  }
  return cells;
}

ContactGraph finish_cell_contacts(const CellContactPlan& plan, std::span<const CellId> ids,
                                  std::span<const device::CellContactRecord> records) {
  std::vector<CellContact> contacts;
  contacts.reserve(records.size());
  for (const auto& record : records) {
    contacts.push_back({
        .first_id = ids[record.first],
        .second_id = ids[record.second],
        .first_slot = static_cast<Slot>(record.first),
        .second_slot = static_cast<Slot>(record.second),
        .ordinal = static_cast<std::uint8_t>(record.ordinal),
        .point_on_first = {record.point.x, record.point.y, record.point.z},
        .normal = {record.normal.x, record.normal.y, record.normal.z},
        .signed_separation = record.point.w,
        .gap = record.gap,
        .weight = record.normal.w,
    });
  }
  const auto key = [](const CellContact& contact) {
    return std::tuple{contact.first_id, contact.second_id, contact.ordinal};
  };
  if (!std::ranges::is_sorted(contacts, {}, key)) {
    std::ranges::sort(contacts, {}, key);
  }
  return ContactGraph(plan.cell_count, std::move(contacts));
}

}  // namespace microsimulator::detail

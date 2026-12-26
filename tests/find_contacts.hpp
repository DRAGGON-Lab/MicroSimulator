#pragma once

#include <cstddef>
#include <cstdint>
#include <vector>

#include "core/cell_contact_plan.hpp"
#include "core/contact_detection.hpp"
#include "cpu/kernels/cell_contacts.hpp"
#include "microsimulator/backend.hpp"

namespace microsimulator::test {

// The contacts of a state as the CPU backend finds them.
inline ContactGraph find_cell_contacts(const WorldState& state,
                                       const ContactParameters& parameters = {}) {
  const auto backend = make_cpu_backend();
  return detail::find_cell_contacts(backend->contact_step_device(), state, parameters);
}

inline ExternalContactGraph find_external_contacts(
    const WorldState& state, const ConstraintSet& constraints,
    const ConstraintContactParameters& parameters = {}) {
  const auto backend = make_cpu_backend();
  return detail::find_external_contacts(backend->contact_step_device(), state, constraints,
                                        parameters);
}

// The contacts of every pair of cells, with no broad phase to miss one.
inline ContactGraph find_cell_contacts_exhaustive(const WorldState& state,
                                                  const ContactParameters& parameters = {}) {
  const auto plan = detail::plan_cell_contacts(state);
  const auto cells = detail::device_cells(state);
  const auto ids = state.geometry_state().ids;
  device::CellContactData data{};
  data.cell_count = plan.cell_count;
  data.activation_margin = parameters.activation_margin;
  data.parallel_sine_threshold = contact_parallel_sine_threshold;
  data.degeneracy_epsilon = contact_degeneracy_epsilon;
  std::vector<device::uint2> candidates;
  for (std::uint32_t first = 0; first < plan.cell_count; ++first) {
    for (std::uint32_t second = first + 1; second < plan.cell_count; ++second) {
      const bool ordered = ids[first] < ids[second];
      candidates.push_back({ordered ? first : second, ordered ? second : first});
    }
  }
  const auto total = static_cast<std::uint32_t>(candidates.size());
  std::vector<std::uint32_t> ends(total);
  std::uint32_t contacts = 0;
  for (std::uint32_t pair = 0; pair < total; ++pair) {
    contacts += device::cell_pair_count(pair, total, data, cells.centers.data(),
                                        cells.axes.data(), candidates.data());
    ends[pair] = contacts;
  }
  data.contact_capacity = contacts;
  std::vector<device::CellContactRecord> records(contacts);
  for (std::uint32_t pair = 0; pair < total; ++pair) {
    device::cell_pair_fill(pair, total, data, cells.centers.data(), cells.axes.data(),
                           candidates.data(), ends.data(), records.data());
  }
  return detail::finish_cell_contacts(plan, ids, records);
}

}  // namespace microsimulator::test

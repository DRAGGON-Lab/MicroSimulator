#include "core/contact_detection.hpp"

#include <algorithm>
#include <bit>

#include "core/cell_contact_plan.hpp"
#include "core/external_contact_plan.hpp"

namespace microsimulator::detail {
namespace {

// The contacts a cell is first given room for.
constexpr std::uint32_t candidates_per_cell = 8;
constexpr std::uint32_t walls_per_cell = 4;
constexpr std::uint32_t minimum_capacity = 64;

// Runs `find` until its records fit, and returns the status it leaves.
template <typename Find>
ContactDetection::Status find_all(ContactDetection& detection, const Find& find) {
  for (;;) {
    const ContactDetection::Status clear{};
    detection.upload_bytes(StepBuffer::status, clear.data(), sizeof(clear));
    detection.run(StepKernel::detect_clear, detection.params.bucket_count, detection.params);
    find();
    const auto words = detection.read_status();
    if (words[MS_STEP_OVERFLOW] == 0) {
      return words;
    }
    detection.grow(words);
  }
}

}  // namespace

std::uint32_t grown(std::uint32_t needed) {
  return std::bit_ceil(std::max(minimum_capacity, needed + needed / 4));
}

ContactDetection::ContactDetection(ContactStepDevice& step_device, std::uint32_t cell_count,
                                   std::uint32_t bucket_count, std::uint32_t constraint_count)
    : device(&step_device),
      candidate_capacity(grown(candidates_per_cell * cell_count)),
      wall_capacity(constraint_count == 0 ? 1 : grown(walls_per_cell * cell_count)) {
  params.cell_count = cell_count;
  params.bucket_count = bucket_count;
  params.constraint_count = constraint_count;
  params.parallel_sine_threshold = contact_parallel_sine_threshold;
  params.contact_degeneracy = contact_degeneracy_epsilon;
  params.constraint_degeneracy = contact_degeneracy_epsilon;
  const std::size_t cells = cell_count;
  reserve<device::float4>(StepBuffer::lower, cells);
  reserve<device::float4>(StepBuffer::upper, cells);
  reserve<device::uint4>(StepBuffer::coordinates, cells);
  for (const auto buffer :
       {StepBuffer::members, StepBuffer::candidate_counts, StepBuffer::candidate_ends}) {
    reserve<std::uint32_t>(buffer, cells);
  }
  for (const auto buffer :
       {StepBuffer::bucket_counts, StepBuffer::bucket_ends, StepBuffer::bucket_cursors}) {
    reserve<std::uint32_t>(buffer, bucket_count);
  }
  reserve<std::uint32_t>(StepBuffer::wall_counts, cells * constraint_count);
  reserve<std::uint32_t>(StepBuffer::wall_ends, cells * constraint_count);
  reserve_records();
}

void ContactDetection::reserve_records() {
  reserve<device::uint2>(StepBuffer::candidates, candidate_capacity);
  reserve<std::uint32_t>(StepBuffer::pair_counts, candidate_capacity);
  reserve<std::uint32_t>(StepBuffer::pair_ends, candidate_capacity);
  reserve<device::CellContactRecord>(StepBuffer::cell_records, 2 * candidate_capacity);
  reserve<device::ExternalContactRecord>(StepBuffer::wall_records, wall_capacity);
}

void ContactDetection::load_cells(const WorldState& state) {
  if (device->held_cells != state.geometry_revision()) {
    device->held_cells.reset();
    const auto cells = device_cells(state);
    const auto ids = state.geometry_state().ids;
    upload(StepBuffer::base_centers, cells.centers);
    upload(StepBuffer::base_axes, cells.axes);
    upload_bytes(StepBuffer::ids, ids.data(), ids.size_bytes());
    device->held_cells = state.geometry_revision();
  }
  const Status clear{};
  upload_bytes(StepBuffer::status, clear.data(), sizeof(clear));
}

void ContactDetection::find_cells(const device::ContactStepParams& p, std::uint32_t stage) {
  const auto cells = params.cell_count;
  run(StepKernel::bounds, cells, p);
  run(StepKernel::width, cells, p);
  run(StepKernel::place, cells, p);
  scan(p, MS_STEP_SCAN_BUCKETS, stage);
  run(StepKernel::grid_fill, cells, p);
  run(StepKernel::candidate_count, cells, p);
  scan(p, MS_STEP_SCAN_CANDIDATES, stage);
  run(StepKernel::candidate_fill, cells, p);
  run(StepKernel::pair_count, candidate_capacity, p);
  scan(p, MS_STEP_SCAN_PAIRS, stage);
  run(StepKernel::pair_fill, candidate_capacity, p);
}

void ContactDetection::find_walls(const device::ContactStepParams& p, std::uint32_t stage) {
  const auto pairs = params.cell_count * params.constraint_count;
  if (pairs == 0) {
    return;
  }
  run(StepKernel::wall_count, pairs, p);
  scan(p, MS_STEP_SCAN_WALLS, stage);
  run(StepKernel::wall_fill, pairs, p);
}

void ContactDetection::grow(const Status& words) {
  if (words[MS_STEP_CANDIDATES] > candidate_capacity) {
    candidate_capacity = grown(words[MS_STEP_CANDIDATES]);
  }
  if (words[MS_STEP_WALL_CONTACTS] > wall_capacity) {
    wall_capacity = grown(words[MS_STEP_WALL_CONTACTS]);
  }
  reserve_records();
}

ContactDetection::Status ContactDetection::read_status() {
  Status words{};
  device->download(StepBuffer::status, words.data(), sizeof(words));
  return words;
}

void ContactDetection::run(StepKernel kernel, std::uint32_t count,
                           const device::ContactStepParams& p) {
  if (count != 0) {
    device->run(kernel, count, with_capacities(p));
  }
}

void ContactDetection::scan(device::ContactStepParams p, std::uint32_t kind, std::uint32_t stage) {
  p = with_capacities(p);
  p.scan = kind;
  p.stage = stage;
  device->scan(p);
}

device::ContactStepParams ContactDetection::with_capacities(device::ContactStepParams p) const {
  p.candidate_capacity = candidate_capacity;
  p.wall_capacity = wall_capacity;
  p.touch_capacity = touch_capacity();
  p.row_capacity = row_capacity;
  return p;
}

void ContactDetection::upload_bytes(StepBuffer buffer, const void* data, std::size_t bytes,
                                    std::size_t offset) {
  device->reserve(buffer, offset + bytes, true);
  device->upload(buffer, data, bytes, offset);
}

ContactGraph find_cell_contacts(ContactStepDevice& device, const WorldState& state,
                                const ContactParameters& parameters) {
  validate_contact_parameters(parameters);
  const auto plan = plan_cell_contacts(state);
  if (plan.cell_count < 2) {
    return ContactGraph(plan.cell_count, {});
  }
  ContactDetection detection(device, plan.cell_count, plan.bucket_count, 0);
  detection.params.margin = parameters.activation_margin;
  detection.load_cells(state);
  const auto words = find_all(
      detection, [&] { detection.find_cells(detection.params, MS_STEP_STAGE_DETECT_BASE); });
  return finish_cell_contacts(plan, state.geometry_state().ids,
                              detection.download<device::CellContactRecord>(
                                  StepBuffer::cell_records, words[MS_STEP_CELL_CONTACTS]));
}

ExternalContactGraph find_external_contacts(ContactStepDevice& device, const WorldState& state,
                                            const ConstraintSet& constraints,
                                            const ConstraintContactParameters& parameters) {
  state.validate();
  const auto plan = plan_external_contacts(state, constraints, parameters);
  if (plan.pair_count() == 0) {
    return ExternalContactGraph(plan.cell_count, {});
  }
  ContactDetection detection(device, plan.cell_count, 1, plan.constraint_count);
  detection.params.margin = parameters.activation_margin;
  detection.load_cells(state);
  detection.upload(StepBuffer::constraints, plan.constraints);
  const auto words = find_all(
      detection, [&] { detection.find_walls(detection.params, MS_STEP_STAGE_DETECT_BASE); });
  return finish_external_contacts(plan, state.geometry_state().ids,
                                  detection.download<device::ExternalContactRecord>(
                                      StepBuffer::wall_records, words[MS_STEP_WALL_CONTACTS]));
}

}  // namespace microsimulator::detail

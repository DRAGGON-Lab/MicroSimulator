#include "step_probes.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "core/contact_step_device.hpp"
#include "core/division.hpp"
#include "core/flow_resolved_system.hpp"
#include "core/links.hpp"
#include "core/shared_constants.hpp"
#include "core/crowding.hpp"
#include "core/shedding.hpp"
#include "microsimulator/rate_plan.hpp"
#include "microsimulator/reactions.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::test {
namespace {

using detail::ContactStepDevice;
using detail::KernelProbe;
using detail::ProbeOutputs;
using detail::StepBuffer;
using detail::StepKernel;

std::vector<device::float4> vectors(const std::vector<float>& values) {
  std::vector<device::float4> result(values.size() / 4);
  for (std::size_t index = 0; index < result.size(); ++index) {
    result[index] = {values[4 * index], values[4 * index + 1], values[4 * index + 2],
                     values[4 * index + 3]};
  }
  return result;
}

void append(std::vector<double>& output, const device::float4& value) {
  output.insert(output.end(), {value.x, value.y, value.z});
}

// The buffers of a substep, sized for the cells and rows of an example.
class Substep {
 public:
  explicit Substep(ContactStepDevice& device) : device_(&device) {
    // An example's cells replace whatever the device held.
    device.held_cells.reset();
    device.held_field.reset();
  }

  template <typename T>
  void reserve(StepBuffer buffer, std::size_t count) {
    device_->reserve(buffer, std::max<std::size_t>(count, 1) * sizeof(T), false);
  }

  template <typename T>
  void upload(StepBuffer buffer, const std::vector<T>& values) {
    reserve<T>(buffer, values.size());
    device_->upload(buffer, values.data(), values.size() * sizeof(T), 0);
  }

  template <typename T>
  [[nodiscard]] std::vector<T> download(StepBuffer buffer, std::size_t count) {
    std::vector<T> values(count);
    device_->download(buffer, values.data(), count * sizeof(T));
    return values;
  }

  void run(StepKernel kernel, std::size_t count, const device::ContactStepParams& params) {
    device_->run(kernel, static_cast<std::uint32_t>(count), params);
  }

 private:
  ContactStepDevice* device_;
};

// The stages of one substep in the order the simulation runs them, without the
// detection that finds the contacts, which the example gives, and without the
// iterations that find the multipliers, which it gives too: a solve of no
// iterations evaluates the motion and the gaps at the multipliers it starts
// from. A device solves a system of at most some number of rows in one group
// and a larger one a step at a time, and chooses by `rows_hint`.
ProbeOutputs run_contact_substep(ComputeBackend& backend, const KernelProbe& probe,
                                 std::uint32_t rows_hint) {
  const auto centers = vectors(probe.floats("centers"));
  const auto places = vectors(probe.floats("contact_places"));
  const auto normals = probe.floats("contact_normals");
  const auto contact_cells = probe.input("contact_cells");
  const auto link_cells = probe.indices("link_cells");
  const auto poles = probe.floats("link_poles");
  const auto anchors = probe.floats("link_anchors");
  const auto link_compliances = probe.floats("link_compliances");
  const auto capacities = probe.floats("link_capacities");
  const auto multipliers = probe.floats("multipliers");
  const auto cells = centers.size();
  const auto contacts = places.size();
  const auto joint_cells = probe.indices("joint_cells");
  const auto joint_compliances = probe.floats("joint_compliances");
  const auto joints = joint_compliances.size();
  const auto groups = link_cells.size() + joints;
  const auto rows = contacts + 3 * groups;

  std::vector<device::ContactTouch> touches(contacts);
  for (std::size_t index = 0; index < contacts; ++index) {
    const auto second = contact_cells[2 * index + 1];
    touches[index] = {
        .point = places[index],
        .normal = {normals[3 * index], normals[3 * index + 1], normals[3 * index + 2], 1.0F},
        .first = static_cast<std::uint32_t>(contact_cells[2 * index]),
        .second = second < 0.0 ? MS_STEP_NO_SECOND : static_cast<std::uint32_t>(second),
        .partner_low = static_cast<std::uint32_t>(index),
        .partner_high = 0};
  }
  std::vector<device::ContactLinkData> links(groups);
  for (std::size_t index = 0; index < joints; ++index) {
    links[link_cells.size() + index] = {.point = {},
                                        .slot = joint_cells[2 * index],
                                        .pole = 1.0F,
                                        .compliance = joint_compliances[index],
                                        .lower = -std::numeric_limits<float>::infinity(),
                                        .next = joint_cells[2 * index + 1],
                                        .padding = {}};
  }
  for (std::size_t index = 0; index < link_cells.size(); ++index) {
    links[index] = {
        .point = {anchors[3 * index], anchors[3 * index + 1], anchors[3 * index + 2], 0.0F},
        .slot = link_cells[index],
        .pole = poles[index],
        .compliance = link_compliances[index],
        .lower = -capacities[index],
        .next = MS_STEP_NO_SECOND,
        .padding = {}};
  }

  device::ContactStepParams params{};
  params.cell_count = static_cast<std::uint32_t>(cells);
  params.touch_capacity = static_cast<std::uint32_t>(contacts);
  params.row_capacity = static_cast<std::uint32_t>(rows);
  params.link_count = static_cast<std::uint32_t>(groups);
  params.has_drift = 1;
  params.dt = probe.scalar("dt");
  params.contact_compliance = probe.scalar("contact_compliance");
  params.wall_compliance = probe.scalar("wall_compliance");
  params.recovery = probe.scalar("recovery");
  params.surface_friction = probe.scalar("surface_friction");
  params.axial_compliance = probe.scalar("axial_compliance");
  params.viscosity = 1.0e-3F;
  params.tolerance = 1.0F;
  // No turn of an example is too large for the substep to end.
  params.max_rotation = 1.0e6F;
  params.solve.dt = params.dt;
  params.solve.tolerance = 1.0F;
  params.solve.floor_limit = 1.0F;
  params.solve.law = shared::growth_load_law_linear;
  params.solve.free_load = probe.scalar("free_load");
  params.solve.stall_load = probe.scalar("stall_load");

  Substep step(backend.contact_step_device());
  const auto axes = vectors(probe.floats("axes"));
  for (const auto buffer : {StepBuffer::base_centers, StepBuffer::trial_centers}) {
    step.upload(buffer, centers);
  }
  for (const auto buffer : {StepBuffer::base_axes, StepBuffer::trial_axes}) {
    step.upload(buffer, axes);
  }
  auto rates = vectors(probe.floats("rates"));
  const auto swim_speeds = probe.floats("swim_speeds");
  for (std::size_t cell = 0; cell < cells; ++cell) {
    rates[cell].x = elongation_rate(rates[cell].x, rates[cell].y, axes[cell].w);
    rates[cell].y = swim_speeds[cell];
  }
  step.upload(StepBuffer::cell_rates, rates);
  step.upload(StepBuffer::fixed_cells, probe.mask("fixed_cells"));
  step.upload(StepBuffer::drift, probe.floats("drift"));
  step.upload(StepBuffer::strains, probe.indices("strains"));
  const auto holds = probe.floats("holds");
  step.upload(StepBuffer::holds, holds);
  params.strain_count =
      static_cast<std::uint32_t>(std::lround(std::sqrt(static_cast<double>(holds.size()))));
  step.upload(StepBuffer::touches, touches);
  step.upload(StepBuffer::links, links);
  step.upload(StepBuffer::link_tension, std::vector<float>(groups, 0.0F));
  step.reserve<device::ContactBodyData>(StepBuffer::bodies, cells);
  step.reserve<device::float4>(StepBuffer::fluid_drag, cells);
  step.reserve<device::float4>(StepBuffer::hydro, cells);
  step.reserve<device::ContactResponse>(StepBuffer::response, cells);
  step.reserve<device::ContactResponse>(StepBuffer::accepted_response, cells);
  step.reserve<device::ContactRowData>(StepBuffer::rows, rows);
  step.reserve<device::uint4>(StepBuffer::keys, rows);
  step.reserve<device::uint4>(StepBuffer::remembered_keys, rows);
  step.reserve<device::float4>(StepBuffer::terms, rows);
  for (const auto buffer : {StepBuffer::multipliers, StepBuffer::multipliers_next, StepBuffer::gaps,
                            StepBuffer::gaps_next, StepBuffer::remembered_multipliers}) {
    step.reserve<float>(buffer, 2 * rows);
  }
  for (const auto buffer : {StepBuffer::keyed_counts, StepBuffer::keyed_cursors,
                            StepBuffer::incidence_counts, StepBuffer::incidence_cursors}) {
    step.reserve<std::uint32_t>(buffer, cells);
  }
  for (const auto buffer :
       {StepBuffer::keyed_offsets, StepBuffer::incidence_offsets, StepBuffer::remembered_offsets}) {
    step.reserve<std::uint32_t>(buffer, cells + 1);
  }
  for (const auto buffer :
       {StepBuffer::keyed_rows, StepBuffer::remembered_rows, StepBuffer::incidence_entries}) {
    step.reserve<std::uint32_t>(buffer, 2 * rows);
  }
  step.reserve<device::ContactSolveState>(StepBuffer::solve_state, 1);
  std::vector<std::uint32_t> status(MS_STEP_WORDS, 0);
  step.upload(StepBuffer::status, status);

  step.run(StepKernel::substep_begin, 1, params);
  step.run(StepKernel::round_begin, 1, params);
  // The drags of the example stand for those of a spheroid, which are not
  // rational. The bodies stage takes up the drag along the axis, which delays
  // how a cell yields, and crowding adds to it in proportion. So each cell is
  // crowded by what brings that drag to the example's.
  const auto drags = vectors(probe.floats("drags"));
  const auto dragged = [&](float crowding) {
    step.upload(StepBuffer::crowding, std::vector<float>(cells, crowding));
    step.run(StepKernel::bodies, cells, params);
    return step.download<device::float4>(StepBuffer::fluid_drag, cells);
  };
  const auto open = dragged(0.0F);
  const auto crowded = dragged(1.0F);
  std::vector<float> crowding(cells);
  for (std::size_t cell = 0; cell < cells; ++cell) {
    crowding[cell] = (drags[cell].x - open[cell].x) / (crowded[cell].x - open[cell].x);
  }
  step.upload(StepBuffer::crowding, crowding);
  step.run(StepKernel::bodies, cells, params);
  // The surface stage takes up all of them for the cells that a wall presses
  // on, which is every cell of an example that moves.
  step.upload(StepBuffer::fluid_drag, drags);
  status = step.download<std::uint32_t>(StepBuffer::status, MS_STEP_WORDS);
  status[MS_STEP_TOUCHES] = static_cast<std::uint32_t>(contacts);
  status[MS_STEP_CELL_CONTACTS] = static_cast<std::uint32_t>(contacts);
  step.upload(StepBuffer::status, status);
  step.run(StepKernel::rows_build, contacts, params);
  step.run(StepKernel::link_rows, 3 * groups, params);
  step.run(StepKernel::rows_commit, 1, params);
  step.run(StepKernel::rows_clear, cells + 1, params);
  const auto scan = [&](std::uint32_t kind) {
    auto scanned = params;
    scanned.scan = kind;
    backend.contact_step_device().scan(scanned);
  };
  step.run(StepKernel::keyed_count, rows, params);
  scan(MS_STEP_SCAN_KEYED);
  step.run(StepKernel::keyed_fill, rows, params);
  step.run(StepKernel::keyed_sort, cells, params);
  step.upload(StepBuffer::multipliers, multipliers);
  step.run(StepKernel::limit_links, groups, params);
  step.run(StepKernel::incidence_count, rows, params);
  scan(MS_STEP_SCAN_INCIDENCE);
  step.run(StepKernel::incidence_fill, rows, params);
  step.run(StepKernel::incidence_sort, cells, params);
  step.run(StepKernel::surface, cells, params);
  step.run(StepKernel::row_bound, rows, params);
  step.run(StepKernel::solve_prepare, 1, params);
  backend.contact_step_device().solve(params, rows_hint);
  step.run(StepKernel::move, cells, params);
  step.run(StepKernel::move_check, 1, params);
  step.run(StepKernel::accept, std::max(cells + 1, rows), params);

  status = step.download<std::uint32_t>(StepBuffer::status, MS_STEP_WORDS);
  if (status[MS_STEP_FAILED] != 0 || status[MS_STEP_OVERFLOW] != 0 ||
      status[MS_STEP_ROWS] != rows) {
    throw std::runtime_error("a stage of the contact substep failed");
  }

  ProbeOutputs outputs;
  for (const auto& row : step.download<device::ContactRowData>(StepBuffer::rows, rows)) {
    append(outputs["first_force"], row.first_linear);
    append(outputs["first_torque"], row.first_angular);
    append(outputs["second_force"], row.second_linear);
    append(outputs["second_torque"], row.second_angular);
    outputs["first_lever"].push_back(row.first_linear.w);
    outputs["second_lever"].push_back(row.second_linear.w);
    outputs["offset"].push_back(row.first_angular.w);
    if (std::isfinite(row.lower)) outputs["most_pull"].push_back(-row.lower);
    outputs["compliance"].push_back(row.second_angular.w);
  }
  outputs["multipliers"] = detail::widen(step.download<float>(StepBuffer::multipliers, rows));
  outputs["gaps"] = detail::widen(step.download<float>(StepBuffer::gaps, rows));
  for (const auto& response : step.download<device::ContactResponse>(StepBuffer::response, cells)) {
    append(outputs["velocity"], response.linear_length);
    append(outputs["angular_velocity"], response.rotation);
    outputs["length_rate"].push_back(response.linear_length.w);
    outputs["load"].push_back(response.rotation.w);
  }
  for (const auto& center : step.download<device::float4>(StepBuffer::base_centers, cells)) {
    append(outputs["center"], center);
    outputs["length"].push_back(center.w);
  }
  for (const auto& rates : step.download<device::float4>(StepBuffer::cell_rates, cells)) {
    outputs["compression"].push_back(rates.z);
    outputs["growth"].push_back(rates.w);
  }
  for (const auto& force : step.download<device::float4>(StepBuffer::hydro, cells)) {
    append(outputs["hydro"], force);
  }
  outputs["tension"] = detail::widen(step.download<float>(StepBuffer::link_tension, groups));
  return outputs;
}

ProbeOutputs probe_contact_substep(ComputeBackend& backend, const KernelProbe& probe) {
  return run_contact_substep(backend, probe, 0);
}

ProbeOutputs probe_contact_substep_by_steps(ComputeBackend& backend, const KernelProbe& probe) {
  return run_contact_substep(backend, probe, std::numeric_limits<std::uint32_t>::max());
}

ProbeOutputs probe_drift_rates(ComputeBackend& backend, const KernelProbe& probe) {
  const auto centers = vectors(probe.floats("centers"));
  const auto fixed = probe.mask("fixed_cells");
  const auto cells = centers.size();
  const auto& shape = probe.spec.shape;
  const auto& spacing = probe.spec.spacing;
  device::ContactStepParams params{};
  params.cell_count = static_cast<std::uint32_t>(cells);
  params.has_drift = 1;
  params.drift.shape = {shape.x, shape.y, shape.z, probe.scalar("obstacles") != 0.0F ? 1U : 0U};
  params.drift.origin = {probe.scalar("origin_x"), probe.scalar("origin_y"),
                         probe.scalar("origin_z"), 0.0F};
  params.drift.spacing = {spacing.x, spacing.y, spacing.z, 0.0F};
  params.drift.dt = probe.scalar("dt");

  Substep step(backend.contact_step_device());
  step.upload(StepBuffer::base_centers, centers);
  step.upload(StepBuffer::base_axes, vectors(probe.floats("axes")));
  step.upload(StepBuffer::fixed_cells, fixed);
  step.upload(StepBuffer::solid, probe.mask("solid"));
  const auto faces = probe.floats("faces");
  const auto x_end = faces.begin() + static_cast<std::ptrdiff_t>(probe.spec.x_face_count());
  const auto y_end = x_end + static_cast<std::ptrdiff_t>(probe.spec.y_face_count());
  step.upload(StepBuffer::x_faces, std::vector<float>(faces.begin(), x_end));
  step.upload(StepBuffer::y_faces, std::vector<float>(x_end, y_end));
  step.upload(StepBuffer::z_faces, std::vector<float>(y_end, faces.end()));
  step.reserve<float>(StepBuffer::drift, 6 * cells);
  step.upload(StepBuffer::status, std::vector<std::uint32_t>(MS_STEP_WORDS, 0));
  step.run(StepKernel::drift, cells, params);
  auto rates = step.download<float>(StepBuffer::drift, 6 * cells);
  for (std::size_t cell = 0; cell < cells; ++cell) {
    if (fixed[cell] != 0) {
      // The step keeps the velocity of the fluid that passes a held cell,
      // and the example gives the motion of the cell.
      std::fill_n(rates.begin() + static_cast<std::ptrdiff_t>(6 * cell), 3, 0.0F);
    }
  }
  return {{"rates", detail::widen(rates)}};
}

ProbeOutputs probe_cell_growth(ComputeBackend& /*backend*/, const KernelProbe& probe) {
  const auto lengths = probe.floats("lengths");
  const auto compressions = probe.floats("compressions");
  const auto rates = probe.floats("growth_rates");
  const auto radii = probe.floats("radii");
  WorldState state;
  for (std::size_t index = 0; index < lengths.size(); ++index) {
    state.add_cell({.position = {4.0F * static_cast<float>(index), 0.0F, 0.0F},
                    .length = lengths[index],
                    .radius = radii[index],
                    .growth_rate = rates[index],
                    .species = {},
                    .properties = {},
                    .compression = compressions[index]});
  }
  state.advance_growth(probe.scalar("dt"));
  const auto grown = state.geometry_state().lengths;
  return {{"lengths", {grown.begin(), grown.end()}}};
}

ProbeOutputs probe_division(ComputeBackend& /*backend*/, const KernelProbe& probe) {
  const auto center = probe.floats("center");
  const auto axis = probe.floats("axis");
  const auto& draws = probe.input("draws");
  const auto way = static_cast<DivisionAxis>(probe.indices("way").front());
  WorldState state;
  const auto parent = state.add_cell({.position = {center[0], center[1], center[2]},
                                      .direction = {axis[0], axis[1], axis[2]},
                                      .length = probe.scalar("length"),
                                      .radius = probe.scalar("radius"),
                                      .species = {},
                                      .properties = {}});
  const auto direction = state.cell(parent).direction;
  const auto [first, second] = state.divide(parent, probe.scalar("fraction"));
  ProbeOutputs outputs;
  std::size_t draw = 0;
  for (const auto id : {first, second}) {
    const auto daughter = state.cell(id);
    const auto turned =
        detail::daughter_axis(way, direction, {draws[draw], draws[draw + 1], draws[draw + 2]});
    draw += 3;
    outputs["lengths"].push_back(daughter.length);
    for (const auto value : {daughter.position.x, daughter.position.y, daughter.position.z}) {
      outputs["centers"].push_back(value);
    }
    for (const auto value : {turned.x, turned.y, turned.z}) {
      outputs["axes"].push_back(value);
    }
  }
  return outputs;
}

ProbeOutputs probe_crowding(ComputeBackend& /*backend*/, const KernelProbe& probe) {
  const auto& inside = probe.input("inside");
  const auto& fractions = probe.input("fraction");
  double hindered = 0.0;
  double filled = 0.0;
  for (std::size_t cell = 0; cell < inside.size(); ++cell) {
    hindered += detail::hindrance(inside[cell]) * fractions[cell];
    filled += fractions[cell];
  }
  return {{"share", {detail::crowded_diffusivity(hindered, filled)}}};
}

ProbeOutputs probe_shedding(ComputeBackend& /*backend*/, const KernelProbe& probe) {
  const auto center = probe.floats("center");
  const auto axis = probe.floats("axis");
  const auto& way = probe.input("way");
  const auto length = probe.scalar("length");
  const auto radius = probe.scalar("radius");
  const auto particle = probe.scalar("particle_radius");
  const auto owed = detail::particles_owed(probe.input("share").front(), length, radius, particle);
  const auto place = detail::shed_place(
      {center[0], center[1], center[2]}, normalized({axis[0], axis[1], axis[2]}), length, radius,
      particle, probe.input("height").front(), {way[0], way[1], way[2]});
  return {
      {"count", {static_cast<double>(detail::particles_shed(owed, probe.input("draw").front()))}},
      {"place", {place.x, place.y, place.z}}};
}

ProbeOutputs probe_wall_shear(ComputeBackend& /*backend*/, const KernelProbe& probe) {
  auto spec = probe.spec;
  const auto fluid = probe.mask("fluid");
  spec.obstacles.assign(fluid.size(), 0);
  for (std::size_t site = 0; site < fluid.size(); ++site) {
    spec.obstacles[site] = fluid[site] == 0 ? 1 : 0;
  }
  const detail::FlowGridLayout layout(spec);
  const auto shear = detail::wall_shear_of(
      spec, layout, {.velocity = probe.floats("velocity"), .reach = probe.floats("reach")},
      probe.scalar("viscosity"));
  return {{"shear", detail::widen(shear)}};
}

// Steps `signals` copies of the signal the probe gives, and returns the last.
ProbeOutputs step_transport(ComputeBackend& backend, const KernelProbe& probe,
                            std::size_t signals) {
  const auto copies = [&](const std::vector<float>& values) {
    std::vector<float> repeated;
    for (std::size_t signal = 0; signal < signals; ++signal) {
      repeated.insert(repeated.end(), values.begin(), values.end());
    }
    return repeated;
  };
  auto spec = probe.spec;
  spec.signal_count = signals;
  spec.obstacles = probe.mask("obstacles");
  spec.diffusion = copies(probe.floats("diffusion"));
  spec.diffusion_share = probe.floats("diffusion_share");
  spec.reaction = SignalGridAffineReaction{.source_rates = copies(probe.floats("source_rates")),
                                           .loss_rates = copies(probe.floats("loss_rates"))};
  const auto faces = probe.floats("velocity");
  const auto x_end = faces.begin() + static_cast<std::ptrdiff_t>(spec.x_face_count());
  const auto y_end = x_end + static_cast<std::ptrdiff_t>(spec.y_face_count());
  spec.velocity_field = SignalGridVelocityField{.x_faces = {faces.begin(), x_end},
                                                .y_faces = {x_end, y_end},
                                                .z_faces = {y_end, faces.end()}};
  spec.advection_scheme =
      probe.scalar("limited") != 0.0F ? SignalAdvectionKind::van_leer : SignalAdvectionKind::upwind;
  if (probe.scalar("open") != 0.0F) {
    const auto reservoirs = probe.floats("reservoirs");
    const auto held = [&](float value) {
      return GridBoundary{
          .kind = GridBoundaryKind::fixed, .values = copies({value}), .patches = {}};
    };
    spec.x_lower = held(reservoirs[0]);
    spec.x_upper = held(reservoirs[1]);
  }
  // As near the solution as binary32 brings the solve.
  spec.solver.absolute_tolerance = 0.0F;
  spec.solver.relative_tolerance = 0x1p-22F;
  SignalGrid grid(spec, copies(probe.floats("levels")));
  WorldState state;
  (void)backend.advance_rates(state, &grid, {}, RatePlan::zero(0), {}, {}, probe.scalar("dt"));
  const auto last = grid.levels().last(spec.site_count());
  return {{"levels", {last.begin(), last.end()}}};
}

ProbeOutputs probe_transport_step(ComputeBackend& backend, const KernelProbe& probe) {
  return step_transport(backend, probe, 1);
}

// With more levels than CUDA takes in one group.
ProbeOutputs probe_transport_step_by_sweeps(ComputeBackend& backend, const KernelProbe& probe) {
  return step_transport(backend, probe, 128);
}

// Binds links to a pole at a rate that leaves nothing to chance.
ProbeOutputs probe_link_binding(ComputeBackend& /*backend*/, const KernelProbe& probe) {
  const auto held = probe.indices("held").front();
  const auto added = probe.indices("added").front();
  const auto anchor = probe.floats("anchor");
  const auto end = probe.floats("end");
  WorldState state;
  const auto cell = state.add_cell({.position = {end[0] - 1.0F, end[1], end[2]},
                                    .length = 2.0F,
                                    .species = {},
                                    .properties = {}});
  if (held != 0) {
    state.set_links(
        {{.cell = cell, .pole = 1, .point = {anchor[0], anchor[1], anchor[2]}, .count = held}});
  }
  ExternalContact touch;
  touch.cell_id = cell;
  touch.cell_slot = state.cell(cell).slot;
  touch.constraint_id = 1;
  touch.location = RodContactLocation::positive;
  touch.normal = {1.0F, 0.0F, 0.0F};
  const Adhesion adhesion{
      .strength = 1.0F, .reach = 1.0F, .binding_rate = 1.0e6F, .sites = held + added};
  detail::advance_links(state, ExternalContactGraph(1, {touch}), adhesion, 1.0F, 0.0);
  const auto& link = state.links().front();
  return {{"count", {static_cast<double>(link.count)}},
          {"anchor", {link.point.x, link.point.y, link.point.z}}};
}

ProbeOutputs probe_dilution(ComputeBackend& /*backend*/, const KernelProbe& probe) {
  const auto lengths = probe.floats("lengths");
  const auto added = probe.floats("added");
  const auto radii = probe.floats("radii");
  std::vector<double> dilution;
  for (std::size_t index = 0; index < lengths.size(); ++index) {
    dilution.push_back(material_balance(lengths[index], added[index], radii[index]).dilution);
  }
  return {{"dilution", dilution}};
}

// The propensity of each reaction is its constant times the ways in which the
// molecules it takes meet: n for one of a kind, and n (n - 1) / 2 for two.
ProbeOutputs probe_reactions(ComputeBackend& backend, const KernelProbe& probe) {
  const auto counts = probe.floats("counts");
  const auto parts = probe.input("streams");
  const auto constants = probe.floats("constants");
  const auto molecules = probe.floats("molecules");
  const auto amounts = probe.floats("changes");
  const auto kinds = molecules.size() / constants.size();

  std::vector<RateInstruction> program;
  const auto emit = [&](const RateInstruction& instruction) {
    program.push_back(instruction);
    return static_cast<std::uint32_t>(program.size() - 1);
  };
  const auto constant = [&](float value) {
    return emit({.operation = RateOp::constant, .value = value});
  };
  const auto apply = [&](RateOp operation, std::uint32_t first, std::uint32_t second) {
    return emit({.operation = operation, .first = first, .second = second});
  };
  std::vector<std::uint32_t> propensities;
  std::vector<std::vector<CountChange>> changes;
  for (std::size_t reaction = 0; reaction < constants.size(); ++reaction) {
    auto propensity = constant(constants[reaction]);
    auto& change = changes.emplace_back();
    for (std::uint32_t kind = 0; kind < kinds; ++kind) {
      const auto entry = (reaction * kinds) + kind;
      if (molecules[entry] != 0.0F) {
        const auto held = emit({.operation = RateOp::property, .first = kind});
        propensity = apply(RateOp::multiply, propensity, held);
        if (molecules[entry] == 2.0F) {
          const auto others = apply(RateOp::subtract, held, constant(1.0F));
          propensity =
              apply(RateOp::multiply, propensity, apply(RateOp::divide, others, constant(2.0F)));
        }
      }
      if (amounts[entry] != 0.0F) {
        change.push_back({.property = kind, .amount = amounts[entry]});
      }
    }
    propensities.push_back(propensity);
  }

  WorldState state(0, 0, kinds);
  std::vector<std::uint64_t> streams;
  for (std::size_t cell = 0; cell < counts.size() / kinds; ++cell) {
    const auto held = counts.begin() + static_cast<std::ptrdiff_t>(cell * kinds);
    state.add_cell({.position = {4.0F * static_cast<float>(cell), 0.0F, 0.0F},
                    .species = {},
                    .properties = {held, held + static_cast<std::ptrdiff_t>(kinds)}});
    auto& stream = streams.emplace_back(0);
    for (std::size_t part = 0; part < 4; ++part) {
      stream = (stream << 16U) | static_cast<std::uint64_t>(parts[(4 * cell) + part]);
    }
  }
  backend.advance_reactions(
      state, nullptr, {},
      ReactionPlan(CellRulePlan(0, 0, kinds, std::move(program), std::move(propensities)), changes),
      streams, probe.scalar("dt"));
  const auto after = state.property_state().values;
  return {{"counts", {after.begin(), after.end()}}};
}

ProbeOutputs probe_sharing(ComputeBackend& /*backend*/, const KernelProbe& probe) {
  const auto& biomass = probe.input("biomass");
  const auto& draws = probe.input("draws");
  std::size_t draw = 0;
  const auto taken = detail::dealt(draws.size(), biomass[0] / (biomass[0] + biomass[1]),
                                   [&] { return draws[draw++]; });
  return {{"first", {static_cast<double>(taken)}},
          {"second", {static_cast<double>(draws.size() - taken)}}};
}

using Probe = std::function<ProbeOutputs(ComputeBackend&, const KernelProbe&)>;

const std::map<std::string, Probe>& probes() {
  static const std::map<std::string, Probe> table{
      {"contact_substep", probe_contact_substep},
      {"contact_substep_by_steps", probe_contact_substep_by_steps},
      {"drift_rates", probe_drift_rates},
      {"cell_growth", probe_cell_growth},
      {"cell_division", probe_division},
      {"matrix_shedding", probe_shedding},
      {"crowded_diffusivity", probe_crowding},
      {"wall_shear", probe_wall_shear},
      {"transport_step", probe_transport_step},
      {"transport_step_by_sweeps", probe_transport_step_by_sweeps},
      {"link_binding", probe_link_binding},
      {"dilution", probe_dilution},
      {"reactions", probe_reactions},
      {"sharing", probe_sharing}};
  return table;
}

}  // namespace

bool is_step_probe(const std::string& kernel) {
  return probes().contains(kernel);
}

ProbeOutputs probe_step(ComputeBackend& backend, const KernelProbe& probe) {
  return probes().at(probe.kernel)(backend, probe);
}

}  // namespace microsimulator::test

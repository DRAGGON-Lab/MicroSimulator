#include "microsimulator/contact_dynamics.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <memory>
#include <numbers>
#include <optional>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

#include "core/cell_contact_plan.hpp"
#include "core/contact_step_device.hpp"
#include "core/contact_stepper.hpp"
#include "core/external_contact_plan.hpp"
#include "core/flow_drift_plan.hpp"
#include "core/shared_constants.hpp"
#include "microsimulator/mechanics.hpp"

namespace microsimulator {
namespace {

// The device kernels select the growth load law by these codes.
static_assert(static_cast<std::uint32_t>(GrowthLoadLaw::none) == shared::growth_load_law_none);
static_assert(static_cast<std::uint32_t>(GrowthLoadLaw::exponential) ==
              shared::growth_load_law_exponential);
static_assert(static_cast<std::uint32_t>(GrowthLoadLaw::linear) == shared::growth_load_law_linear);

// The solve converges to this fraction of the overlap tolerance, which leaves
// the rest for the error of moving the cells along a linearized gap.
constexpr float solve_tolerance_fraction = 0.25F;
// Fraction of the load scale of the growth response that an accepted overlap
// may add to a contact force.
constexpr float load_resolution_fraction = 0.1F;
// Refinement rounds within which a substep counts as short enough to try a
// longer one next.
constexpr std::uint32_t easy_refinements = 2;
// A rotation this large in one substep is outside the linearization the
// substep's rows rest on.
constexpr float maximum_substep_rotation = 0.5F;
// The rotation a substep's length is planned for. The margin below the limit
// absorbs a turn rate that changes as the contacts do.
constexpr float planned_substep_rotation = 0.8F * maximum_substep_rotation;
// Solver iterations after which the fastest-turning cell's rotation is read
// to decide whether a substep of untried length is worth solving. A cell
// turns under the forces of its own neighbors, which settle long before the
// pressure across a colony does.
constexpr std::uint32_t rotation_probe_iterations = 128;
// The contacts a cell is first given room for, and the rows it may add in a
// round before its storage grows.
constexpr std::uint32_t candidates_per_cell = 8;
constexpr std::uint32_t walls_per_cell = 4;
constexpr std::uint32_t minimum_capacity = 64;

using detail::StepBuffer;
using detail::StepKernel;

// The overlap accepted at the end of a substep. An overlap of e that a jammed
// pair cannot recover stays as a contact force of e * stiffness. Where growth
// responds to load, the tolerance is therefore held to the overlap that a
// small fraction of the load scale of that response presses into a contact.
[[nodiscard]] float effective_overlap_tolerance(const ContactDynamicsParameters& parameters) {
  auto load_scale = 0.0F;
  if (parameters.growth.law == GrowthLoadLaw::linear) {
    load_scale = parameters.growth.stall_load - parameters.growth.free_load;
  } else if (parameters.growth.law == GrowthLoadLaw::exponential &&
             parameters.growth.sensitivity > 0.0F) {
    load_scale = 1.0F / parameters.growth.sensitivity;
  }
  if (load_scale <= 0.0F) {
    return parameters.overlap_tolerance;
  }
  return std::min(parameters.overlap_tolerance,
                  load_resolution_fraction * load_scale / parameters.contact_stiffness);
}

[[nodiscard]] bool finite(const Vec3& value) {
  return std::isfinite(value.x) && std::isfinite(value.y) && std::isfinite(value.z);
}

[[nodiscard]] float word_float(std::uint32_t word) {
  return std::bit_cast<float>(word);
}

[[nodiscard]] std::uint32_t grown(std::uint32_t needed) {
  return std::bit_ceil(std::max(minimum_capacity, needed + needed / 4));
}

// What an attempt at a substep came to. `rotation` is the largest angle any
// cell turned through in the last move the attempt tried, which is what the
// next attempt's length is planned from.
struct Attempt {
  bool accepted{false};
  float event_dt{0};
  float rotation{0.0F};
  std::uint32_t refinements{0};
  std::uint32_t rows{0};
  float max_overlap{0.0F};
  std::uint64_t iterations{0};
};

// A step of contact dynamics held on a backend's device: the base geometry
// of the step, the rows of the substep being solved, and the forces of the
// last accepted substep. Each refinement round is enqueued whole, and its
// status is read back once.
class ResidentStep {
 public:
  ResidentStep(ComputeBackend& backend, const WorldState& state, const ConstraintSet& constraints,
               const ContactDynamicsParameters& parameters,
               const ContactParameters& contact_parameters,
               const ConstraintContactParameters& constraint_parameters,
               const detail::ContactDrift& drift, float dt)
      : device_(&backend.contact_step_device()), parameters_(parameters) {
    const auto cells = detail::plan_cell_contacts(state, contact_parameters);
    auto wall_parameters = constraint_parameters;
    wall_parameters.activation_margin = parameters.candidate_margin;
    const auto walls = detail::plan_external_contacts(state, constraints, wall_parameters, true);
    cell_count_ = cells.data.cell_count;
    bucket_count_ = cells.data.bucket_count;
    constraint_count_ = walls.data.constraint_count;
    candidate_capacity_ = grown(candidates_per_cell * cell_count_);
    wall_capacity_ = constraint_count_ == 0 ? 1 : grown(walls_per_cell * cell_count_);
    row_capacity_ = grown(2 * touch_capacity() + cell_count_ +
                          3 * static_cast<std::uint32_t>(state.links().size()));
    rows_hint_ = 4 * cell_count_;

    params_.cell_count = cell_count_;
    params_.effective = parameters.mechanics_version == 2;
    params_.solve.effective = params_.effective;
    params_.constraint_count = constraint_count_;
    params_.bucket_count = bucket_count_;
    params_.parallel_sine_threshold = contact_parameters.parallel_sine_threshold;
    params_.contact_degeneracy = contact_parameters.degeneracy_epsilon;
    params_.constraint_degeneracy = constraint_parameters.degeneracy_epsilon;
    params_.contact_compliance = 1.0F / parameters.contact_stiffness;
    params_.wall_compliance = 1.0F / parameters.wall_stiffness;
    params_.recovery = parameters.max_overlap_recovery;
    params_.tolerance = effective_overlap_tolerance(parameters);
    params_.max_rotation = maximum_substep_rotation;
    params_.step_dt = dt;
    params_.surface_friction = parameters.surface_friction;
    params_.pair_resistance = parameters.pair_resistance;
    if (parameters.roof_modulus > 0) {
      if (drift.grid)
        throw std::invalid_argument("an elastic roof requires a model without fixed-gap flow");
      for (const auto& plane : constraints.planes()) {
        if (plane.inward_normal.z == -1.0F && plane.inward_normal.x == 0 &&
            plane.inward_normal.y == 0) {
          if (params_.roof_id)
            throw std::invalid_argument("an elastic roof requires exactly one upper plane");
          params_.roof_id = plane.id;
        }
      }
      if (!params_.roof_id)
        throw std::invalid_argument("an elastic roof requires a downward horizontal plane");
      const double nu = parameters.roof_poisson_ratio;
      const double sigma = parameters.roof_footprint;
      params_.roof_friction = parameters.roof_friction;
      params_.roof_self = static_cast<float>(
          (1 - nu * nu) / (2 * std::sqrt(std::numbers::pi) * sigma * parameters.roof_modulus));
      params_.roof_inverse_width = static_cast<float>(1 / (8 * sigma * sigma));
      if (!std::isfinite(params_.roof_self) || !std::isfinite(params_.roof_inverse_width))
        throw std::invalid_argument("roof compliance or footprint is outside numerical range");
    }
    params_.slip =
        params_.effective && (parameters.surface_friction > 0 || parameters.pair_resistance > 0 ||
                              params_.roof_friction > 0);
    params_.viscosity = parameters.viscosity;
    params_.axial_compliance = 1.0F / parameters.axial_stiffness;
    params_.max_iterations = parameters.max_iterations;
    params_.solve.tolerance = solve_tolerance_fraction * params_.tolerance;
    params_.solve.law = static_cast<std::uint32_t>(parameters.growth.law);
    params_.solve.sensitivity = parameters.growth.sensitivity;
    params_.solve.free_load = parameters.growth.free_load;
    params_.solve.stall_load = parameters.growth.stall_load;

    const auto geometry = state.geometry_state();
    const auto attributes = state.cell_attributes();
    const auto compressions = state.compressions();
    std::vector<device::float4> rates(std::max<std::size_t>(cell_count_, 1));
    std::vector<std::uint8_t> fixed(rates.size(), 0);
    for (std::size_t slot = 0; slot < cell_count_; ++slot) {
      // A cell elongates at its rate times its length at rest as the step
      // begins.
      rates[slot] = {attributes.growth_rates[slot], geometry.lengths[slot] + compressions[slot],
                     compressions[slot], 0.0F};
      fixed[slot] = attributes.fixed[slot] != 0 ? 1 : 0;
    }
    initial_lengths_.assign(geometry.lengths.begin(), geometry.lengths.end());

    const auto& adhesion = parameters.adhesion;
    if (params_.effective && adhesion.strength > 0) {
      prepare_groups(state, cells.ids, walls.constraints, adhesion);
      link_count_ = params_.group_count;
      row_capacity_ = grown(2 * touch_capacity() + cell_count_ + 3 * link_count_);
    } else {
      // The binding table includes all buffers, even on the legacy path.
      reserve<device::ContactGroup>(StepBuffer::groups, 1);
      reserve<device::ContactGroup>(StepBuffer::trial_groups, 1);
      reserve<std::uint32_t>(StepBuffer::group_counts, 1);
      reserve<std::uint32_t>(StepBuffer::group_ends, 1);
    }
    reserve_cells();
    reserve_detection();
    reserve_rows(false);
    upload(StepBuffer::base_centers, cells.centers);
    upload(StepBuffer::base_axes, cells.axes);
    upload(StepBuffer::trial_centers, cells.centers);
    upload(StepBuffer::trial_axes, cells.axes);
    upload(StepBuffer::ids, cells.ids);
    upload(StepBuffer::cell_rates, rates);
    upload(StepBuffer::fixed_cells, fixed);
    std::vector<float> crowding(rates.size(), 0.0F);
    if (!parameters.crowding.empty()) {
      if (parameters.crowding.size() != cell_count_) {
        throw std::invalid_argument("the crowding must hold one value per cell slot");
      }
      std::copy(parameters.crowding.begin(), parameters.crowding.end(), crowding.begin());
    }
    upload(StepBuffer::crowding, crowding);
    std::vector<device::float4> fluid_given(rates.size());
    if (!parameters.fluid_velocity.empty()) {
      if (parameters.fluid_velocity.size() != cell_count_ || drift.grid == nullptr) {
        throw std::invalid_argument(
            "fluid velocities need one value per cell slot and a velocity field");
      }
      for (std::size_t slot = 0; slot < cell_count_; ++slot) {
        const auto& given = parameters.fluid_velocity[slot];
        fluid_given[slot] = {given.x, given.y, given.z, 0.0F};
      }
      params_.has_fluid = 1;
    }
    upload(StepBuffer::fluid_given, fluid_given);
    upload(StepBuffer::constraints, walls.constraints);
    // Each link group is a spring whose stiffness and strength are those of
    // its links together. Links of no strength hold nothing and make no rows.
    const auto held =
        !params_.effective && adhesion.strength > 0.0F ? state.links() : std::span<const Link>{};
    if (!params_.effective) link_count_ = static_cast<std::uint32_t>(held.size());
    std::vector<device::ContactLinkData> links(std::max<std::size_t>(link_count_, 1));
    for (std::size_t index = 0; index < held.size(); ++index) {
      const auto& link = held[index];
      if (link.surface || link.binding.threshold != 0 || link.release.threshold != 0 ||
          link.release.events || link.binding.events || !link.count)
        throw std::invalid_argument("surface link history requires mechanics version 2");
      const auto count = static_cast<float>(link.count);
      links[index] = {
          .point = {link.point.x, link.point.y, link.point.z, 0.0F},
          .slot = state.cell(link.cell).slot,
          .pole = static_cast<float>(link.pole),
          .compliance = 1.0F / (count * parameters.adhesion.stiffness),
          .lower = -count * parameters.adhesion.strength,
      };
    }
    upload(StepBuffer::links, links);
    upload(StepBuffer::link_tension, std::vector<float>(links.size(), 0.0F));
    params_.link_count = link_count_;
    if (drift.grid != nullptr) {
      const auto plan = detail::plan_flow_drift(state, *drift.grid, 0.0F, 0.0F);
      params_.has_drift = 1;
      params_.drift = plan.data;
      upload(StepBuffer::solid, plan.solid);
      upload(StepBuffer::x_faces, plan.field->x_faces);
      upload(StepBuffer::y_faces, plan.field->y_faces);
      upload(StepBuffer::z_faces, plan.field->z_faces);
    } else {
      const std::array<std::uint8_t, 1> none{};
      const std::array<float, 1> zero{};
      upload_bytes(StepBuffer::solid, none.data(), sizeof(none));
      upload_bytes(StepBuffer::x_faces, zero.data(), sizeof(zero));
      upload_bytes(StepBuffer::y_faces, zero.data(), sizeof(zero));
      upload_bytes(StepBuffer::z_faces, zero.data(), sizeof(zero));
    }
    const std::array<std::uint32_t, MS_STEP_WORDS> words{};
    upload_bytes(StepBuffer::status, words.data(), sizeof(words));
  }

  // The number of pieces the step's growth and drift bound it to.
  [[nodiscard]] float pieces(float dt, float travel_limit) {
    if (params_.has_drift != 0) {
      auto p = params_;
      p.drift.dt = 0.0F;
      run(StepKernel::drift, cell_count_, p);
    }
    run(StepKernel::begin_bounds, cell_count_, params_);
    const auto words = read_status();
    check_drift(words);
    const auto growth = word_float(words[MS_STEP_GROWTH]);
    auto pieces = std::max(1.0F, std::ceil(growth / parameters_.max_growth_fraction));
    if (params_.has_drift != 0 && travel_limit > 0.0F) {
      const auto speed = word_float(words[MS_STEP_DRIFT_SPEED]);
      pieces = std::max(pieces, std::ceil(speed * dt / travel_limit));
    }
    return pieces;
  }

  // One attempt at a substep of length `dt` from the base geometry. With
  // `probe`, an attempt whose cells turn too far is given up after the first
  // few solver iterations rather than solved to the end and then discarded.
  [[nodiscard]] Attempt attempt(float dt, bool probe) {
    auto p = params_;
    p.dt = dt;
    p.solve.dt = dt;
    p.drift.dt = dt;
    p.round = 0;
    const auto probing = !p.slip && probe && parameters_.max_iterations > rotation_probe_iterations;
    std::array<std::uint32_t, MS_STEP_WORDS> words{};
    // A first round that runs out of room runs again whole: nothing it
    // changed is an input to it.
    for (;;) {
      run(StepKernel::substep_begin, 1, p);
      if (p.group_count) {
        run(StepKernel::group_prepare, link_count_, p);
        scan(p, MS_STEP_SCAN_GROUPS, 0);
        run(StepKernel::group_pack, link_count_, p);
      }
      run(StepKernel::round_begin, 1, p);
      if (p.has_drift != 0) {
        run(StepKernel::drift, cell_count_, p);
      }
      run(StepKernel::bodies, cell_count_, p);
      detect(p, 0, parameters_.candidate_margin, MS_STEP_STAGE_DETECT_BASE);
      run(StepKernel::rows_build, touch_capacity(), with_capacities(p));
      run(StepKernel::link_rows, 3 * link_count_, with_capacities(p));
      run(StepKernel::rows_commit, 1, p);
      index_rows(p, true);
      if (probing) {
        auto early = with_capacities(p);
        early.probe = 1;
        early.max_iterations = rotation_probe_iterations;
        solve(early);
        run(StepKernel::probe_rotation, cell_count_, early);
        run(StepKernel::probe_decide, 1, early);
      }
      words = finish_round(p);
      if (words[MS_STEP_OVERFLOW] == MS_STEP_STAGE_DETECT_BASE) {
        grow_detection(words);
        continue;
      }
      break;
    }
    Attempt result;
    for (std::uint32_t refinement = 0;; ++refinement) {
      result.iterations = words[MS_STEP_ITERATIONS];
      result.rotation = word_float(words[MS_STEP_ROTATION]);
      if (words[MS_STEP_FAILED] != 0) {
        return result;
      }
      rows_hint_ = words[MS_STEP_ROWS];
      if (words[MS_STEP_OVERLAPPING] == 0) {
        const auto inverse_fraction = word_float(words[MS_STEP_EVENT]);
        if (inverse_fraction > 1.0F) {
          result.event_dt = dt / inverse_fraction;
          if (!(result.event_dt > 0 && result.event_dt < dt))
            throw std::runtime_error("attachment event time outside numerical range");
          return result;
        }
        result.accepted = true;
        result.refinements = refinement;
        result.rows = words[MS_STEP_ROWS];
        result.max_overlap = word_float(words[MS_STEP_MAX_OVERLAP]);
        accept(p);
        return result;
      }
      if (refinement == parameters_.max_refinements) {
        return result;
      }
      // The next round appends a row for each overlapping contact and solves
      // again from the multipliers the last solve reached.
      p.round = refinement + 1;
      if (words[MS_STEP_ROWS] + words[MS_STEP_OVERLAPPING] > row_capacity_) {
        row_capacity_ = grown(words[MS_STEP_ROWS] + words[MS_STEP_OVERLAPPING]);
        reserve_rows(true);
      }
      run(StepKernel::append_check, 1, with_capacities(p));
      run(StepKernel::append, touch_capacity(), with_capacities(p));
      run(StepKernel::append_commit, 1, p);
      run(StepKernel::round_begin, 1, p);
      index_rows(p, false);
      words = finish_round(p);
    }
  }

  // Writes the base geometry back to the state and fills in the step's
  // result from the last accepted substep.
  void finish(WorldState& state, ContactDynamicsResult& result) {
    std::vector<device::float4> centers(cell_count_);
    std::vector<device::float4> axes(cell_count_);
    std::vector<device::ContactResponse> response(cell_count_);
    std::vector<device::float4> hydro(cell_count_);
    std::vector<device::float4> drag(cell_count_);
    device_->download(StepBuffer::hydro, hydro.data(), hydro.size() * sizeof(hydro[0]));
    device_->download(StepBuffer::fluid_drag, drag.data(), drag.size() * sizeof(drag[0]));
    device_->download(StepBuffer::base_centers, centers.data(),
                      centers.size() * sizeof(centers[0]));
    device_->download(StepBuffer::base_axes, axes.data(), axes.size() * sizeof(axes[0]));
    device_->download(StepBuffer::accepted_response, response.data(),
                      response.size() * sizeof(response[0]));
    for (std::size_t slot = 0; slot < cell_count_; ++slot) {
      state.set_cell_geometry(static_cast<Slot>(slot),
                              {centers[slot].x, centers[slot].y, centers[slot].z},
                              {axes[slot].x, axes[slot].y, axes[slot].z}, centers[slot].w);
      const auto& linear = response[slot].linear_length;
      result.center_velocities[slot] = {linear.x, linear.y, linear.z};
      result.hydrodynamic_forces[slot] = {hydro[slot].x, hydro[slot].y, hydro[slot].z};
      result.fluid_drags[slot] = {drag[slot].x, drag[slot].y};
      result.axial_loads[slot] = response[slot].rotation.w;
      result.length_increments[slot] = centers[slot].w - initial_lengths_[slot];
    }
    std::vector<device::float4> rates(cell_count_);
    device_->download(StepBuffer::cell_rates, rates.data(), rates.size() * sizeof(rates[0]));
    std::vector<float> compressions(cell_count_);
    for (std::size_t slot = 0; slot < cell_count_; ++slot) {
      compressions[slot] = rates[slot].z;
      result.rest_length_increments[slot] = rates[slot].w;
    }
    state.set_compressions(compressions);
    if (params_.roof_id) {
      std::vector<device::float2> samples(cell_count_);
      device_->download(StepBuffer::roof, samples.data(), samples.size() * sizeof(samples[0]));
      for (auto sample : samples) {
        result.roof_displacements.push_back(sample.x);
        result.roof_forces.push_back(sample.y);
      }
    }
    if (params_.group_count) {
      finish_groups(state, result);
      return;
    }
    result.link_tensions.assign(link_count_, 0.0F);
    if (link_count_ != 0) {
      device_->download(StepBuffer::link_tension, result.link_tensions.data(),
                        result.link_tensions.size() * sizeof(float));
    }
  }

 private:
  [[nodiscard]] std::uint32_t touch_capacity() const {
    return 2 * candidate_capacity_ + wall_capacity_;
  }

  [[nodiscard]] device::ContactStepParams with_capacities(device::ContactStepParams p) const {
    p.candidate_capacity = candidate_capacity_;
    p.wall_capacity = wall_capacity_;
    p.touch_capacity = touch_capacity();
    p.row_capacity = row_capacity_;
    return p;
  }

  void run(StepKernel kernel, std::uint32_t count, const device::ContactStepParams& p) {
    if (count != 0) {
      device_->run(kernel, count, with_capacities(p));
    }
  }

  // Enumerate possible sites once, then compact just the occupied springs
  // on the device at each substep. No force, event or geometry readback.
  void prepare_groups(const WorldState& state, const std::vector<CellId>& ids,
                      const std::vector<device::ExternalConstraint>& walls, const Adhesion& a) {
    params_.link_seed = a.seed;
    params_.link_strength = a.strength;
    params_.stiffness = a.stiffness;
    params_.force_scale = a.force_scale;
    params_.sites = a.sites;
    params_.reach = a.reach;
    params_.binding_rate = a.binding_rate;
    params_.unbinding_rate = a.unbinding_rate;
    groups_.assign(state.links().begin(), state.links().end());
    initial_groups_ = groups_.size();
    std::map<std::uint64_t, std::uint32_t> indices;
    for (std::uint32_t i = 0; i < constraint_count_; ++i)
      if (walls[i].id != params_.roof_id) indices.emplace(walls[i].id, i);
    if (a.binding_rate > 0) {
      for (std::uint32_t slot = 0; slot < cell_count_; ++slot)
        for (auto pole : {-1, 1})
          for (auto [id, wall] : indices) {
            (void)wall;
            auto key = [](const Link& l) { return std::tuple{l.cell, l.pole, l.surface}; };
            if (!std::ranges::binary_search(state.links(), std::tuple{ids[slot], pole, id}, {},
                                            key))
              groups_.push_back(Link{.cell = ids[slot], .pole = pole, .count = 0, .surface = id});
          }
    }
    if (groups_.size() >
        (std::numeric_limits<std::uint32_t>::max() - cell_count_ - 2 * touch_capacity()) / 3)
      throw std::overflow_error("too many possible attachment groups");
    params_.group_count = static_cast<std::uint32_t>(groups_.size());
    const auto size = std::max<std::size_t>(1, groups_.size());
    std::vector<device::ContactGroup> data(size);
    for (std::size_t i = 0; i < groups_.size(); ++i) {
      const auto& l = groups_[i];
      if (l.surface && !indices.contains(l.surface))
        throw std::invalid_argument("link requires an existing adhesive surface");
      if (l.count > a.sites)
        throw std::invalid_argument("attachment count exceeds available sites");
      data[i] = {{l.point.x, l.point.y, l.point.z, 0},
                 {l.binding.hazard, l.binding.threshold, l.release.hazard, l.release.threshold},
                 l.binding.events,
                 l.release.events,
                 state.cell(l.cell).slot,
                 l.surface ? indices.at(l.surface) : MS_STEP_NO_SECOND,
                 static_cast<float>(l.pole),
                 l.count};
    }
    upload(StepBuffer::groups, data);
    reserve<device::ContactGroup>(StepBuffer::trial_groups, size);
    reserve<std::uint32_t>(StepBuffer::group_counts, size);
    reserve<std::uint32_t>(StepBuffer::group_ends, size);
  }

  void finish_groups(WorldState& state, ContactDynamicsResult& result) {
    std::vector<device::ContactGroup> data(groups_.size());
    device_->download(StepBuffer::groups, data.data(), data.size() * sizeof(data[0]));
    for (std::size_t i = 0; i < data.size(); ++i) {
      auto& l = groups_[i];
      const auto& g = data[i];
      if (i < initial_groups_ && l.count) result.link_tensions.push_back(g.point.w);
      l.point = {g.point.x, g.point.y, g.point.z};
      l.tension = g.point.w;
      l.count = g.count;
      l.binding = {g.clocks.x, g.clocks.y, g.bindings};
      l.release = {g.clocks.z, g.clocks.w, g.releases};
    }
    std::erase_if(groups_, [](const Link& l) {
      return !l.count && (!l.surface || (l.binding.threshold == 0 && l.release.threshold == 0 &&
                                         !l.binding.events && !l.release.events));
    });
    state.set_links(std::move(groups_));
  }

  void scan(device::ContactStepParams p, std::uint32_t kind, std::uint32_t stage) {
    p = with_capacities(p);
    p.scan = kind;
    p.stage = stage;
    device_->scan(p);
  }

  void solve(const device::ContactStepParams& p) {
    device_->solve(with_capacities(p), rows_hint_);
    run(StepKernel::solve_finish, 1, p);
    run(StepKernel::solve_copy, row_capacity_, p);
  }

  // The contacts of the base (0) or trial (1) geometry within `margin`, into
  // the touches (0) or the found contacts (1) as `geometry` names.
  void detect(device::ContactStepParams p, std::uint32_t geometry, float margin,
              std::uint32_t stage) {
    p.geometry = geometry;
    p.output = geometry;
    p.margin = margin;
    run(StepKernel::detect_clear, std::max(bucket_count_, 1U), p);
    run(StepKernel::bounds, cell_count_, p);
    run(StepKernel::width, cell_count_, p);
    run(StepKernel::place, cell_count_, p);
    scan(p, MS_STEP_SCAN_BUCKETS, stage);
    run(StepKernel::grid_fill, cell_count_, p);
    run(StepKernel::candidate_count, cell_count_, p);
    scan(p, MS_STEP_SCAN_CANDIDATES, stage);
    run(StepKernel::candidate_fill, cell_count_, p);
    run(StepKernel::pair_count, candidate_capacity_, p);
    scan(p, MS_STEP_SCAN_PAIRS, stage);
    run(StepKernel::pair_fill, candidate_capacity_, p);
    if (constraint_count_ != 0) {
      run(StepKernel::wall_count, cell_count_ * constraint_count_, p);
      scan(p, MS_STEP_SCAN_WALLS, stage);
      run(StepKernel::wall_fill, cell_count_ * constraint_count_, p);
    }
    run(StepKernel::touches_total, 1, p);
    run(StepKernel::touches_fill, touch_capacity(), p);
  }

  // Files the rows by first cell and by the cells they touch, warm-starts
  // the first round's rows, and sets the solve's first step length.
  void index_rows(const device::ContactStepParams& p, bool warm_start) {
    run(StepKernel::rows_clear, cell_count_ + 1, p);
    run(StepKernel::keyed_count, row_capacity_, p);
    scan(p, MS_STEP_SCAN_KEYED, 0);
    run(StepKernel::keyed_fill, row_capacity_, p);
    run(StepKernel::keyed_sort, cell_count_, p);
    if (warm_start) {
      run(StepKernel::warm_start, row_capacity_, p);
      if (p.effective && link_count_ > 0) run(StepKernel::project_links, link_count_, p);
    }
    run(StepKernel::incidence_count, row_capacity_, p);
    scan(p, MS_STEP_SCAN_INCIDENCE, 0);
    run(StepKernel::incidence_fill, row_capacity_, p);
    run(StepKernel::incidence_sort, cell_count_, p);
    if (!p.effective && p.surface_friction > 0.0F) {
      run(StepKernel::surface, cell_count_, p);
    }
    run(StepKernel::row_bound, row_capacity_, p);
    run(StepKernel::solve_prepare, 1, p);
  }

  // Picard iteration on the resolved normal reactions. Only status crosses
  // the device boundary. Keep tangent rows in a replaceable suffix.
  void solve_slip(device::ContactStepParams p) {
    for (p.slip_iteration = 0;; ++p.slip_iteration) {
      run(StepKernel::slip_begin, 1, p);
      run(StepKernel::slip_count, row_capacity_, p);
      scan(p, MS_STEP_SCAN_SLIP, 0);
      const auto words = read_status();
      if (words[MS_STEP_FAILED] || words[MS_STEP_OVERFLOW] || !words[MS_STEP_SLIP_CHANGED]) return;
      if (p.slip_iteration == parameters_.max_refinements) {
        const std::uint32_t failure = MS_STEP_FAILED_SOLVE;
        upload_bytes(StepBuffer::status, &failure, sizeof(failure),
                     MS_STEP_FAILED * sizeof(failure));
        return;
      }
      const auto needed = words[MS_STEP_PRIMARY] + words[MS_STEP_TANGENTS];
      if (needed > row_capacity_) {
        row_capacity_ = grown(needed);
        reserve_rows(true);
      }
      run(StepKernel::slip_build, row_capacity_, p);
      run(StepKernel::slip_commit, 1, p);
      index_rows(p, false);
      solve(p);
    }
  }

  // Solves the round's rows, moves the cells, finds the contacts the move
  // leaves overlapping, and reads the round's status. A detection that runs
  // out of room runs again with more.
  [[nodiscard]] std::array<std::uint32_t, MS_STEP_WORDS> finish_round(
      const device::ContactStepParams& p) {
    solve(p);
    if (p.slip) solve_slip(p);
    run(StepKernel::move, cell_count_, p);
    run(StepKernel::move_check, 1, p);
    for (;;) {
      detect(p, 1, 0.0F, MS_STEP_STAGE_DETECT_TRIAL);
      run(StepKernel::overlap_flags, touch_capacity(), p);
      scan(p, MS_STEP_SCAN_FOUND, 0);
      if (p.group_count) run(StepKernel::group_trial, link_count_, p);
      auto words = read_status();
      check_drift(words);
      if (words[MS_STEP_SOLVE_ERROR] == MS_STEP_SOLVE_NO_DIAGONAL) {
        throw std::invalid_argument("contact system has no positive diagonal");
      }
      if (words[MS_STEP_OVERFLOW] != MS_STEP_STAGE_DETECT_TRIAL) {
        return words;
      }
      grow_detection(words);
      const std::uint32_t clear = 0;
      upload_bytes(StepBuffer::status, &clear, sizeof(clear), MS_STEP_OVERFLOW * sizeof(clear));
    }
  }

  void accept(const device::ContactStepParams& p) {
    run(StepKernel::accept, std::max(cell_count_ + 1, row_capacity_), p);
    if (p.group_count) run(StepKernel::group_accept, link_count_, p);
    run(StepKernel::accept_commit, 1, p);
  }

  void grow_detection(const std::array<std::uint32_t, MS_STEP_WORDS>& words) {
    if (words[MS_STEP_CANDIDATES] > candidate_capacity_) {
      candidate_capacity_ = grown(words[MS_STEP_CANDIDATES]);
    }
    if (words[MS_STEP_WALL_CONTACTS] > wall_capacity_) {
      wall_capacity_ = grown(words[MS_STEP_WALL_CONTACTS]);
    }
    reserve_detection();
    if (row_capacity_ < touch_capacity() + cell_count_ + 3 * link_count_) {
      row_capacity_ = grown(touch_capacity() + cell_count_ + 3 * link_count_);
      reserve_rows(true);
    }
  }

  static void check_drift(const std::array<std::uint32_t, MS_STEP_WORDS>& words) {
    if (words[MS_STEP_DRIFT_ERROR] != 0) {
      const std::array<std::uint32_t, 1> code{words[MS_STEP_DRIFT_ERROR]};
      detail::check_flow_drift_status(code);
    }
  }

  [[nodiscard]] std::array<std::uint32_t, MS_STEP_WORDS> read_status() {
    std::array<std::uint32_t, MS_STEP_WORDS> words{};
    device_->download(StepBuffer::status, words.data(), sizeof(words));
    return words;
  }

  template <typename T>
  void upload(StepBuffer buffer, const std::vector<T>& values) {
    upload_bytes(buffer, values.data(), values.size() * sizeof(T));
  }

  void upload_bytes(StepBuffer buffer, const void* data, std::size_t bytes,
                    std::size_t offset = 0) {
    device_->reserve(buffer, offset + bytes, true);
    device_->upload(buffer, data, bytes, offset);
  }

  template <typename T>
  void reserve(StepBuffer buffer, std::size_t count, bool preserve = false) {
    device_->reserve(buffer, std::max<std::size_t>(count, 1) * sizeof(T), preserve);
  }

  void reserve_cells() {
    const std::size_t cells = cell_count_;
    for (const auto buffer :
         {StepBuffer::base_centers, StepBuffer::base_axes, StepBuffer::trial_centers,
          StepBuffer::trial_axes, StepBuffer::cell_rates, StepBuffer::lower, StepBuffer::upper}) {
      reserve<device::float4>(buffer, cells);
    }
    reserve<std::uint8_t>(StepBuffer::fixed_cells, cells);
    reserve<std::uint64_t>(StepBuffer::ids, cells);
    reserve<device::ContactBodyData>(StepBuffer::bodies, cells);
    reserve<device::float4>(StepBuffer::fluid_drag, cells);
    reserve<float>(StepBuffer::crowding, cells);
    reserve<device::float4>(StepBuffer::fluid_given, cells);
    reserve<device::float2>(StepBuffer::roof, params_.roof_id ? cells : 1);
    reserve<device::float4>(StepBuffer::hydro, cells);
    reserve<float>(StepBuffer::drift, 6 * cells);
    reserve<device::ContactResponse>(StepBuffer::response, cells);
    reserve<device::ContactResponse>(StepBuffer::accepted_response, cells);
    reserve<device::uint4>(StepBuffer::coordinates, cells);
    for (const auto buffer :
         {StepBuffer::members, StepBuffer::candidate_counts, StepBuffer::candidate_ends,
          StepBuffer::keyed_counts, StepBuffer::keyed_cursors, StepBuffer::incidence_counts,
          StepBuffer::incidence_cursors}) {
      reserve<std::uint32_t>(buffer, cells);
    }
    for (const auto buffer : {StepBuffer::keyed_offsets, StepBuffer::incidence_offsets,
                              StepBuffer::remembered_offsets}) {
      reserve<std::uint32_t>(buffer, cells + 1);
    }
    for (const auto buffer :
         {StepBuffer::bucket_counts, StepBuffer::bucket_ends, StepBuffer::bucket_cursors}) {
      reserve<std::uint32_t>(buffer, bucket_count_);
    }
    reserve<std::uint32_t>(StepBuffer::wall_counts,
                           static_cast<std::size_t>(cell_count_) * constraint_count_);
    reserve<std::uint32_t>(StepBuffer::wall_ends,
                           static_cast<std::size_t>(cell_count_) * constraint_count_);
    reserve<device::ContactSolveState>(StepBuffer::solve_state, 1);
    reserve<std::uint32_t>(StepBuffer::status, MS_STEP_WORDS);
  }

  void reserve_detection() {
    reserve<device::uint2>(StepBuffer::candidates, candidate_capacity_);
    reserve<std::uint32_t>(StepBuffer::pair_counts, candidate_capacity_);
    reserve<std::uint32_t>(StepBuffer::pair_ends, candidate_capacity_);
    reserve<device::CellContactRecord>(StepBuffer::cell_records, 2 * candidate_capacity_);
    reserve<device::ExternalContactRecord>(StepBuffer::wall_records, wall_capacity_);
    const auto touches = touch_capacity();
    reserve<device::ContactTouch>(StepBuffer::touches, touches);
    reserve<device::ContactTouch>(StepBuffer::found, touches);
    reserve<std::uint32_t>(StepBuffer::found_flags, touches);
    reserve<std::uint32_t>(StepBuffer::found_ends, touches);
  }

  void reserve_rows(bool preserve) {
    const std::size_t rows = row_capacity_;
    reserve<device::ContactRowData>(StepBuffer::rows, rows, preserve);
    reserve<device::uint4>(StepBuffer::keys, rows, preserve);
    reserve<device::float4>(StepBuffer::slip_points, params_.slip ? rows : 1, preserve);
    reserve<std::uint32_t>(StepBuffer::slip_counts, params_.slip ? rows : 1, preserve);
    reserve<std::uint32_t>(StepBuffer::slip_ends, params_.slip ? rows : 1, preserve);
    reserve<float>(StepBuffer::multipliers, rows, preserve);
    reserve<float>(StepBuffer::multipliers_next, rows);
    // A row's gap, and the projected step it last took.
    reserve<float>(StepBuffer::gaps, 2 * rows);
    reserve<float>(StepBuffer::gaps_next, 2 * rows);
    reserve<device::float4>(StepBuffer::terms, rows);
    reserve<std::uint32_t>(StepBuffer::keyed_rows, rows, preserve);
    reserve<std::uint32_t>(StepBuffer::incidence_entries, 2 * rows);
    reserve<device::uint4>(StepBuffer::remembered_keys, rows, true);
    reserve<float>(StepBuffer::remembered_multipliers, rows, true);
    reserve<std::uint32_t>(StepBuffer::remembered_rows, rows, true);
  }

  detail::ContactStepDevice* device_;
  const ContactDynamicsParameters& parameters_;
  device::ContactStepParams params_{};
  std::vector<float> initial_lengths_;
  std::uint32_t cell_count_{0};
  std::uint32_t link_count_{0};
  std::vector<Link> groups_;
  std::size_t initial_groups_{0};
  std::uint32_t bucket_count_{0};
  std::uint32_t constraint_count_{0};
  std::uint32_t candidate_capacity_{0};
  std::uint32_t wall_capacity_{0};
  std::uint32_t row_capacity_{0};
  std::uint32_t rows_hint_{0};
};

}  // namespace

void validate_growth_load_response(const GrowthLoadResponse& response) {
  if (response.law > GrowthLoadLaw::linear) {
    throw std::invalid_argument("growth load law is invalid");
  }
  if (!std::isfinite(response.sensitivity) || response.sensitivity < 0.0F) {
    throw std::invalid_argument("growth load sensitivity must be finite and non-negative");
  }
  if (!std::isfinite(response.free_load) || !std::isfinite(response.stall_load) ||
      response.free_load < 0.0F || response.stall_load <= response.free_load) {
    throw std::invalid_argument(
        "growth stall load must be finite and exceed a finite, non-negative free load");
  }
}

float growth_load_factor(const GrowthLoadResponse& response, float load) {
  switch (response.law) {
    case GrowthLoadLaw::none:
      return 1.0F;
    case GrowthLoadLaw::exponential:
      return std::exp(-response.sensitivity * std::max(0.0F, load));
    case GrowthLoadLaw::linear:
      return std::clamp(
          1.0F - (load - response.free_load) / (response.stall_load - response.free_load), 0.0F,
          1.0F);
  }
  throw std::invalid_argument("growth load law is invalid");
}

void validate_adhesion(const Adhesion& adhesion) {
  const auto not_negative = [](float value) { return std::isfinite(value) && value >= 0.0F; };
  if (!not_negative(adhesion.strength) || !not_negative(adhesion.reach) ||
      !not_negative(adhesion.binding_rate) || !not_negative(adhesion.unbinding_rate) ||
      !not_negative(adhesion.force_scale)) {
    throw std::invalid_argument(
        "an adhesion's strength, reach, rates, and force scale must be finite and not negative");
  }
  if (!std::isfinite(adhesion.stiffness) || adhesion.stiffness <= 0.0F) {
    throw std::invalid_argument("an adhesion's stiffness must be finite and positive");
  }
  if (adhesion.sites == 0 || adhesion.sites > max_adhesion_sites) {
    throw std::invalid_argument("a pole holds at least one link and at most 65535");
  }
}

void validate_contact_dynamics_parameters(const ContactDynamicsParameters& parameters) {
  if (!(parameters.roof_modulus >= 0) ||
      !(parameters.roof_poisson_ratio > -1 && parameters.roof_poisson_ratio <= 0.5F) ||
      !(parameters.roof_footprint > 0) || !std::isfinite(parameters.roof_footprint) ||
      !std::isfinite(parameters.roof_friction) || parameters.roof_friction < 0 ||
      (parameters.roof_friction > 0 && parameters.roof_modulus == 0) ||
      (parameters.roof_modulus > 0 && parameters.mechanics_version != 2)) {
    throw std::invalid_argument("invalid elastic roof parameters or mechanics version");
  }
  if (!std::isfinite(parameters.pair_resistance) || parameters.pair_resistance < 0 ||
      (parameters.pair_resistance > 0 && parameters.mechanics_version != 2)) {
    throw std::invalid_argument(
        "pair resistance requires mechanics version 2 and a finite nonnegative value");
  }
  if (parameters.mechanics_version != 1 && parameters.mechanics_version != 2) {
    throw std::invalid_argument("unsupported mechanics version");
  }
  const auto positive = [](float value) { return std::isfinite(value) && value > 0.0F; };
  validate_adhesion(parameters.adhesion);
  if (!std::isfinite(parameters.surface_friction) || parameters.surface_friction < 0.0F) {
    throw std::invalid_argument("surface friction must be finite and not negative");
  }
  if (!positive(parameters.viscosity)) {
    throw std::invalid_argument("contact dynamics viscosity must be finite and positive");
  }
  if (!std::ranges::all_of(parameters.crowding,
                           [](float value) { return std::isfinite(value) && value >= 0.0F; })) {
    throw std::invalid_argument("the crowding of a cell must be finite and not negative");
  }
  if (!(parameters.axial_stiffness > 0.0F)) {
    throw std::invalid_argument("the axial stiffness of a cell must be positive");
  }
  if (!positive(parameters.contact_stiffness) || !positive(parameters.wall_stiffness)) {
    throw std::invalid_argument("contact and wall stiffness must be finite and positive");
  }
  if (!positive(parameters.overlap_tolerance)) {
    throw std::invalid_argument("contact overlap tolerance must be finite and positive");
  }
  if (!std::isfinite(parameters.candidate_margin) || parameters.candidate_margin < 0.0F) {
    throw std::invalid_argument("contact candidate margin must be finite and non-negative");
  }
  if (!positive(parameters.max_overlap_recovery)) {
    throw std::invalid_argument("contact overlap recovery must be finite and positive");
  }
  if (!positive(parameters.max_growth_fraction)) {
    throw std::invalid_argument("contact growth fraction must be finite and positive");
  }
  if (parameters.max_iterations == 0) {
    throw std::invalid_argument("contact dynamics iteration limit must be positive");
  }
  validate_growth_load_response(parameters.growth);
}

void validate_contact_system(const ContactSystem& system) {
  if (!std::isfinite(system.dt) || system.dt <= 0.0F) {
    throw std::invalid_argument("contact system time step must be finite and positive");
  }
  validate_growth_load_response(system.growth);
  for (const auto& body : system.bodies) {
    if (!finite(body.axis) || !std::isfinite(body.translational_mobility) ||
        !std::isfinite(body.transverse_mobility) || !std::isfinite(body.axial_mobility) ||
        !std::isfinite(body.length_rate) ||
        !std::ranges::all_of(body.drift, [](float value) { return std::isfinite(value); }) ||
        !std::isfinite(body.axial_translational_mobility) || body.translational_mobility < 0.0F ||
        body.translational_mobility + body.axial_translational_mobility < 0.0F ||
        body.transverse_mobility < 0.0F || body.axial_mobility < 0.0F) {
      throw std::invalid_argument("contact body is invalid");
    }
  }
  for (const auto& row : system.rows) {
    if (row.first_slot >= system.bodies.size() ||
        (row.second_slot != invalid_slot && row.second_slot >= system.bodies.size())) {
      throw std::invalid_argument("contact row slot is out of range");
    }
    auto valid = std::isfinite(row.offset) && std::isfinite(row.compliance) &&
                 row.compliance >= 0.0F && std::isfinite(row.first_length_lever) &&
                 std::isfinite(row.second_length_lever) && row.lower <= 0.0F && row.upper >= 0.0F;
    for (std::size_t index = 0; index < row.first_jacobian.size(); ++index) {
      valid = valid && std::isfinite(row.first_jacobian[index]) &&
              std::isfinite(row.second_jacobian[index]);
    }
    if (!valid) {
      throw std::invalid_argument("contact row is invalid");
    }
  }
}

namespace detail {

ContactDynamicsResult advance_contact_dynamics(
    WorldState& state, const ConstraintSet& constraints, ComputeBackend& backend, float dt,
    const ContactDynamicsParameters& parameters, const ContactParameters& contact_parameters,
    const ConstraintContactParameters& constraint_parameters, const ContactDrift& drift) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("time step must be finite and non-negative");
  }
  validate_contact_dynamics_parameters(parameters);
  validate_contact_parameters(contact_parameters);
  validate_constraint_contact_parameters(constraint_parameters);
  state.validate();

  ContactDynamicsResult result;
  result.center_velocities.resize(state.size());
  result.hydrodynamic_forces.resize(state.size());
  result.fluid_drags.resize(state.size());
  result.axial_loads.assign(state.size(), 0.0F);
  result.length_increments.assign(state.size(), 0.0F);
  result.rest_length_increments.assign(state.size(), 0.0F);
  if (state.empty() || dt == 0.0F) {
    return result;
  }

  // The state holds the step's starting geometry until the step succeeds.
  ResidentStep step(backend, state, constraints, parameters, contact_parameters,
                    constraint_parameters, drift, dt);
  // The first substep is as long as the growth and drift bounds allow.
  const auto pieces = step.pieces(dt, drift.travel_limit);
  if (!std::isfinite(pieces)) {
    throw std::runtime_error("contact dynamics growth per step is not finite");
  }
  const auto longest = dt / pieces;
  const auto shortest = std::ldexp(longest, -static_cast<int>(parameters.max_step_halvings));

  auto remaining = static_cast<double>(dt);
  auto length = longest;
  // The longest substep this step has taken. A longer one is untried.
  auto proven = 0.0F;
  while (remaining > 0.0) {
    // A final piece within rounding of the remainder takes all of it.
    const bool final_piece = static_cast<double>(length) >= remaining * (1.0 - 1.0e-6);
    if (final_piece) {
      length = static_cast<float>(remaining);
    }
    const auto attempt = step.attempt(length, length > proven);
    result.report.iterations += attempt.iterations;
    if (attempt.event_dt > 0) {
      length = attempt.event_dt;
      continue;
    }
    if (!attempt.accepted) {
      // Rotation is close to proportional to the length of a substep, so an
      // attempt that turned a cell too far is retried at the length that
      // brings the turn within the planned rotation, not merely at half.
      const auto excess = attempt.rotation / planned_substep_rotation;
      const auto halvings =
          excess > 2.0F ? static_cast<std::uint32_t>(std::ceil(std::log2(excess))) : 1U;
      const auto failed = length;
      length = std::ldexp(length, -static_cast<int>(std::min<std::uint32_t>(halvings, 64)));
      result.report.halvings += halvings;
      if (length < shortest) {
        throw std::runtime_error("contact dynamics did not resolve the contacts of a substep of " +
                                 std::to_string(failed));
      }
      continue;
    }
    if (remaining - static_cast<double>(length) == remaining)
      throw std::runtime_error("attachment event time below step resolution");
    // Rounding a double remainder to the device duration can leave a
    // positive sliver below one float ulp. It is part of this last solve.
    remaining = final_piece ? 0.0 : remaining - static_cast<double>(length);
    proven = std::max(proven, length);
    ++result.report.substeps;
    result.report.refinements += attempt.refinements;
    result.report.max_rows = std::max<std::size_t>(result.report.max_rows, attempt.rows);
    result.report.max_overlap = attempt.max_overlap;
    // A substep that settled in few rounds has room to lengthen, unless
    // doubling it would turn a cell further than planned.
    if (attempt.refinements <= easy_refinements &&
        2.0F * attempt.rotation <= planned_substep_rotation) {
      length = std::min(longest, length * 2.0F);
    }
  }
  step.finish(state, result);
  return result;
}

}  // namespace detail
}  // namespace microsimulator

#include "microsimulator/contact_dynamics.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include "core/cell_contact_plan.hpp"
#include "core/contact_detection.hpp"
#include "core/contact_step_device.hpp"
#include "core/contact_stepper.hpp"
#include "core/external_contact_plan.hpp"
#include "core/links.hpp"
#include "core/shared_constants.hpp"
#include "microsimulator/signals.hpp"

namespace microsimulator {
namespace {

// The device kernels select the growth load law by these codes.
static_assert(static_cast<std::uint32_t>(GrowthLoadLaw::none) == shared::growth_load_law_none);
static_assert(static_cast<std::uint32_t>(GrowthLoadLaw::exponential) ==
              shared::growth_load_law_exponential);
static_assert(static_cast<std::uint32_t>(GrowthLoadLaw::linear) == shared::growth_load_law_linear);

// The solve converges to this fraction of the overlap tolerance, which leaves
// the rest for the error of moving the cells along a linearized gap.
constexpr float solve_tolerance_fraction = 0.9F;
// Fraction of the load scale of the growth response that the solve may leave
// as an error of a contact force.
constexpr float solve_load_fraction = 0.05F;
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
// Pairs and walls closer than this enter the solve as candidate rows, which
// takes in every pair that pulls at each other.
constexpr float candidate_margin = shared::cohesion_reach;
// The stiffness of a joint between two cells of a chain, as a share of a
// contact's. The joint and the contact of the two caps beside it work against
// each other, and the stiffer the joint, the more iterations that takes.
constexpr float joint_stiffness = 0.1F;
// Existing overlap that a pair free to move recovers per substep at most. A
// pair that cannot move is pressed apart with the full contact force of its
// overlap.
constexpr float max_overlap_recovery = 0.05F;
// Elongation of one cell end per substep at most, in cell radii.
constexpr float max_growth_fraction = 0.25F;
// Rounds that append rows for the overlaps a solve leaves before a substep is
// halved, and the halvings of the first substep before the step fails.
constexpr std::uint32_t max_refinements = 10;
constexpr std::uint32_t max_step_halvings = 12;

using detail::grown;
using detail::StepBuffer;
using detail::StepKernel;

// The load over which the growth response changes, or infinity where growth
// does not respond to load.
[[nodiscard]] float growth_load_scale(const GrowthLoadResponse& growth) {
  if (growth.law == GrowthLoadLaw::linear && growth.stall_load > growth.free_load) {
    return growth.stall_load - growth.free_load;
  }
  if (growth.law == GrowthLoadLaw::exponential && growth.sensitivity > 0.0F) {
    return 1.0F / growth.sensitivity;
  }
  return std::numeric_limits<float>::infinity();
}

// The overlap accepted at the end of a substep. An overlap of e that a jammed
// pair cannot recover stays as a contact force of e * stiffness. Where growth
// responds to load, the tolerance is therefore held to the overlap that a
// small fraction of the load scale of that response presses into a contact.
[[nodiscard]] float effective_overlap_tolerance(const ContactDynamicsParameters& parameters) {
  return std::min(parameters.overlap_tolerance, load_resolution_fraction *
                                                    growth_load_scale(parameters.growth) /
                                                    parameters.contact_stiffness);
}

// The residual that a solve converges to. It is an error of e * stiffness in a
// contact force, and largest at the stiffer of the cells and the walls.
[[nodiscard]] float solve_tolerance(const ContactDynamicsParameters& parameters) {
  return std::min(solve_tolerance_fraction * effective_overlap_tolerance(parameters),
                  solve_load_fraction * growth_load_scale(parameters.growth) /
                      std::max(parameters.contact_stiffness, parameters.wall_stiffness));
}

[[nodiscard]] float word_float(std::uint32_t word) {
  return std::bit_cast<float>(word);
}

// What an attempt at a substep came to. `rotation` is the largest angle any
// cell turned through in the last move the attempt tried, which is what the
// next attempt's length is planned from.
struct Attempt {
  bool accepted{false};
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
class ResidentStep : private detail::ContactDetection {
 public:
  ResidentStep(ComputeBackend& backend, const WorldState& state, const ConstraintSet& constraints,
               const ContactDynamicsParameters& parameters, const detail::ContactDrift& drift,
               float dt)
      : ResidentStep(backend, state, detail::plan_cell_contacts(state),
                     detail::plan_external_contacts(state, constraints, {}), parameters, drift,
                     dt) {
  }

  // The number of pieces the step's growth, swimming and drift bound it to.
  [[nodiscard]] float pieces(float dt, float travel_limit) {
    if (params.has_drift != 0) {
      auto p = params;
      p.drift.dt = 0.0F;
      run(StepKernel::drift, cell_count_, p);
    }
    run(StepKernel::begin_bounds, cell_count_, params);
    const auto words = read_status();
    check_drift(words);
    const auto growth = word_float(words[MS_STEP_GROWTH]);
    // A cell swims no farther than its radius in a substep, so that it cannot
    // pass through another between two detections.
    auto pieces = std::max({1.0F, std::ceil(growth / max_growth_fraction),
                            std::ceil(word_float(words[MS_STEP_SWUM]))});
    if (params.has_drift != 0 && travel_limit > 0.0F) {
      const auto speed = word_float(words[MS_STEP_DRIFT_SPEED]);
      pieces = std::max(pieces, std::ceil(speed * dt / travel_limit));
    }
    return pieces;
  }

  // One attempt at a substep of length `dt` from the base geometry. With
  // `probe`, an attempt whose cells turn too far is given up after the first
  // few solver iterations rather than solved to the end and then discarded.
  [[nodiscard]] Attempt attempt(float dt, bool probe) {
    auto p = params;
    p.dt = dt;
    p.solve.dt = dt;
    p.drift.dt = dt;
    p.round = 0;
    const auto probing = probe && parameters_.max_iterations > rotation_probe_iterations;
    Status words{};
    // A first round that runs out of room runs again whole: nothing it
    // changed is an input to it.
    for (;;) {
      run(StepKernel::substep_begin, 1, p);
      run(StepKernel::round_begin, 1, p);
      if (p.has_drift != 0) {
        run(StepKernel::drift, cell_count_, p);
      }
      run(StepKernel::bodies, cell_count_, p);
      detect(p, 0, candidate_margin, MS_STEP_STAGE_DETECT_BASE);
      run(StepKernel::rows_build, touch_capacity(), with_capacities(p));
      run(StepKernel::link_rows, 3 * link_count_, with_capacities(p));
      run(StepKernel::rows_commit, 1, p);
      if (spring_count_) device->spring_rows(parameters_.cell_springs, tensions_);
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
      if (words[MS_STEP_FAILED] != 0 || words[MS_STEP_CROSSED] != 0) {
        return result;
      }
      rows_hint_ = words[MS_STEP_ROWS];
      if (words[MS_STEP_OVERLAPPING] == 0) {
        result.accepted = true;
        result.refinements = refinement;
        result.rows = words[MS_STEP_ROWS];
        result.max_overlap = word_float(words[MS_STEP_MAX_OVERLAP]);
        accept(p);
        return result;
      }
      if (refinement == max_refinements) {
        return result;
      }
      // The next round appends a row for each overlapping contact and solves
      // again from the multipliers the last solve reached.
      p.round = refinement + 1;
      if (words[MS_STEP_ROWS] + words[MS_STEP_OVERLAPPING] > row_capacity) {
        row_capacity = grown(words[MS_STEP_ROWS] + words[MS_STEP_OVERLAPPING]);
        reserve_rows(true);
      }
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
    // One array takes most downloads in turn. In a large colony, the first
    // touch of a new array costs more than the copy into it.
    std::vector<device::float4> values(cell_count_);
    const auto fetch = [&](StepBuffer buffer, auto& into) {
      device->download(buffer, into.data(), into.size() * sizeof(into[0]));
    };
    fetch(StepBuffer::hydro, values);
    for (std::size_t slot = 0; slot < cell_count_; ++slot) {
      result.hydrodynamic_forces[slot] = {values[slot].x, values[slot].y, values[slot].z};
    }
    fetch(StepBuffer::fluid_drag, values);
    for (std::size_t slot = 0; slot < cell_count_; ++slot) {
      result.fluid_drags[slot] = {values[slot].x, values[slot].y};
    }
    fetch(StepBuffer::cell_rates, values);
    std::vector<float> compressions(cell_count_);
    for (std::size_t slot = 0; slot < cell_count_; ++slot) {
      compressions[slot] = values[slot].z;
      result.rest_length_increments[slot] = values[slot].w;
    }
    state.set_compressions(compressions);
    result.cell_tensions = std::move(tensions_);
    std::vector<device::ContactResponse> response(cell_count_);
    fetch(StepBuffer::accepted_response, response);
    for (std::size_t slot = 0; slot < cell_count_; ++slot) {
      const auto& linear = response[slot].linear_length;
      result.center_velocities[slot] = {linear.x, linear.y, linear.z};
      result.axial_loads[slot] = response[slot].rotation.w;
    }
    std::vector<device::float4> axes(cell_count_);
    fetch(StepBuffer::base_axes, axes);
    fetch(StepBuffer::base_centers, values);
    for (std::size_t slot = 0; slot < cell_count_; ++slot) {
      result.length_increments[slot] = values[slot].w - initial_lengths_[slot];
    }
    state.set_geometry(values, axes);
    device->held_cells = state.geometry_revision();
    std::vector<float> tensions(link_count_, 0.0F);
    if (link_count_ != 0) {
      device->download(StepBuffer::link_tension, tensions.data(), tensions.size() * sizeof(float));
    }
    const auto joints = tensions.end() - static_cast<std::ptrdiff_t>(state.joints().size());
    result.link_tensions.assign(tensions.begin(), joints);
    result.joint_tensions.assign(joints, tensions.end());
  }

 private:
  ResidentStep(ComputeBackend& backend, const WorldState& state,
               const detail::CellContactPlan& cells, const detail::ExternalContactPlan& walls,
               const ContactDynamicsParameters& parameters, const detail::ContactDrift& drift,
               float dt)
      : ContactDetection(backend.contact_step_device(), cells.cell_count, cells.bucket_count,
                         walls.constraint_count),
        parameters_(parameters),
        cell_count_(cells.cell_count) {
    tensions_.resize(parameters.cell_springs.size());
    spring_count_ = static_cast<std::uint32_t>(tensions_.size());
    row_capacity =
        grown(spring_count_ + 2 * touch_capacity() + cell_count_ +
              3 * static_cast<std::uint32_t>(state.links().size() + state.joints().size()));
    rows_hint_ = 4 * cell_count_;

    params.every_face = 1;
    params.contact_compliance = 1.0F / parameters.contact_stiffness;
    params.wall_compliance = 1.0F / parameters.wall_stiffness;
    params.recovery = max_overlap_recovery;
    params.tolerance = effective_overlap_tolerance(parameters);
    params.max_rotation = maximum_substep_rotation;
    params.step_dt = dt;
    params.surface_friction = parameters.surface_friction;
    params.viscosity = parameters.viscosity;
    if (!parameters.cell_viscosities.empty() && parameters.cell_viscosities.size() != cell_count_)
      throw std::invalid_argument("expected one local viscosity per cell");
    device->local_viscosities(parameters.cell_viscosities);
    params.axial_compliance = 1.0F / parameters.axial_stiffness;
    params.max_iterations = parameters.max_iterations;
    params.solve.tolerance = solve_tolerance(parameters);
    params.solve.floor_limit = params.tolerance;
    // Resolve the smallest breaking extension even at the rounding floor.
    for (const auto& spring : parameters.cell_springs) {
      const float extension = spring.strength / spring.stiffness;
      params.solve.tolerance = std::min(params.solve.tolerance, 0.00025F * extension);
      params.solve.floor_limit = std::min(params.solve.floor_limit, 0.001F * extension);
    }
    params.solve.law = static_cast<std::uint32_t>(parameters.growth.law);
    params.solve.sensitivity = parameters.growth.sensitivity;
    params.solve.free_load = parameters.growth.free_load;
    params.solve.stall_load = parameters.growth.stall_load;

    if (!parameters.swim_speeds.empty() && parameters.swim_speeds.size() != cell_count_) {
      throw std::invalid_argument("the swimming speeds must hold one value per cell slot");
    }
    const auto geometry = state.geometry_state();
    const auto attributes = state.cell_attributes();
    const auto compressions = state.compressions();
    std::vector<device::float4> rates(std::max<std::size_t>(cell_count_, 1));
    std::vector<std::uint8_t> fixed(rates.size(), 0);
    for (std::size_t slot = 0; slot < cell_count_; ++slot) {
      // A cell elongates as it does at its length at rest as the step begins.
      rates[slot] = {
          elongation_rate(attributes.growth_rates[slot],
                          geometry.lengths[slot] + compressions[slot], geometry.radii[slot]),
          parameters.swim_speeds.empty() ? 0.0F : parameters.swim_speeds[slot], compressions[slot],
          0.0F};
      fixed[slot] = attributes.fixed[slot] != 0 ? 1 : 0;
    }
    initial_lengths_.assign(geometry.lengths.begin(), geometry.lengths.end());

    reserve_cells();
    reserve_touches();
    reserve_rows(false);
    load_cells(state);
    // Accepted substeps move the base geometry away from the state's.
    device->held_cells.reset();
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
      params.has_fluid = 1;
    }
    upload(StepBuffer::fluid_given, fluid_given);
    // The table is validated to be square.
    params.strain_count = static_cast<std::uint32_t>(
        std::lround(std::sqrt(static_cast<double>(parameters.holds.size()))));
    std::vector<std::uint32_t> strains(rates.size(), 0);
    if (params.strain_count != 0) {
      for (std::size_t slot = 0; slot < cell_count_; ++slot) {
        const auto type = attributes.cell_types[slot];
        if (type < 0 || static_cast<std::uint32_t>(type) >= params.strain_count) {
          throw std::invalid_argument("a cell's type has no place in the table of holds");
        }
        strains[slot] = static_cast<std::uint32_t>(type);
      }
    }
    upload(StepBuffer::strains, strains);
    upload(StepBuffer::holds,
           parameters.holds.empty() ? std::vector<float>(1, 0.0F) : parameters.holds);
    upload(StepBuffer::constraints, walls.constraints);
    // Each link group is a spring whose stiffness and strength are those of
    // its links together. Links of no strength hold nothing and make no rows.
    const auto held = parameters.adhesion.strength > 0.0F || !parameters.wall_materials.empty()
                          ? state.links()
                          : std::span<const Link>{};
    const auto joints = state.joints();
    link_count_ = static_cast<std::uint32_t>(held.size() + joints.size());
    std::vector<device::ContactLinkData> links(std::max<std::size_t>(link_count_, 1));
    for (std::size_t index = 0; index < held.size(); ++index) {
      const auto& link = held[index];
      const auto count = static_cast<float>(link.count);
      const auto& rule =
          link.material ? parameters.wall_materials.at(link.material - 1) : parameters.adhesion;
      links[index] = {
          .point = {link.point.x, link.point.y, link.point.z, static_cast<float>(link.material)},
          .slot = state.cell(link.cell).slot,
          .pole = static_cast<float>(link.pole),
          .compliance = 1.0F / (count * rule.stiffness),
          .lower = -count * rule.strength,
          .next = MS_STEP_NO_SECOND,
          .padding = {},
      };
    }
    // The joints of chains go after the links.
    for (std::size_t index = 0; index < joints.size(); ++index) {
      const auto& joint = joints[index];
      links[held.size() + index] = {
          .point = {},
          .slot = state.cell(joint.cell).slot,
          .pole = 1.0F,
          .compliance = 1.0F / (joint_stiffness * parameters.contact_stiffness),
          .lower = -std::numeric_limits<float>::infinity(),
          .next = state.cell(joint.next).slot,
          .padding = {},
      };
    }
    upload(StepBuffer::links, links);
    upload(StepBuffer::link_tension, std::vector<float>(links.size(), 0.0F));
    params.link_count = link_count_;
    if (drift.grid != nullptr) {
      const auto& spec = drift.grid->spec();
      if (spec.site_count() > std::numeric_limits<std::uint32_t>::max() / 4) {
        throw std::overflow_error("flow drift exceeds the uint32 index space");
      }
      const auto& field = spec.velocity_field.value();
      params.has_drift = 1;
      params.drift.shape = {spec.shape.x, spec.shape.y, spec.shape.z,
                            spec.has_obstacles() ? 1U : 0U};
      params.drift.origin = {spec.origin.x, spec.origin.y, spec.origin.z, 0.0F};
      params.drift.spacing = {spec.spacing.x, spec.spacing.y, spec.spacing.z, 0.0F};
      if (device->held_field != drift.grid->revision()) {
        device->held_field.reset();
        upload(StepBuffer::solid,
               spec.obstacles.empty() ? std::vector<std::uint8_t>(1, 0) : spec.obstacles);
        upload(StepBuffer::x_faces, field.x_faces);
        upload(StepBuffer::y_faces, field.y_faces);
        upload(StepBuffer::z_faces, field.z_faces);
        device->held_field = drift.grid->revision();
      }
    } else {
      device->held_field.reset();
      const std::array<std::uint8_t, 1> none{};
      const std::array<float, 1> zero{};
      upload_bytes(StepBuffer::solid, none.data(), sizeof(none));
      upload_bytes(StepBuffer::x_faces, zero.data(), sizeof(zero));
      upload_bytes(StepBuffer::y_faces, zero.data(), sizeof(zero));
      upload_bytes(StepBuffer::z_faces, zero.data(), sizeof(zero));
    }
  }

  void solve(const device::ContactStepParams& p) {
    device->solve(with_capacities(p), rows_hint_);
    run(StepKernel::solve_finish, 1, p);
    run(StepKernel::solve_copy, row_capacity, p);
  }

  // The contacts of the base (0) or trial (1) geometry within `margin`, into
  // the touches (0) or the found contacts (1) as `geometry` names.
  void detect(device::ContactStepParams p, std::uint32_t geometry, float margin,
              std::uint32_t stage) {
    p.geometry = geometry;
    p.output = geometry;
    p.margin = margin;
    run(StepKernel::detect_clear, p.bucket_count, p);
    find_cells(p, stage);
    find_walls(p, stage);
    run(StepKernel::touches_total, 1, p);
    run(StepKernel::touches_fill, touch_capacity(), p);
  }

  // Files the rows by first cell and by the cells they touch, warm-starts
  // the first round's rows, and sets the solve's first step length.
  void index_rows(const device::ContactStepParams& p, bool warm_start) {
    run(StepKernel::rows_clear, cell_count_ + 1, p);
    run(StepKernel::keyed_count, row_capacity, p);
    scan(p, MS_STEP_SCAN_KEYED, 0);
    run(StepKernel::keyed_fill, row_capacity, p);
    run(StepKernel::keyed_sort, cell_count_, p);
    if (warm_start) {
      run(StepKernel::warm_start, row_capacity, p);
      if (link_count_ > 0) {
        run(StepKernel::limit_links, link_count_, p);
      }
    }
    run(StepKernel::incidence_count, row_capacity, p);
    scan(p, MS_STEP_SCAN_INCIDENCE, 0);
    run(StepKernel::incidence_fill, row_capacity, p);
    run(StepKernel::incidence_sort, cell_count_, p);
    if (p.surface_friction > 0.0F) {
      run(StepKernel::surface, cell_count_, p);
    }
    run(StepKernel::row_bound, row_capacity, p);
    run(StepKernel::solve_prepare, 1, p);
  }

  // Solves the round's rows, moves the cells, finds the contacts the move
  // leaves overlapping, and reads the round's status. A detection that runs
  // out of room runs again with more.
  [[nodiscard]] Status finish_round(const device::ContactStepParams& p) {
    solve(p);
    run(StepKernel::move, cell_count_, p);
    run(StepKernel::move_check, 1, p);
    for (;;) {
      detect(p, 1, 0.0F, MS_STEP_STAGE_DETECT_TRIAL);
      run(StepKernel::overlap_flags, touch_capacity(), p);
      scan(p, MS_STEP_SCAN_FOUND, 0);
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
    run(StepKernel::accept, std::max(cell_count_ + 1, row_capacity), p);
    run(StepKernel::accept_commit, 1, p);
    if (spring_count_) device->accept_springs(tensions_);
  }

  void grow_detection(const Status& words) {
    grow(words);
    reserve_touches();
    const auto required = touch_capacity() + cell_count_ + 3 * link_count_ + spring_count_;
    if (row_capacity < required) {
      row_capacity = grown(required);
      reserve_rows(true);
    }
  }

  static void check_drift(const Status& words) {
    if (words[MS_STEP_DRIFT_ERROR] != 0) {
      throw std::invalid_argument("cell direction must be finite and non-zero");
    }
  }

  void reserve_cells() {
    const std::size_t cells = cell_count_;
    for (const auto buffer :
         {StepBuffer::trial_centers, StepBuffer::trial_axes, StepBuffer::cell_rates}) {
      reserve<device::float4>(buffer, cells);
    }
    reserve<std::uint8_t>(StepBuffer::fixed_cells, cells);
    reserve<device::ContactBodyData>(StepBuffer::bodies, cells);
    reserve<device::float4>(StepBuffer::fluid_drag, cells);
    reserve<float>(StepBuffer::crowding, cells);
    reserve<device::float4>(StepBuffer::fluid_given, cells);
    reserve<device::float4>(StepBuffer::hydro, cells);
    reserve<float>(StepBuffer::drift, 6 * cells);
    reserve<device::ContactResponse>(StepBuffer::response, cells);
    reserve<device::ContactResponse>(StepBuffer::accepted_response, cells);
    for (const auto buffer : {StepBuffer::keyed_counts, StepBuffer::keyed_cursors,
                              StepBuffer::incidence_counts, StepBuffer::incidence_cursors}) {
      reserve<std::uint32_t>(buffer, cells);
    }
    for (const auto buffer : {StepBuffer::keyed_offsets, StepBuffer::incidence_offsets,
                              StepBuffer::remembered_offsets}) {
      reserve<std::uint32_t>(buffer, cells + 1);
    }
    reserve<device::ContactSolveState>(StepBuffer::solve_state, 1);
  }

  void reserve_touches() {
    const auto touches = touch_capacity();
    reserve<device::ContactTouch>(StepBuffer::touches, touches);
    reserve<device::ContactTouch>(StepBuffer::found, touches);
    reserve<std::uint32_t>(StepBuffer::found_flags, touches);
    reserve<std::uint32_t>(StepBuffer::found_ends, touches);
  }

  void reserve_rows(bool preserve) {
    const std::size_t rows = row_capacity;
    reserve<device::ContactRowData>(StepBuffer::rows, rows, preserve);
    reserve<device::uint4>(StepBuffer::keys, rows, preserve);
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

  const ContactDynamicsParameters& parameters_;
  std::vector<float> initial_lengths_;
  std::uint32_t cell_count_{0};
  std::vector<float> tensions_;
  std::uint32_t spring_count_{0};
  std::uint32_t link_count_{0};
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
  if (!std::ranges::all_of(parameters.joint_strengths, [](float strength) {
        return std::isfinite(strength) && strength >= 0.0F;
      })) {
    throw std::invalid_argument("the strength of a joint must be finite and not negative");
  }
  const auto& holds = parameters.holds;
  const auto strains =
      static_cast<std::size_t>(std::lround(std::sqrt(static_cast<double>(holds.size()))));
  if (strains * strains != holds.size()) {
    throw std::invalid_argument("the holds of cells on each other must form a square table");
  }
  for (std::size_t first = 0; first < strains; ++first) {
    for (std::size_t second = 0; second < strains; ++second) {
      const auto hold = holds[(first * strains) + second];
      if (!std::isfinite(hold) || hold < 0.0F || hold != holds[(second * strains) + first]) {
        throw std::invalid_argument(
            "the holds of cells on each other must be finite, not negative, and mutual");
      }
      if (hold >= parameters.contact_stiffness * candidate_margin) {
        throw std::invalid_argument(
            "cells hold on to each other harder than a contact can pull: the force must stay "
            "below 0.1 of the contact stiffness");
      }
    }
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
  if (parameters.max_iterations == 0) {
    throw std::invalid_argument("contact dynamics iteration limit must be positive");
  }
  validate_growth_load_response(parameters.growth);
}

namespace detail {

ContactDynamicsResult advance_contact_dynamics(WorldState& state, const ConstraintSet& constraints,
                                               ComputeBackend& backend, float dt,
                                               const ContactDynamicsParameters& parameters,
                                               const ContactDrift& drift) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("time step must be finite and non-negative");
  }
  validate_contact_dynamics_parameters(parameters);
  for (const auto& s : parameters.cell_springs) {
    if (s.first >= state.size() || s.second >= state.size() || s.first == s.second ||
        !(std::abs(s.first_fraction) <= 0.5F && std::abs(s.second_fraction) <= 0.5F &&
          s.rest >= 0 && s.stiffness > 0 && s.strength > 0 && std::isfinite(s.rest) &&
          std::isfinite(s.stiffness) && std::isfinite(s.strength))) {
      throw std::invalid_argument("invalid cell spring");
    }
  }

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
  ResidentStep step(backend, state, constraints, parameters, drift, dt);
  // The first substep is as long as the growth, swimming and drift bounds allow.
  const auto pieces = step.pieces(dt, drift.travel_limit);
  if (!std::isfinite(pieces)) {
    throw std::runtime_error("contact dynamics growth per step is not finite");
  }
  const auto longest = dt / pieces;
  const auto shortest = std::ldexp(longest, -static_cast<int>(max_step_halvings));

  auto remaining = static_cast<double>(dt);
  auto length = longest;
  // The longest substep this step has taken. A longer one is untried.
  auto proven = 0.0F;
  while (remaining > 0.0) {
    // A final piece within rounding of the remainder takes all of it.
    if (static_cast<double>(length) >= remaining * (1.0 - 1.0e-6)) {
      length = static_cast<float>(remaining);
    }
    const auto attempt = step.attempt(length, length > proven);
    result.report.iterations += attempt.iterations;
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
                                 std::to_string(failed) +
                                 (parameters.holds.empty()
                                      ? ""
                                      : "; cells that hold on to each other may need a more "
                                        "viscous fluid or less force"));
      }
      continue;
    }
    remaining -= static_cast<double>(length);
    proven = std::max(proven, length);
    ++result.report.substeps;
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

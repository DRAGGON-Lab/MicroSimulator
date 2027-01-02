#include "core/simulation.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <stdexcept>
#include <tuple>

#include "core/contact_detection.hpp"
#include "core/contact_stepper.hpp"
#include "core/fluid_contact.hpp"
#include "core/links.hpp"
#include "core/matrix.hpp"
#include "core/step_rollback.hpp"

namespace microsimulator {
namespace {

const SimulationCheckpoint& validated_checkpoint(const SimulationCheckpoint& checkpoint) {
  checkpoint.validate();
  return checkpoint;
}

}  // namespace

std::unique_ptr<ComputeBackend> make_compute_backend(BackendKind kind, std::uint32_t device_index) {
  switch (kind) {
    case BackendKind::cpu:
      return make_cpu_backend(device_index);
    case BackendKind::metal:
#if MICROSIMULATOR_HAS_METAL
      return make_metal_backend(device_index);
#else
      throw std::runtime_error("Metal backend is not implemented in this build");
#endif
    case BackendKind::cuda:
#if MICROSIMULATOR_HAS_CUDA
      return make_cuda_backend(device_index);
#else
      throw std::runtime_error("CUDA backend is not implemented in this build");
#endif
  }
  throw std::runtime_error("unknown compute backend");
}

std::size_t backend_device_count(BackendKind kind) noexcept {
  if (kind == BackendKind::cpu) {
    return 1;
  }
#if MICROSIMULATOR_HAS_METAL
  if (kind == BackendKind::metal) {
    return metal_backend_device_count();
  }
#endif
#if MICROSIMULATOR_HAS_CUDA
  if (kind == BackendKind::cuda) {
    return cuda_backend_device_count();
  }
#endif
  return 0;
}

bool backend_available(BackendKind kind, std::uint32_t device_index) noexcept {
  return static_cast<std::size_t>(device_index) < backend_device_count(kind);
}

Simulation::Simulation(const SimulationOptions& options)
    : state_(options.reserved_capacity, options.species_count, options.property_count),
      backend_(make_compute_backend(options.backend.kind, options.backend.device_index)),
      rate_plan_(RatePlan::zero(options.species_count)) {
}

Simulation::Simulation(const SimulationCheckpoint& checkpoint, Backend backend)
    : state_(validated_checkpoint(checkpoint).world),
      constraints_(checkpoint.constraints),
      backend_(make_compute_backend(backend.kind, backend.device_index)),
      signal_grid_(checkpoint.signal_grid.has_value()
                       ? std::optional<SignalGrid>(SignalGrid(*checkpoint.signal_grid))
                       : std::nullopt),
      rate_plan_(RatePlan::zero(checkpoint.world.species_count)),
      time_(checkpoint.time) {
  validate();
}

BackendInfo Simulation::backend_info() const {
  return backend_->info();
}

double Simulation::time() const noexcept {
  return time_;
}

std::size_t Simulation::cell_count() const noexcept {
  return state_.size();
}

std::size_t Simulation::species_count() const noexcept {
  return state_.species_count();
}

std::size_t Simulation::property_count() const noexcept {
  return state_.property_count();
}

std::size_t Simulation::signal_count() const noexcept {
  return signal_grid_.has_value() ? signal_grid_->spec().signal_count : 0;
}

bool Simulation::has_signal_grid() const noexcept {
  return signal_grid_.has_value();
}

std::optional<SignalSolveReport> Simulation::last_signal_solve_report() const noexcept {
  return last_signal_solve_report_;
}

CellId Simulation::add_cell(const CellInit& cell) {
  return state_.add_cell(cell);
}

void Simulation::remove_cell(CellId id) {
  state_.remove_cell(id);
}

ConstraintId Simulation::add_plane_constraint(const PlaneConstraintInit& plane) {
  return constraints_.add_plane(plane);
}

ConstraintId Simulation::add_sphere_constraint(const SphereConstraintInit& sphere) {
  return constraints_.add_sphere(sphere);
}

ConstraintId Simulation::add_box_constraint(const BoxConstraintInit& box) {
  return constraints_.add_box(box);
}

ConstraintId Simulation::add_cylinder_constraint(const CylinderConstraintInit& cylinder) {
  return constraints_.add_cylinder(cylinder);
}

void Simulation::set_cell_geometry(CellId id, Vec3 position, Vec3 direction, float length) {
  state_.set_cell_geometry(id, position, direction, length);
}

void Simulation::set_cell_fixed(CellId id, bool fixed) {
  state_.set_cell_fixed(id, fixed);
}

void Simulation::set_species(CellId id, std::span<const float> levels) {
  state_.set_species(id, levels);
}

void Simulation::set_properties(CellId id, std::span<const float> values) {
  state_.set_properties(id, values);
}

void Simulation::set_property(CellId id, std::size_t property, float value) {
  state_.set_property(id, property, value);
}

void Simulation::set_cell_type(CellId id, std::int32_t cell_type) {
  state_.set_cell_type(id, cell_type);
}

void Simulation::set_growth_rates(std::span<const float> growth_rates) {
  state_.set_growth_rates(growth_rates);
}

void Simulation::set_rate_plan(const RatePlan& plan) {
  plan.validate();
  if (plan.species_count() != state_.species_count()) {
    throw std::invalid_argument("rate plan and simulation species counts disagree");
  }
  if (plan.property_count() > state_.property_count()) {
    throw std::invalid_argument("rate plan reads properties the simulation does not hold");
  }
  if (plan.signal_count() != 0 &&
      (!signal_grid_.has_value() || plan.signal_count() != signal_grid_->spec().signal_count)) {
    throw std::invalid_argument("rate plan and signal grid counts disagree");
  }
  rate_plan_ = plan;
}

void Simulation::configure_signal_grid(const SignalGridSpec& spec, std::vector<float> levels) {
  if (!state_.empty()) {
    throw std::logic_error("signal grid geometry must be configured before cells are added");
  }
  if (signal_grid_.has_value()) {
    throw std::logic_error("signal grid geometry is already configured");
  }
  signal_grid_.emplace(spec, std::move(levels));
}

void Simulation::set_signal_levels(std::span<const float> levels) {
  if (!signal_grid_.has_value()) {
    throw std::logic_error("simulation does not have a signal grid");
  }
  signal_grid_->set_levels(levels);
}

void Simulation::set_velocity_field(std::optional<SignalGridVelocityField> field) {
  if (!signal_grid_.has_value()) {
    throw std::logic_error("simulation does not have a signal grid");
  }
  signal_grid_->set_velocity_field(std::move(field));
}

void Simulation::set_signal_reaction(std::optional<SignalGridAffineReaction> reaction) {
  if (!signal_grid_.has_value()) {
    throw std::logic_error("simulation does not have a signal grid");
  }
  signal_grid_->set_reaction(std::move(reaction));
}

void Simulation::set_diffusion_share(std::vector<float> share) {
  if (!signal_grid_.has_value()) {
    throw std::logic_error("simulation does not have a signal grid");
  }
  signal_grid_->set_diffusion_share(std::move(share));
}

void Simulation::set_signal_boundary_values(GridFace face, std::span<const float> values) {
  if (!signal_grid_.has_value()) {
    throw std::logic_error("simulation does not have a signal grid");
  }
  signal_grid_->set_boundary_values(face, values);
}

void Simulation::set_signal_boundary_patch_values(GridFace face, std::size_t patch,
                                                  std::span<const float> values) {
  if (!signal_grid_.has_value()) {
    throw std::logic_error("simulation does not have a signal grid");
  }
  signal_grid_->set_boundary_patch_values(face, patch, values);
}

std::pair<CellId, CellId> Simulation::divide(CellId parent_id, float first_fraction, bool joined) {
  return state_.divide(parent_id, first_fraction, joined);
}

void Simulation::step(float dt) {
  detail::SimulationStep step(*this);
  auto material = step.protect_material();
  std::ignore = step.advance(dt);
}

ContactDynamicsResult Simulation::step(float dt, const ContactDynamicsParameters& parameters) {
  detail::SimulationStep step(*this);
  auto material = step.protect_material();
  auto pose = step.protect_pose(true);
  return step.advance(dt, &parameters);
}

ContactDynamicsResult Simulation::advance(float dt, const ContactDynamicsParameters* dynamics,
                                          detail::MatrixState* matrix, WorldState* bodies) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("time step must be finite and non-negative");
  }
  const auto geometry = state_.geometry_state();
  if (rate_plan_.signal_count() != 0) {
    validate_rate_step(state_, signal_grid_ ? &*signal_grid_ : nullptr, fluid_contacts(),
                       rate_plan_, geometry.lengths, geometry.lengths, dt);
  }
  // Division precedes motion. The initial lengths for dilution belong to
  // the cells about to move, which may differ from the saved population.
  std::vector<float> initial_rest;
  const auto has_rates = signal_grid_.has_value() || state_.species_count() != 0;
  if (has_rates) {
    const auto compression = state_.compressions();
    initial_rest.resize(state_.size());
    for (std::size_t i = 0; i < state_.size(); ++i) {
      initial_rest[i] = geometry.lengths[i] + compression[i];
    }
  }
  ContactDynamicsResult result;
  if (dynamics != nullptr) {
    auto& moving = bodies ? *bodies : state_;
    detail::ContactDrift drift;
    if (signal_grid_.has_value() && signal_grid_->spec().velocity_field.has_value()) {
      const auto spacing = signal_grid_->spec().spacing;
      drift.grid = &*signal_grid_;
      drift.travel_limit = 0.25F * std::min({spacing.x, spacing.y, spacing.z});
    }
    // A cell that has become one of a strain that forms no chains lets go.
    detail::release_joints(moving, *dynamics, {});
    result =
        detail::advance_contact_dynamics(moving, constraints_, *backend_, dt, *dynamics, drift);
    if (dt > 0.0F) {
      detail::release_joints(moving, *dynamics, result.joint_tensions);
    }
    const auto& adhesion = dynamics->adhesion;
    if ((adhesion.strength > 0.0F || !dynamics->wall_materials.empty()) && dt > 0.0F) {
      moving.set_link_tensions(result.link_tensions);
      float reach = adhesion.reach;
      for (const auto& wall : dynamics->wall_materials) reach = std::max(reach, wall.reach);
      if (matrix) {
        for (const auto& [index, pool] : matrix->pools) {
          if (!pool.rule.wall || !pool.rule.extends_reach) continue;
          for (std::size_t i = 0; i < moving.size(); ++i)
            reach = std::max(reach,
                             pool.rule.wall->reach + pool.extension(moving, static_cast<Slot>(i)));
        }
      }
      const ConstraintContactParameters within_reach{.activation_margin = reach};
      detail::advance_links(moving,
                            detail::find_external_contacts(backend_->contact_step_device(), moving,
                                                           constraints_, within_reach),
                            adhesion, dt, time_, matrix,
                            signal_grid_ ? &signal_grid_->spec() : nullptr,
                            dynamics->wall_materials);
    }
    if (bodies) {
      matrix->accept_motion(moving, state_);
      result.axial_loads.resize(state_.size());
      result.rest_length_increments.resize(state_.size());
      result.length_increments.resize(state_.size());
    }
  } else {
    state_.advance_growth(dt);
    result.rest_length_increments.resize(initial_rest.size());
    const auto growth = state_.cell_attributes().growth_rates;
    const auto radii = state_.geometry_state().radii;
    // Use the same increment as unloaded growth. Subtracting rounded
    // lengths can erase it, and the initial rest length includes recoil.
    for (std::size_t i = 0; i < initial_rest.size(); ++i) {
      result.rest_length_increments[i] =
          dt > 0.0F ? elongation_rate(growth[i], initial_rest[i], radii[i]) * dt : 0.0F;
    }
  }
  if (!std::ranges::all_of(state_.geometry_state().lengths,
                           [](float length) { return std::isfinite(length) && length >= 0.0F; })) {
    throw std::runtime_error("growth produced a non-finite or negative cell length");
  }
  const auto& increments = result.rest_length_increments;
  last_signal_solve_report_.reset();
  if (has_rates) {
    if (matrix) {
      last_signal_solve_report_ =
          backend_->advance_matrix_rates(state_, *signal_grid_, fluid_contacts(), rate_plan_,
                                         initial_rest, increments, dt, *matrix);
    } else {
      last_signal_solve_report_ = backend_->advance_rates(
          state_, signal_grid_ ? &*signal_grid_ : nullptr,
          rate_plan_.signal_count() != 0 ? fluid_contacts() : std::vector<FluidContact>{},
          rate_plan_, initial_rest, increments, dt);
    }
  }
  if (last_signal_solve_report_.has_value()) {
    last_signal_solve_report_->boundary_amounts =
        signal_boundary_amounts(signal_grid_->spec(), signal_grid_->levels(), dt);
  }
  time_ += static_cast<double>(dt);
  return result;
}

std::vector<float> Simulation::evaluate_cell_rules(const CellRulePlan& plan) {
  return backend_->evaluate_cell_rules(
      state_, signal_grid(), plan.reads_signals() ? fluid_contacts() : std::vector<FluidContact>{},
      plan);
}

void Simulation::advance_reactions(const ReactionPlan& plan, std::span<const std::uint64_t> streams,
                                   float dt) {
  if (plan.size() == 0 || state_.empty()) {
    return;
  }
  backend_->advance_reactions(
      state_, signal_grid(),
      plan.propensities().reads_signals() ? fluid_contacts() : std::vector<FluidContact>{}, plan,
      streams, dt);
}

ContactGraph Simulation::find_cell_contacts(const ContactParameters& parameters) {
  return contacts_for(state_, parameters);
}

ContactGraph Simulation::contacts_for(const WorldState& bodies,
                                      const ContactParameters& parameters) {
  return detail::find_cell_contacts(backend_->contact_step_device(), bodies, parameters);
}

ExternalContactGraph Simulation::find_external_contacts(
    const ConstraintContactParameters& parameters) {
  return detail::find_external_contacts(backend_->contact_step_device(), state_, constraints_,
                                        parameters);
}

std::vector<FluidContact> Simulation::fluid_contacts() const {
  if (!signal_grid_.has_value()) {
    return {};
  }
  return detail::fluid_contacts(signal_grid_->spec(), constraints_, state_);
}

std::size_t Simulation::cells_in_walls() const {
  if (!signal_grid_.has_value() || !signal_grid_->spec().has_obstacles()) {
    return 0;
  }
  const auto geometry = state_.geometry_state();
  std::size_t count = 0;
  for (std::size_t cell = 0; cell < state_.size(); ++cell) {
    const Vec3 center{geometry.position_x[cell], geometry.position_y[cell],
                      geometry.position_z[cell]};
    count += detail::depth_in_walls(signal_grid_->spec(), constraints_, center,
                                    geometry.radii[cell]) > 0.0F
                 ? 1
                 : 0;
  }
  return count;
}

FlowResult Simulation::solve_flow(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                                  const FlowParameters& parameters) {
  return backend_->solve_flow(spec, ports, parameters);
}

BiomassDeposit Simulation::deposit_biomass(const SignalGridSpec& spec, const DepositCells& cells,
                                           const BiomassDepositParameters& parameters) {
  return backend_->deposit_biomass(spec, cells, parameters);
}

const WorldState& Simulation::world() const noexcept {
  return state_;
}

const ConstraintSet& Simulation::constraints() const noexcept {
  return constraints_;
}

const SignalGrid* Simulation::signal_grid() const noexcept {
  return signal_grid_.has_value() ? &*signal_grid_ : nullptr;
}

CellSnapshot Simulation::cell(CellId id) const {
  return state_.cell(id);
}

std::vector<CellSnapshot> Simulation::cells() const {
  return state_.cells();
}

std::vector<Link> Simulation::links() const {
  const auto held = state_.links();
  return {held.begin(), held.end()};
}

void Simulation::set_links(std::vector<Link> links) {
  state_.set_links(std::move(links));
}

std::vector<Joint> Simulation::joints() const {
  const auto held = state_.joints();
  return {held.begin(), held.end()};
}

std::optional<CellId> Simulation::lineage_parent(CellId id) const noexcept {
  return state_.lineage_parent(id);
}

std::vector<float> Simulation::signal_levels() const {
  if (!signal_grid_.has_value()) {
    throw std::logic_error("simulation does not have a signal grid");
  }
  return std::vector<float>(signal_grid_->levels().begin(), signal_grid_->levels().end());
}

std::vector<float> Simulation::sample_signals(Vec3 position) const {
  if (!signal_grid_.has_value()) {
    throw std::logic_error("simulation does not have a signal grid");
  }
  return signal_grid_->sample(position);
}

SimulationCheckpoint Simulation::checkpoint() const {
  validate();
  SimulationCheckpoint result{
      .time = time_,
      .world = state_.checkpoint(),
      .constraints = constraints_.checkpoint(),
      .signal_grid = signal_grid_.has_value()
                         ? std::optional<SignalGridCheckpoint>(signal_grid_->checkpoint())
                         : std::nullopt,
  };
  result.validate();
  return result;
}

void Simulation::validate() const {
  state_.validate();
  constraints_.validate();
  rate_plan_.validate();
  if (signal_grid_.has_value()) {
    signal_grid_->validate();
  }
  if (rate_plan_.signal_count() != 0 &&
      (!signal_grid_.has_value() ||
       rate_plan_.signal_count() != signal_grid_->spec().signal_count)) {
    throw std::logic_error("simulation rate plan and signal grid counts disagree");
  }
  if (!std::isfinite(time_) || time_ < 0.0) {
    throw std::logic_error("simulation time must be finite and non-negative");
  }
  if (rate_plan_.species_count() != state_.species_count()) {
    throw std::logic_error("simulation rate plan and world species counts disagree");
  }
  if (rate_plan_.property_count() > state_.property_count()) {
    throw std::logic_error("simulation rate plan reads properties the world does not hold");
  }
}

}  // namespace microsimulator

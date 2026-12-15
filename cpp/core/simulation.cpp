#include "microsimulator/simulation.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <stdexcept>
#include <tuple>

#include "core/contact_step_device.hpp"
#include "core/contact_stepper.hpp"
#include "core/contact_transaction.hpp"
#include "core/links.hpp"
#include "core/resident_velocity.hpp"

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
      species_rate_plan_(SpeciesRatePlan::zero(options.species_count)) {
}

Simulation::Simulation(const SimulationCheckpoint& checkpoint, Backend backend)
    : state_(validated_checkpoint(checkpoint).world),
      constraints_(checkpoint.constraints),
      backend_(make_compute_backend(backend.kind, backend.device_index)),
      species_rate_plan_(checkpoint.species_rate_plan),
      signal_grid_(checkpoint.signal_grid.has_value()
                       ? std::optional<SignalGrid>(SignalGrid(*checkpoint.signal_grid))
                       : std::nullopt),
      coupled_rate_plan_(checkpoint.coupled_rate_plan),
      time_(checkpoint.time) {
  validate();
}

BackendInfo Simulation::backend_info() const {
  return backend_->info();
}

bool Simulation::supports(BackendFeature feature) const noexcept {
  return backend_->supports(feature);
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
  return signal_grid_.has_value() ? detail::GridAccess::metadata(*signal_grid_).signal_count : 0;
}

bool Simulation::has_signal_grid() const noexcept {
  return signal_grid_.has_value();
}

std::optional<SignalSolveReport> Simulation::last_signal_solve_report() const noexcept {
  return last_signal_solve_report_;
}

bool Simulation::has_coupled_rate_plan() const noexcept {
  return coupled_rate_plan_.has_value();
}

CellId Simulation::add_cell(const CellInit& cell) {
  materialize_geometry();
  return state_.add_cell(cell);
}

void Simulation::remove_cell(CellId id) {
  materialize_geometry();
  state_.remove_cell(id);
}

std::vector<std::array<float, 6>> Simulation::flow_drift_rates(float dt) const {
  materialize_geometry();
  return backend_->flow_drift_rates(state_, *signal_grid_, dt);
}

void Simulation::apply_flow_drift(float dt, const FlowDriftParameters& parameters) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("time step must be finite and non-negative");
  }
  validate_flow_drift_parameters(parameters);
  if (!signal_grid_.has_value() || !signal_grid_->spec().velocity_field.has_value()) {
    throw std::logic_error("flow drift requires a signal grid with a velocity field");
  }
  if (dt == 0.0F || state_.empty()) {
    return;
  }
  materialize_geometry();
  backend_->advance_flow_drift(state_, *signal_grid_, dt, parameters);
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
  materialize_geometry();
  state_.set_cell_geometry(id, position, direction, length);
}

void Simulation::set_cell_attributes(CellId id, float growth_rate, std::int32_t cell_type) {
  state_.set_cell_attributes(id, growth_rate, cell_type);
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

void Simulation::set_species_rate_plan(const SpeciesRatePlan& plan) {
  plan.validate();
  if (plan.species_count() != state_.species_count()) {
    throw std::invalid_argument("species rate plan and simulation species counts disagree");
  }
  species_rate_plan_ = plan;
}

void Simulation::set_coupled_rate_plan(const CoupledRatePlan& plan) {
  plan.validate();
  if (!signal_grid_.has_value()) {
    throw std::logic_error("coupled rate plan requires a signal grid");
  }
  if (plan.species_count() != state_.species_count() ||
      plan.signal_count() != signal_grid_->spec().signal_count) {
    throw std::invalid_argument("coupled rate plan counts disagree with the simulation");
  }
  coupled_rate_plan_ = plan;
}

void Simulation::clear_coupled_rate_plan() noexcept {
  coupled_rate_plan_.reset();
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

std::pair<CellId, CellId> Simulation::divide(CellId parent_id, float first_fraction) {
  materialize_geometry();
  return state_.divide(parent_id, first_fraction);
}

std::pair<CellId, CellId> Simulation::divide_equal(CellId parent_id) {
  materialize_geometry();
  return state_.divide_equal(parent_id);
}

void Simulation::step(float dt) {
  std::ignore = advance(dt, nullptr);
}

ContactDynamicsResult Simulation::step(float dt,
                                       const ContactDynamicsParameters& dynamics_parameters,
                                       const ContactParameters& contact_parameters,
                                       const ConstraintContactParameters& constraint_parameters) {
  const ContactDynamicsRequest request{dynamics_parameters, contact_parameters,
                                       constraint_parameters};
  return advance(dt, &request);
}

ContactDynamicsResult Simulation::advance(float dt, const ContactDynamicsRequest* dynamics) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("time step must be finite and non-negative");
  }
  // Only identity-preserving mechanics steps can skip the host pose. Other
  // paths need it for sampling, adhesion, validation or rollback.
  const bool defer_geometry = dynamics && dt > 0.0F && !world_exposed_ && !signal_grid_ &&
                              state_.species_count() == 0 && state_.links().empty() &&
                              dynamics->dynamics.adhesion.strength == 0.0F;
  if (!defer_geometry) materialize_geometry();
  const auto geometry = state_.geometry_state();
  // The old columns stay alive during a transaction, so dilution and rate
  // calculations can read the original lengths without another copy.
  const auto previous_lengths = geometry.lengths;
  if (coupled_rate_plan_.has_value()) {
    validate_coupled_step(state_, *signal_grid_, *coupled_rate_plan_, previous_lengths, dt);
  }
  if (signal_grid_.has_value() && !coupled_rate_plan_.has_value()) {
    signal_grid_->validate_step(dt);
  }
  // Growth, species, and coupled updates write only cell lengths and species
  // levels. Contact dynamics also moves and turns the cells, so its rollback
  // record holds their positions and directions too.
  const auto species_levels = state_.species_state().levels;
  const std::vector<float> saved_species(species_levels.begin(), species_levels.end());
  const auto saved_levels = signal_grid_.has_value() ? signal_levels() : std::vector<float>{};
  const auto saved_report = last_signal_solve_report_;
  std::vector<Vec3> saved_positions;
  std::vector<Vec3> saved_directions;
  const std::vector<Link> saved_links(state_.links().begin(), state_.links().end());
  auto* device =
      dynamics && dt > 0.0F && !state_.empty() ? &backend_->contact_step_device() : nullptr;
  auto* transaction = device ? device->begin_transaction() : nullptr;
  if (transaction) transaction->allow_deferral(defer_geometry);
  std::vector<float> saved_lengths;
  if (!transaction) saved_lengths.assign(previous_lengths.begin(), previous_lengths.end());
  const auto lengths_before =
      transaction ? previous_lengths : std::span<const float>(saved_lengths);
  if (dynamics != nullptr && !transaction) {
    saved_positions.reserve(geometry.size());
    saved_directions.reserve(geometry.size());
    for (std::size_t slot = 0; slot < geometry.size(); ++slot) {
      saved_positions.push_back(
          {geometry.position_x[slot], geometry.position_y[slot], geometry.position_z[slot]});
      saved_directions.push_back(
          {geometry.direction_x[slot], geometry.direction_y[slot], geometry.direction_z[slot]});
    }
  }
  std::vector<float> saved_compressions;
  if (!transaction)
    saved_compressions.assign(state_.compressions().begin(), state_.compressions().end());
  ContactDynamicsResult result;
  bool species_advanced = false;
  try {
    if (dynamics != nullptr) {
      detail::ContactDrift drift;
      drift.transaction = transaction;
      drift.environment_ready = dynamics->environment_ready;
      drift.forces_only = dynamics->forces_only;
      // Where the grid holds a velocity field, its fluid carries the cells.
      // Elsewhere the fluid is at rest.
      if (signal_grid_.has_value() && detail::GridAccess::flowing(*signal_grid_)) {
        const auto spacing = detail::GridAccess::metadata(*signal_grid_).spacing;
        drift.grid = &*signal_grid_;
        drift.travel_limit = 0.25F * std::min({spacing.x, spacing.y, spacing.z});
      }
      result =
          detail::advance_contact_dynamics(state_, constraints_, *backend_, dt, dynamics->dynamics,
                                           dynamics->contacts, dynamics->constraints, drift);
      const auto& adhesion = dynamics->dynamics.adhesion;
      // A step of no length moves nothing and leaves every link as it is.
      if (adhesion.strength > 0.0F && dt > 0.0F) {
        state_.set_link_tensions(result.link_tensions);
        auto within_reach = dynamics->constraints;
        within_reach.activation_margin = adhesion.reach;
        detail::advance_links(state_,
                              backend_->find_external_contacts(state_, constraints_, within_reach),
                              adhesion, dt, time_);
      }
    } else {
      species_advanced =
          !coupled_rate_plan_ && state_.species_count() != 0 &&
          backend_->try_advance_growth_and_species(state_, species_rate_plan_, lengths_before, dt);
      if (!species_advanced) backend_->advance_growth(state_, dt);
    }
    if (!std::ranges::all_of(state_.geometry_state().lengths, [](float length) {
          return std::isfinite(length) && length >= 0.0F;
        })) {
      throw std::runtime_error("growth produced a non-finite or negative cell length");
    }
    last_signal_solve_report_.reset();
    if (coupled_rate_plan_.has_value()) {
      last_signal_solve_report_ =
          backend_->advance_coupled(state_, *signal_grid_, *coupled_rate_plan_, lengths_before, dt);
    } else {
      if (!species_advanced && state_.species_count() != 0) {
        backend_->advance_species(state_, species_rate_plan_, lengths_before, dt);
      }
      if (signal_grid_.has_value()) {
        last_signal_solve_report_ = backend_->advance_signal_grid(*signal_grid_, dt);
      }
    }
    if (last_signal_solve_report_.has_value()) {
      last_signal_solve_report_->boundary_amounts =
          detail::GridAccess::boundary_amounts(*signal_grid_, saved_levels, dt);
    }
  } catch (...) {
    if (transaction) {
      transaction->finish(state_, false);
      pending_geometry_ = nullptr;
      device->end_transaction(false);
    } else {
      std::ranges::copy(saved_lengths, state_.growth_state().lengths.begin());
      for (std::size_t slot = 0; slot < saved_positions.size(); ++slot) {
        state_.set_cell_geometry(static_cast<Slot>(slot), saved_positions[slot],
                                 saved_directions[slot], saved_lengths[slot]);
      }
      state_.set_compressions(saved_compressions);
    }
    std::ranges::copy(saved_species, state_.species_state().levels.begin());
    state_.set_links(saved_links);
    if (signal_grid_.has_value()) signal_grid_->set_levels(saved_levels);
    last_signal_solve_report_ = saved_report;
    throw;
  }
  if (transaction) {
    transaction->finish(state_, true);
    pending_geometry_ = transaction->pending() ? transaction : nullptr;
    device->end_transaction(true);
  }
  time_ += static_cast<double>(dt);
  return result;
}

std::vector<float> Simulation::evaluate_cell_rules(const CellRulePlan& plan) {
  return backend_->evaluate_cell_rules(state_, signal_grid(), plan);
}

ContactGraph Simulation::find_cell_contacts(const ContactParameters& parameters) {
  materialize_geometry();
  return backend_->find_cell_contacts(state_, parameters);
}

ExternalContactGraph Simulation::find_external_contacts(
    const ConstraintContactParameters& parameters) {
  materialize_geometry();
  return backend_->find_external_contacts(state_, constraints_, parameters);
}

ContactSolveResult Simulation::solve_contact_system(const ContactSystem& system,
                                                    std::span<const float> initial_multipliers,
                                                    const ContactSolveParameters& parameters) {
  return backend_->solve_contact_forces(system, initial_multipliers, parameters);
}

DepthAveragedFlowResult Simulation::solve_depth_averaged_flow(
    const SignalGridSpec& spec, std::span<const float> mobility,
    const DepthAveragedFlowParameters& parameters) {
  return backend_->solve_depth_averaged_flow(spec, mobility, parameters);
}

DepthAveragedPortFlowResult Simulation::solve_depth_averaged_port_flow(
    const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> mobility,
    const DepthAveragedPortFlowParameters& parameters) {
  return backend_->solve_depth_averaged_port_flow(spec, ports, mobility, parameters);
}

ResolvedFlowResult Simulation::solve_resolved_flow(const SignalGridSpec& spec,
                                                   std::span<const float> drag,
                                                   const ResolvedFlowParameters& parameters) {
  return backend_->solve_resolved_flow(spec, drag, parameters);
}

ResolvedPortFlowResult Simulation::solve_resolved_port_flow(
    const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
    const ResolvedPortFlowParameters& parameters) {
  return backend_->solve_resolved_port_flow(spec, ports, drag, parameters);
}

InertialFlowResult Simulation::advance_inertial_flow(const SignalGridSpec& spec,
                                                     std::span<const FlowPort> ports,
                                                     std::span<const float> drag,
                                                     const FlowState& state,
                                                     const InertialFlowParameters& parameters) {
  return backend_->advance_inertial_flow(spec, ports, drag, state, parameters);
}

std::vector<float> Simulation::wall_shear_stress(const SignalGridSpec& spec, float viscosity) {
  return backend_->wall_shear_stress(spec, viscosity);
}

BiomassDeposit Simulation::deposit_biomass(const SignalGridSpec& spec, const DepositCells& cells,
                                           const BiomassDepositParameters& parameters) {
  return backend_->deposit_biomass(spec, cells, parameters);
}

void Simulation::materialize_geometry() const noexcept {
  if (pending_geometry_ && backend_) {
    pending_geometry_->materialize(state_);
    pending_geometry_ = nullptr;
  }
}

const WorldState& Simulation::world() const noexcept {
  materialize_geometry();
  world_exposed_ = true;
  return state_;
}

const ConstraintSet& Simulation::constraints() const noexcept {
  return constraints_;
}

const SignalGrid* Simulation::signal_grid() const noexcept {
  return signal_grid_.has_value() ? &*signal_grid_ : nullptr;
}

CellSnapshot Simulation::cell(CellId id) const {
  materialize_geometry();
  return state_.cell(id);
}

std::vector<CellSnapshot> Simulation::cells() const {
  materialize_geometry();
  return state_.cells();
}

std::vector<Link> Simulation::links() const {
  const auto held = state_.links();
  return {held.begin(), held.end()};
}

void Simulation::set_links(std::vector<Link> links) {
  materialize_geometry();
  state_.set_links(std::move(links));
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
      .schema_version = checkpoint_schema_version,
      .time = time_,
      .world = state_.checkpoint(),
      .constraints = constraints_.checkpoint(),
      .species_rate_plan = species_rate_plan_,
      .signal_grid = signal_grid_.has_value()
                         ? std::optional<SignalGridCheckpoint>(signal_grid_->checkpoint())
                         : std::nullopt,
      .coupled_rate_plan = coupled_rate_plan_,
  };
  result.validate();
  return result;
}

void Simulation::validate() const {
  materialize_geometry();
  state_.validate();
  constraints_.validate();
  species_rate_plan_.validate();
  if (signal_grid_.has_value()) {
    signal_grid_->validate();
  }
  if (coupled_rate_plan_.has_value()) {
    coupled_rate_plan_->validate();
    if (!signal_grid_.has_value() ||
        coupled_rate_plan_->species_count() != state_.species_count() ||
        coupled_rate_plan_->signal_count() != signal_grid_->spec().signal_count) {
      throw std::logic_error("simulation coupled rate plan counts disagree with state");
    }
  }
  if (!std::isfinite(time_) || time_ < 0.0) {
    throw std::logic_error("simulation time must be finite and non-negative");
  }
  if (species_rate_plan_.species_count() != state_.species_count()) {
    throw std::logic_error("simulation rate plan and world species counts disagree");
  }
}

}  // namespace microsimulator

#include <cuda_runtime.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <memory>
#include <span>
#include <stdexcept>
#include <string>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

#include "core/boundary_values.hpp"
#include "core/cell_rule_launch.hpp"
#include "core/contact_response.hpp"
#include "core/contact_solve_plan.hpp"
#include "core/contact_solver.hpp"
#include "core/flow_deposit.hpp"
#include "core/resident_velocity.hpp"
#include "core/shared_constants.hpp"
#include "core/signal_jacobi.hpp"
#include "cuda_buffer.cuh"
#include "cuda_cell_kernels.cuh"
#include "cuda_contact_step.cuh"
#include "cuda_flow.cuh"
#include "cuda_graph.cuh"
#include "cuda_packed_inputs.cuh"
#include "kernels/contact_dynamics.cuh"
#include "kernels/coupled_rates.cuh"
#include "kernels/growth.cuh"
#include "kernels/signals.cuh"
#include "kernels/species.cuh"
#include "microsimulator/backend.hpp"

namespace microsimulator {
namespace {

void check_cuda(cudaError_t result, const char* operation) {
  if (result != cudaSuccess) {
    throw std::runtime_error(std::string(operation) + ": " + cudaGetErrorString(result));
  }
}

using cuda::CudaBuffer;
// The copy is invalidated before growth, including if a later allocation
// interrupts the upload of a new plan.
template <typename T>
struct PlanBuffer : CudaBuffer<T> {
  std::vector<std::byte> previous;
  void reserve(std::size_t count, const char* description) {
    if (count > this->capacity()) previous.clear();
    CudaBuffer<T>::reserve(count, description);
  }
};

using cuda::DrainOnFailure;
using cuda::PackedInputs;

// A successful readback is also an exact snapshot of a mutable device
// array. Consume it before launching a writer, and publish only on success.
// This also handles host edits, rollback and same-size slot replacements.
class ResidentField {
 public:
  float* data() noexcept {
    return storage_.data();
  }

  bool matches(std::span<const float> values) const {
    return valid_ && !values.empty() && values.size() == snapshot_.size() &&
           std::memcmp(values.data(), snapshot_.data(), values.size_bytes()) == 0;
  }

  void prepare(std::span<const float> values, cudaStream_t stream) {
    const bool reuse = matches(values);
    valid_ = false;
    storage_.reserve(values.size(), "resident cell field");
    snapshot_.resize(values.size());
    if (!reuse && !values.empty())
      check_cuda(cudaMemcpyAsync(data(), values.data(), values.size_bytes(), cudaMemcpyHostToDevice,
                                 stream),
                 "failed to upload CUDA cell field");
  }

  void read(cudaStream_t stream) {
    if (!snapshot_.empty())
      check_cuda(cudaMemcpyAsync(snapshot_.data(), data(), snapshot_.size() * sizeof(float),
                                 cudaMemcpyDeviceToHost, stream),
                 "failed to download CUDA cell field");
  }

  void accept(std::span<float> values) {
    std::ranges::copy(snapshot_, values.begin());
    valid_ = true;
  }

 private:
  CudaBuffer<float> storage_;
  std::vector<float> snapshot_;
  bool valid_{};
};

class CudaBackend final : public ComputeBackend, public detail::DepositFlowProvider {
 public:
  explicit CudaBackend(std::uint32_t device_index) {
    if (device_index > static_cast<std::uint32_t>(std::numeric_limits<int>::max())) {
      throw std::out_of_range("CUDA device index exceeds the runtime index space");
    }
    int device_count = 0;
    check_cuda(cudaGetDeviceCount(&device_count), "failed to enumerate CUDA devices");
    if (device_index >= static_cast<std::uint32_t>(device_count)) {
      throw std::out_of_range("CUDA device index is unavailable");
    }
    device_index_ = static_cast<int>(device_index);
    check_cuda(cudaSetDevice(device_index_), "failed to select the CUDA device");
    check_cuda(cudaGetDeviceProperties(&device_properties_, device_index_),
               "failed to inspect the CUDA device");
    check_cuda(cudaStreamCreateWithFlags(&stream_, cudaStreamNonBlocking),
               "failed to create a CUDA stream");
  }

  ~CudaBackend() override {
    static_cast<void>(cudaSetDevice(device_index_));
    if (stream_ != nullptr) {
      cudaStreamDestroy(stream_);
    }
  }

  [[nodiscard]] BackendInfo info() const override {
    return {
        .kind = BackendKind::cuda,
        .name = "cuda",
        .device = device_properties_.name,
        .device_index = static_cast<std::uint32_t>(device_index_),
        .native = true,
    };
  }

  void advance_growth(WorldState& state, float dt) override {
    activate_device();
    if (!std::isfinite(dt) || dt < 0.0F) {
      throw std::invalid_argument("time step must be finite and non-negative");
    }
    auto view = state.growth_state();
    if (view.lengths.empty()) {
      return;
    }
    if (view.lengths.size() > std::numeric_limits<std::uint32_t>::max()) {
      throw std::overflow_error("CUDA growth launch exceeds the uint32 index space");
    }
    const DrainOnFailure drain{stream_};
    growth_rates_.reserve(view.growth_rates.size(), "growth rates");
    lengths_.prepare(view.lengths, stream_);
    upload_cached(growth_rates_, view.growth_rates, "failed to upload CUDA growth rates");

    cuda::launch_growth(lengths_.data(), growth_rates_.data(), dt,
                        static_cast<std::uint32_t>(view.lengths.size()), stream_);
    check_cuda(cudaGetLastError(), "failed to launch the CUDA growth kernel");
    lengths_.read(stream_);
    check_cuda(cudaStreamSynchronize(stream_), "CUDA growth execution failed");
    lengths_.accept(view.lengths);
  }

  bool try_advance_growth_and_species(WorldState& state, const SpeciesRatePlan& plan,
                                      std::span<const float> previous_lengths, float dt) override {
    update_species(state, plan, previous_lengths, dt, true);
    return true;
  }

  void advance_species(WorldState& state, const SpeciesRatePlan& plan,
                       std::span<const float> previous_lengths, float dt) override {
    update_species(state, plan, previous_lengths, dt, false);
  }

  void update_species(WorldState& state, const SpeciesRatePlan& plan,
                      std::span<const float> previous_lengths, float dt, bool grow) {
    activate_device();
    const DrainOnFailure drain{stream_};
    if (!std::isfinite(dt) || dt < 0.0F) {
      throw std::invalid_argument("species time step must be finite and non-negative");
    }
    state.validate();
    plan.validate();
    if (plan.species_count() != state.species_count()) {
      throw std::invalid_argument("species rate plan and world state species counts disagree");
    }
    if (previous_lengths.size() != state.size()) {
      throw std::invalid_argument("previous cell lengths and world state cell counts disagree");
    }
    if (state.empty() || state.species_count() == 0) {
      return;
    }
    if (state.size() > std::numeric_limits<std::uint32_t>::max() ||
        state.species_count() > std::numeric_limits<std::uint32_t>::max() ||
        plan.instructions().size() > std::numeric_limits<std::uint32_t>::max()) {
      throw std::overflow_error("CUDA species launch exceeds the uint32 index space");
    }
    if (!std::ranges::all_of(previous_lengths,
                             [](float value) { return std::isfinite(value) && value >= 0.0F; })) {
      throw std::invalid_argument("previous cell lengths must be finite and non-negative");
    }
    if (state.size() > std::numeric_limits<std::size_t>::max() / state.species_count() ||
        state.size() > std::numeric_limits<std::size_t>::max() / plan.instructions().size()) {
      throw std::overflow_error("CUDA species buffer size overflow");
    }

    const auto level_count = state.size() * state.species_count();
    const auto workspace_count = state.size() * plan.instructions().size();
    if (level_count > std::numeric_limits<std::uint32_t>::max() ||
        workspace_count > std::numeric_limits<std::uint32_t>::max()) {
      throw std::overflow_error("CUDA flattened species storage exceeds the uint32 index space");
    }
    if (level_count > std::numeric_limits<std::size_t>::max() / sizeof(float) ||
        workspace_count > std::numeric_limits<std::size_t>::max() / sizeof(float) ||
        plan.instructions().size() >
            std::numeric_limits<std::size_t>::max() / sizeof(cuda::RateInstructionGpu)) {
      throw std::overflow_error("CUDA species allocation size overflow");
    }
    ensure_species_capacity(state.size(), plan.instructions().size(), state.species_count(),
                            workspace_count);

    const auto geometry = state.geometry_state();
    const auto attributes = state.cell_attributes();
    auto species_state = state.species_state();
    auto& centers = rate_centers_;
    auto& shapes = rate_shapes_;
    // A pending contact step already owns the new positions and dimensions.
    // Fused growth computes new lengths itself and must use its own inputs.
    const auto resident =
        !grow && step_device_ ? step_device_->rate_geometry(geometry) : cuda::ContactGeometry{};
    if (!resident.centers) {
      centers.resize(state.size());
      shapes.resize(state.size());
      for (std::size_t index = 0; index < state.size(); ++index) {
        centers[index] = make_float4(geometry.position_x[index], geometry.position_y[index],
                                     geometry.position_z[index], 0.0F);
        shapes[index] =
            make_float4(grow ? 0.0F : geometry.lengths[index], geometry.radii[index], 0.0F, 0.0F);
      }
    }
    auto& instructions = rate_instructions_;
    instructions.clear();
    instructions.reserve(plan.instructions().size());
    for (const auto& instruction : plan.instructions()) {
      instructions.push_back({
          .operation = static_cast<std::uint32_t>(instruction.operation),
          .first = instruction.first,
          .second = instruction.second,
          .third = instruction.third,
          .value = instruction.value,
      });
    }
    const auto& level_values = species_state.levels;
    const auto& previous_values = previous_lengths;
    const auto& growth_values = attributes.growth_rates;
    const auto& cell_type_values = attributes.cell_types;
    const auto& output_values = plan.outputs();

    species_levels_.prepare(level_values, stream_);
    lengths_.prepare(previous_values, stream_);
    if (!resident.centers) {
      upload_cached(species_centers_, centers, "failed to upload CUDA species cell centers");
      upload_cached(species_geometry_, shapes, "failed to upload CUDA species cell geometry");
    }
    upload_cached(growth_rates_, growth_values, "failed to upload CUDA species growth rates");
    upload_cached(species_cell_types_, cell_type_values,
                  "failed to upload CUDA species cell types");
    upload_cached(species_instructions_, instructions,
                  "failed to upload CUDA species rate instructions");
    upload_cached(species_outputs_, output_values, "failed to upload CUDA species rate outputs");
    check_cuda(cudaMemsetAsync(species_error_.data(), 0, sizeof(std::uint32_t), stream_),
               "failed to clear the CUDA species error flag");

    cuda::launch_advance_species(
        species_levels_.data(), grow ? lengths_.data() : nullptr, lengths_.data(),
        resident.centers ? resident.centers : species_centers_.data(),
        resident.shapes ? resident.shapes : species_geometry_.data(), growth_rates_.data(),
        species_cell_types_.data(), species_instructions_.data(), species_outputs_.data(),
        species_workspace_.data(), species_error_.data(), dt,
        static_cast<std::uint32_t>(state.species_count()),
        static_cast<std::uint32_t>(plan.instructions().size()),
        static_cast<std::uint32_t>(state.size()), stream_);
    check_cuda(cudaGetLastError(), "failed to launch the CUDA species kernel");

    std::uint32_t error = 0;
    check_cuda(cudaMemcpyAsync(&error, species_error_.data(), sizeof(error), cudaMemcpyDeviceToHost,
                               stream_),
               "failed to download the CUDA species error flag");
    if (grow) lengths_.read(stream_);
    species_levels_.read(stream_);
    check_cuda(cudaStreamSynchronize(stream_), "CUDA species execution failed");
    if (error & 2U)
      throw std::runtime_error("growth produced a non-finite or negative cell length");
    if (error) throw std::domain_error("CUDA species kernel produced a non-finite value");
    if (grow) lengths_.accept(state.growth_state().lengths);
    species_levels_.accept(species_state.levels);
  }

  SignalSolveReport advance_signal_grid(SignalGrid& grid, float dt) override {
    activate_device();
    const DrainOnFailure drain{stream_};
    grid.validate_step(dt);
    if (dt == 0.0F) {
      return {};
    }
    resident_levels_ = nullptr;
    const auto& spec = detail::GridAccess::metadata(grid);
    const auto levels = grid.levels();
    const auto signal_count = spec.signal_count;
    const auto level_count = static_cast<std::uint32_t>(levels.size());

    const auto& statics = sync_grid(grid);
    const auto& boundaries = statics.boundaries;
    const auto& shape = statics.shape;
    const auto has_velocity_field = statics.has_velocity_field;
    const auto fluid = statics.fluid;
    if (levels.size() > signal_levels_.capacity())
      for (auto& graph : signal_graphs_) graph.reset();
    signal_levels_.reserve(levels.size(), "signal-grid levels");
    signal_output_.reserve(levels.size(), "signal-grid output");
    signal_start_.reserve(1, "signal status");
    clear_obstacle_levels(signal_output_, signal_output_cleared_, levels.size());
    copy_to_device(signal_levels_, levels, "failed to upload CUDA signal-grid levels");
    check_cuda(cudaMemsetAsync(&signal_start_.data()->error, 0, sizeof(std::uint32_t), stream_),
               "failed to clear the CUDA signal-grid error flag");

    const auto crank_nicolson = static_cast<std::uint32_t>(spec.integration);
    cuda::launch_advance_signal_grid(
        signal_levels_.data(), signal_output_.data(), signal_diffusion_.data(),
        signal_advection_.data(), signal_fixed_values_.data(), signal_reaction_source_.data(),
        signal_reaction_loss_.data(), signal_obstacles_.data(), signal_x_faces_.data(),
        signal_y_faces_.data(), signal_z_faces_.data(), has_velocity_field,
        &signal_start_.data()->error, boundaries, shape,
        make_float4(spec.spacing.x, spec.spacing.y, spec.spacing.z, 0.0F), dt, signal_count, fluid,
        crank_nicolson, stream_);
    check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-grid kernel");

    constexpr auto invalid =
        "CUDA signal-grid kernel produced a non-finite or negative concentration";
    const float* result_device = signal_output_.data();
    SignalSolveReport report;
    if (crank_nicolson) {
      const auto solve = solve_signal_crank_nicolson(
          signal_levels_.data(), signal_output_.data(), signal_diffusion_.data(),
          signal_advection_.data(), signal_fixed_values_.data(), signal_reaction_source_.data(),
          signal_reaction_loss_.data(), signal_obstacles_.data(), signal_x_faces_.data(),
          signal_y_faces_.data(), signal_z_faces_.data(), has_velocity_field,
          &signal_start_.data()->error, boundaries, shape,
          make_float4(spec.spacing.x, spec.spacing.y, spec.spacing.z, 0.0F),
          (crank_nicolson == 2 ? dt : 0.5F * dt), signal_count, level_count, spec.solver,
          implicit_scale(grid, crank_nicolson == 2 ? dt : 0.5F * dt), invalid);
      result_device = solve.first;
      report = solve.second;
      if (!report.converged) {
        throw std::runtime_error(
            signal_solve_failure("CUDA Implicit signal solve", spec, report.iterations));
      }
    }
    std::vector<float> output(levels.size());
    check_cuda(cudaMemcpyAsync(output.data(), result_device, output.size() * sizeof(float),
                               cudaMemcpyDeviceToHost, stream_),
               "failed to download CUDA signal-grid levels");
    std::uint32_t error{};
    if (!crank_nicolson)
      check_cuda(cudaMemcpyAsync(&error, &signal_start_.data()->error, sizeof(error),
                                 cudaMemcpyDeviceToHost, stream_),
                 "failed to download CUDA signal error");
    check_cuda(cudaStreamSynchronize(stream_), "CUDA signal-grid download failed");
    if (error) throw std::domain_error(invalid);
    grid.accept_step(std::move(output));
    return report;
  }

  SignalSolveReport advance_coupled(WorldState& state, SignalGrid& grid,
                                    const CoupledRatePlan& plan,
                                    std::span<const float> previous_lengths, float dt) override {
    activate_device();
    const DrainOnFailure drain{stream_};
    validate_coupled_step(state, grid, plan, previous_lengths, dt);
    const auto checked_product = [](std::size_t left, std::size_t right, const char* name) {
      if (right != 0 && left > std::numeric_limits<std::size_t>::max() / right) {
        throw std::overflow_error(std::string("CUDA coupled ") + name + " size overflow");
      }
      return left * right;
    };
    const auto cell_count_size = state.size();
    const auto species_count_size = state.species_count();
    const auto signal_count_size = plan.signal_count();
    const auto instruction_count_size = plan.instructions().size();
    const auto species_level_count =
        checked_product(cell_count_size, species_count_size, "species level");
    const auto workspace_count =
        checked_product(cell_count_size, instruction_count_size, "workspace");
    const auto cell_signal_count =
        checked_product(cell_count_size, signal_count_size, "cell signal");
    const auto grid_level_count = grid.levels().size();
    const auto& spec = detail::GridAccess::metadata(grid);
    const auto scatter_entry_count =
        checked_product(cell_count_size, cuda::scatter_stencil_sites, "scatter entry");
    for (const auto count : {cell_count_size, species_count_size, signal_count_size,
                             instruction_count_size, species_level_count, workspace_count,
                             cell_signal_count, grid_level_count, scatter_entry_count}) {
      if (count > std::numeric_limits<std::uint32_t>::max()) {
        throw std::overflow_error("CUDA coupled launch exceeds the uint32 index space");
      }
    }

    // Reuse only the exact last accepted field. The next solve can overwrite
    // either Jacobi scratch buffer, so consume this binding before any reserve.
    const auto* prior = matches_levels(grid.levels()) ? resident_levels_ : nullptr;
    resident_levels_ = nullptr;
    coupled_instructions_.reserve(instruction_count_size, "coupled rate instructions");
    coupled_species_outputs_.reserve(species_count_size, "coupled species outputs");
    coupled_signal_outputs_.reserve(signal_count_size, "coupled signal outputs");
    coupled_workspace_.reserve(workspace_count, "coupled rate workspace");
    coupled_cell_signal_rates_.reserve(cell_signal_count, "coupled cell signal rates");
    if (grid_level_count > coupled_grid_capacity_) {
      for (auto& graph : signal_graphs_) graph.reset();
      coupled_grid_capacity_ = grid_level_count;
    }
    coupled_grid_levels_.reserve(grid_level_count, "coupled grid levels");
    coupled_grid_output_.reserve(grid_level_count, "coupled grid output");
    signal_start_.reserve(1, "signal status");

    const auto geometry = state.geometry_state();
    const auto attributes = state.cell_attributes();
    auto species_state = state.species_state();
    auto& centers = rate_centers_;
    auto& shapes = rate_shapes_;
    const auto resident =
        step_device_ ? step_device_->rate_geometry(geometry) : cuda::ContactGeometry{};
    if (resident.centers) {
      centers.clear();
      shapes.clear();
    } else {
      centers.resize(cell_count_size);
      shapes.resize(cell_count_size);
      for (std::size_t index = 0; index < cell_count_size; ++index) {
        centers[index] = make_float4(geometry.position_x[index], geometry.position_y[index],
                                     geometry.position_z[index], 0.0F);
        shapes[index] = make_float4(geometry.lengths[index], geometry.radii[index], 0.0F, 0.0F);
      }
    }
    auto& instructions = rate_instructions_;
    instructions.clear();
    instructions.reserve(instruction_count_size);
    for (const auto& instruction : plan.instructions()) {
      instructions.push_back({
          .operation = static_cast<std::uint32_t>(instruction.operation),
          .first = instruction.first,
          .second = instruction.second,
          .third = instruction.third,
          .value = instruction.value,
      });
    }
    const auto& statics = sync_grid(grid);
    const auto& boundaries = statics.boundaries;
    const auto& shape = statics.shape;
    const auto has_velocity_field = statics.has_velocity_field;
    const auto& species_levels = species_state.levels;
    const auto& previous_values = previous_lengths;
    const auto& growth_values = attributes.growth_rates;
    const auto& cell_type_values = attributes.cell_types;
    const auto& species_outputs = plan.species_outputs();
    const auto& signal_outputs = plan.signal_outputs();
    const auto& grid_levels = grid.levels();

    species_levels_.prepare(species_levels, stream_);
    const auto [previous_device, centers_device, shapes_device, growth_device, types_device] =
        inputs_.upload<float, float4, float4, float, std::int32_t>(
            stream_, previous_values, centers, shapes, growth_values, cell_type_values);
    upload_cached(coupled_instructions_, instructions,
                  "failed to upload CUDA coupled instructions");
    if (!species_outputs.empty()) {
      upload_cached(coupled_species_outputs_, species_outputs,
                    "failed to upload CUDA coupled species outputs");
    }
    upload_cached(coupled_signal_outputs_, signal_outputs,
                  "failed to upload CUDA coupled signal outputs");
    if (prior) {
      if (prior != coupled_grid_levels_.data())
        check_cuda(
            cudaMemcpyAsync(coupled_grid_levels_.data(), prior, grid_level_count * sizeof(float),
                            cudaMemcpyDeviceToDevice, stream_),
            "failed to reuse CUDA coupled levels");
    } else {
      copy_to_device(coupled_grid_levels_, grid_levels,
                     "failed to upload CUDA coupled grid levels");
    }
    check_cuda(cudaMemsetAsync(&signal_start_.data()->error, 0, sizeof(std::uint32_t), stream_),
               "failed to clear the CUDA coupled error flag");

    const auto crank_nicolson = static_cast<std::uint32_t>(spec.integration);
    const auto origin = make_float4(spec.origin.x, spec.origin.y, spec.origin.z, 0.0F);
    const auto spacing = make_float4(spec.spacing.x, spec.spacing.y, spec.spacing.z, 0.0F);
    const std::uint32_t* scatter_ends = nullptr;
    if (cell_count_size != 0) {
      coupled_scatter_stencils_.reserve(cell_count_size, "coupled scatter stencils");
      coupled_scatter_cells_.reserve(scatter_entry_count, "coupled scatter cell lists");
      coupled_scatter_counts_.reserve(spec.site_count(), "coupled scatter counts");
      coupled_scatter_cursors_.reserve(spec.site_count(), "coupled scatter cursors");
      if (cell_count_size > 256) coupled_merge_.reserve(scatter_entry_count, "coupled merge");
      check_cuda(cuda::launch_coupled_scatter_lists(
                     resident.centers ? resident.centers : centers_device,
                     coupled_scatter_stencils_.data(), coupled_scatter_counts_.data(),
                     coupled_scatter_cursors_.data(), coupled_scan_, coupled_merge_.data(),
                     coupled_scatter_cells_.data(), shape, origin, spacing,
                     static_cast<std::uint32_t>(cell_count_size), stream_, &scatter_ends),
                 "failed to launch the CUDA coupled scatter-list kernels");
    }
    check_cuda(
        cuda::launch_advance_coupled(
            species_levels_.data(), previous_device,
            resident.centers ? resident.centers : centers_device,
            resident.shapes ? resident.shapes : shapes_device, growth_device, types_device,
            coupled_instructions_.data(), coupled_species_outputs_.data(),
            coupled_signal_outputs_.data(), coupled_workspace_.data(), coupled_grid_levels_.data(),
            coupled_grid_output_.data(), signal_diffusion_.data(), signal_advection_.data(),
            signal_fixed_values_.data(), signal_reaction_source_.data(),
            signal_reaction_loss_.data(), signal_obstacles_.data(), signal_x_faces_.data(),
            signal_y_faces_.data(), signal_z_faces_.data(), has_velocity_field,
            coupled_cell_signal_rates_.data(), &signal_start_.data()->error, boundaries, shape,
            origin, spacing, dt, static_cast<std::uint32_t>(species_count_size),
            static_cast<std::uint32_t>(signal_count_size),
            static_cast<std::uint32_t>(instruction_count_size),
            static_cast<std::uint32_t>(cell_count_size),
            static_cast<std::uint32_t>(grid_level_count), crank_nicolson, scatter_ends,
            coupled_scatter_cells_.data(), stream_),
        "failed to launch the CUDA coupled kernels");

    constexpr auto invalid = "CUDA coupled kernels produced an invalid value";
    const float* result_device = coupled_grid_output_.data();
    SignalSolveReport report;
    if (crank_nicolson) {
      const auto solve = solve_signal_crank_nicolson(
          coupled_grid_levels_.data(), coupled_grid_output_.data(), signal_diffusion_.data(),
          signal_advection_.data(), signal_fixed_values_.data(), signal_reaction_source_.data(),
          signal_reaction_loss_.data(), signal_obstacles_.data(), signal_x_faces_.data(),
          signal_y_faces_.data(), signal_z_faces_.data(), has_velocity_field,
          &signal_start_.data()->error, boundaries, shape,
          make_float4(spec.spacing.x, spec.spacing.y, spec.spacing.z, 0.0F),
          (crank_nicolson == 2 ? dt : 0.5F * dt), static_cast<std::uint32_t>(signal_count_size),
          static_cast<std::uint32_t>(grid_level_count), spec.solver,
          implicit_scale(grid, crank_nicolson == 2 ? dt : 0.5F * dt), invalid);
      result_device = solve.first;
      report = solve.second;
      if (!report.converged) {
        throw std::runtime_error(
            signal_solve_failure("CUDA Implicit coupled signal solve", spec, report.iterations));
      }
    }

    std::vector<float> next_grid(grid_level_count);
    species_levels_.read(stream_);
    check_cuda(cudaMemcpyAsync(next_grid.data(), result_device, next_grid.size() * sizeof(float),
                               cudaMemcpyDeviceToHost, stream_),
               "failed to download CUDA coupled grid levels");
    std::uint32_t error{};
    if (!crank_nicolson)
      check_cuda(cudaMemcpyAsync(&error, &signal_start_.data()->error, sizeof(error),
                                 cudaMemcpyDeviceToHost, stream_),
                 "failed to download CUDA signal error");
    check_cuda(cudaStreamSynchronize(stream_), "CUDA coupled download failed");
    if (error) throw std::domain_error(invalid);
    // The grid refuses levels it cannot hold, so it takes its own before the
    // species take theirs: a refused step changes neither.
    accepted_levels_.assign(next_grid.begin(), next_grid.end());
    grid.accept_step(std::move(next_grid));
    resident_levels_ = result_device;
    species_levels_.accept(species_state.levels);
    return report;
  }

  [[nodiscard]] std::vector<float> evaluate_cell_rules(const WorldState& state,
                                                       const SignalGrid* grid,
                                                       const CellRulePlan& plan) override {
    activate_device();
    const DrainOnFailure drain{stream_};
    const auto resident = step_device_ ? step_device_->rate_geometry(state.geometry_state())
                                       : cuda::ContactGeometry{};
    const auto launch = detail::plan_cell_rules(state, grid, plan, !resident.centers);
    std::vector<float> results(launch.result_count());
    if (results.empty()) {
      return results;
    }

    // Sample scratch is unused when the plan reads no grid values.
    const auto held = [](std::size_t count) { return std::max<std::size_t>(count, 1); };
    cell_rule_instructions_.reserve(launch.instructions.size(), "cell rule instructions");
    cell_rule_outputs_.reserve(launch.outputs.size(), "cell rule outputs");
    cell_rule_samples_.reserve(held(launch.sample_count()), "cell rule signal samples");
    cell_rule_workspace_.reserve(launch.workspace_count(), "cell rule workspace");
    cell_rule_results_.reserve(results.size(), "cell rule results");
    cell_rule_error_.reserve(1, "cell rule error flag");

    const bool reuse = matches_levels(launch.levels);
    const bool reuse_species = species_levels_.matches(launch.species);
    // A flow refresh can change the grid revision without changing the
    // obstacles. Share the transport mask only on an exact byte match.
    const auto& mask = signal_obstacles_.previous;
    const bool reuse_mask = !launch.solid.empty() && mask.size() == launch.solid.size() &&
                            std::memcmp(mask.data(), launch.solid.data(), mask.size()) == 0;
    const auto [centers_device, shapes_device, growth_device, types_device, species_device,
                properties_device, levels_device, solid_device] =
        inputs_.upload<float4, float4, float, std::int32_t, float, float, float, std::uint8_t>(
            stream_, launch.centers, launch.geometry, launch.growth_rates, launch.cell_types,
            reuse_species ? std::span<const float>{} : launch.species, launch.properties,
            reuse ? std::span<const float>{} : launch.levels,
            reuse_mask ? std::span<const std::uint8_t>{}
                       : std::span<const std::uint8_t>{launch.solid});
    upload_cached(cell_rule_instructions_, launch.instructions,
                  "failed to upload CUDA cell rule instructions");
    upload_cached(cell_rule_outputs_, launch.outputs, "failed to upload CUDA cell rule outputs");
    check_cuda(cudaMemsetAsync(cell_rule_error_.data(), 0, sizeof(std::uint32_t), stream_),
               "failed to clear the CUDA cell rule error flag");

    check_cuda(
        cuda::launch_evaluate_cell_rules(
            resident.centers ? resident.centers : centers_device,
            resident.shapes ? resident.shapes : shapes_device, growth_device, types_device,
            reuse_species ? species_levels_.data() : species_device, properties_device,
            reuse ? resident_levels_ : levels_device,
            reuse_mask ? signal_obstacles_.data() : solid_device, cell_rule_instructions_.data(),
            cell_rule_outputs_.data(), cell_rule_samples_.data(), cell_rule_workspace_.data(),
            cell_rule_results_.data(), cell_rule_error_.data(),
            as_cuda<cuda::device::CellRuleData>(launch.data), stream_),
        "failed to launch the CUDA cell rule kernel");

    std::uint32_t error = 0;
    check_cuda(cudaMemcpyAsync(&error, cell_rule_error_.data(), sizeof(error),
                               cudaMemcpyDeviceToHost, stream_),
               "failed to download the CUDA cell rule error flag");

    copy_to_host(results, cell_rule_results_, "failed to download CUDA cell rule results");
    check_cuda(cudaStreamSynchronize(stream_), "CUDA cell rule download failed");
    detail::check_cell_rule_status(error);
    return results;
  }

  [[nodiscard]] detail::ContactStepDevice& contact_step_device() override {
    activate_device();
    if (!step_device_) {
      step_device_ = cuda::make_contact_step_device(stream_, cell_kernels_, depth_flow_);
    }
    return *step_device_;
  }

  [[nodiscard]] ContactGraph find_cell_contacts(const WorldState& state,
                                                const ContactParameters& parameters) override {
    activate_device();
    return cuda::cell_contacts(cell_kernels_, state, parameters, stream_);
  }

  [[nodiscard]] ExternalContactGraph find_external_contacts(
      const WorldState& state, const ConstraintSet& constraints,
      const ConstraintContactParameters& parameters) override {
    activate_device();
    return cuda::external_contacts(cell_kernels_, state, constraints, parameters, false, stream_);
  }

  [[nodiscard]] ExternalContactGraph find_external_contact_faces(
      const WorldState& state, const ConstraintSet& constraints,
      const ConstraintContactParameters& parameters) override {
    activate_device();
    return cuda::external_contacts(cell_kernels_, state, constraints, parameters, true, stream_);
  }

  [[nodiscard]] std::vector<std::array<float, 6>> flow_drift_rates(const WorldState& state,
                                                                   const SignalGrid& grid,
                                                                   float dt) override {
    activate_device();
    return cuda::flow_drift_rates(cell_kernels_, state, grid, dt, stream_);
  }

  void advance_flow_drift(WorldState& state, const SignalGrid& grid, float dt,
                          const FlowDriftParameters& parameters) override {
    activate_device();
    cuda::advance_flow_drift(cell_kernels_, state, grid, dt, parameters, stream_);
  }

  [[nodiscard]] ContactSolveResult solve_contact_forces(
      const ContactSystem& system, std::span<const float> initial_multipliers,
      const ContactSolveParameters& parameters) override {
    activate_device();
    const auto plan = detail::plan_contact_solve(system, initial_multipliers, parameters.tolerance);
    ContactSolveResult result;
    result.multipliers.assign(initial_multipliers.begin(), initial_multipliers.end());
    const auto solve = as_cuda<cuda::device::ContactSolveData>(plan.data);
    if (solve.body_count == 0) {
      return result;
    }
    ensure_contact_dynamics_capacity(solve.body_count, std::max<std::uint32_t>(solve.row_count, 1));
    upload_contact_plan(plan);
    contact_state_.reserve(1, "contact solve state");
    if (solve.row_count == 0) {
      // Without contacts every cell moves with its drift and grows freely.
      cuda::launch_contact_respond(contact_rows_.data(), contact_bodies_.data(),
                                   contact_multipliers_[0].data(), contact_gaps_[0].data(),
                                   contact_incidence_offsets_.data(),
                                   contact_incidence_entries_.data(), contact_response_.data(),
                                   contact_state_.data(), solve, 0, stream_);
      check_cuda(cudaGetLastError(), "failed to launch the CUDA contact-respond kernel");
      result.response = download_contact_response(solve.body_count);
      return result;
    }
    const auto bound = contact_system_diagonal_bound(system);
    if (!std::isfinite(bound) || bound <= 0.0F) {
      throw std::invalid_argument("contact system has no positive diagonal");
    }
    const auto first_step_length = 1.0F / bound;
    if (solve.row_count <= contact_solve_block_rows) {
      // One block runs the whole solve, so the host waits once.
      cuda::launch_contact_solve(
          contact_rows_.data(), contact_bodies_.data(), contact_multipliers_[0].data(),
          contact_multipliers_[1].data(), contact_gaps_[0].data(), contact_gaps_[1].data(),
          contact_incidence_offsets_.data(), contact_incidence_entries_.data(),
          contact_response_.data(), contact_state_.data(), solve, parameters.max_iterations,
          first_step_length, stream_);
      check_cuda(cudaGetLastError(), "failed to launch the CUDA contact-solve kernel");
    } else {
      // A step at a time over the whole device, a batch of steps per wait.
      // The device stops itself when the solve is done, so the steps left in
      // a batch do nothing.
      float4* const partials[2] = {contact_reduce_[0].data(), contact_reduce_[1].data()};
      std::size_t current = 0;
      const auto encode = [&](std::uint32_t project, std::uint32_t initial, float first) {
        const auto next = 1 - current;
        cuda::launch_contact_respond(
            contact_rows_.data(), contact_bodies_.data(), contact_multipliers_[current].data(),
            contact_gaps_[current].data(), contact_incidence_offsets_.data(),
            contact_incidence_entries_.data(), contact_response_.data(), contact_state_.data(),
            solve, project, stream_);
        cuda::launch_contact_terms(contact_rows_.data(), contact_response_.data(),
                                   contact_multipliers_[current].data(),
                                   contact_gaps_[current].data(), contact_multipliers_[next].data(),
                                   contact_gaps_[next].data(), partials, contact_state_.data(),
                                   solve, initial, first, parameters.max_iterations, stream_);
        check_cuda(cudaGetLastError(), "failed to launch the CUDA contact step kernels");
      };
      encode(0, 1, first_step_length);
      for (;;) {
        for (std::uint32_t index = 0; index < contact_solve_batch; ++index) {
          encode(1, 0, 0.0F);
          current = 1 - current;
        }
        if (read_contact_state().done != 0) {
          break;
        }
      }
    }
    const auto state = read_contact_state();
    result.report = detail::device_contact_solve_report(
        state.iterations, state.residual, std::max(parameters.tolerance, state.floor));
    copy_to_host(result.multipliers, contact_multipliers_[state.iterations % 2],
                 "failed to download CUDA contact multipliers");
    check_cuda(cudaStreamSynchronize(stream_), "CUDA contact multiplier download failed");
    result.response = download_contact_response(solve.body_count);
    return result;
  }

  std::shared_ptr<const detail::ResidentDeposit> deposit_and_refresh(
      SignalGrid& grid, std::span<const float> mobility,
      const DepthAveragedFlowParameters& parameters, const DepositCells& cells, float radius,
      std::array<double, 3>& received) override {
    activate_device();
    return depth_flow_.deposit_and_refresh(grid, mobility, parameters, cells, radius, received,
                                           cell_kernels_, stream_);
  }

  bool refresh_depth_flow(SignalGrid& grid, std::span<const float> mobility,
                          const DepthAveragedFlowParameters& parameters,
                          std::array<double, 3>& received) override {
    activate_device();
    return depth_flow_.refresh(grid, mobility, parameters, received, stream_);
  }

  [[nodiscard]] DepthAveragedFlowResult solve_depth_averaged_flow(
      const SignalGridSpec& spec, std::span<const float> mobility,
      const DepthAveragedFlowParameters& parameters) override {
    activate_device();
    return cuda::solve_depth_averaged_flow(depth_flow_, spec, mobility, parameters, stream_);
  }

  [[nodiscard]] DepthAveragedPortFlowResult solve_depth_averaged_port_flow(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> mobility,
      const DepthAveragedPortFlowParameters& parameters) override {
    activate_device();
    return cuda::solve_depth_averaged_port_flow(depth_flow_, spec, ports, mobility, parameters,
                                                stream_);
  }

  [[nodiscard]] ResolvedFlowResult solve_resolved_flow(
      const SignalGridSpec& spec, std::span<const float> drag,
      const ResolvedFlowParameters& parameters) override {
    activate_device();
    return cuda::solve_resolved_flow(resolved_flow_, spec, drag, parameters, stream_);
  }

  [[nodiscard]] ResolvedPortFlowResult solve_resolved_port_flow(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
      const ResolvedPortFlowParameters& parameters) override {
    activate_device();
    return cuda::solve_resolved_port_flow(resolved_flow_, spec, ports, drag, parameters, stream_);
  }

  [[nodiscard]] InertialFlowResult advance_inertial_flow(
      const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
      const FlowState& state, const InertialFlowParameters& parameters) override {
    activate_device();
    return cuda::advance_inertial_flow(resolved_flow_, spec, ports, drag, state, parameters,
                                       stream_);
  }

  [[nodiscard]] std::vector<float> wall_shear_stress(const SignalGridSpec& spec,
                                                     float viscosity) override {
    activate_device();
    return cuda::wall_shear_stress(spec, viscosity, stream_);
  }

  [[nodiscard]] BiomassDeposit deposit_biomass(
      const SignalGridSpec& spec, const DepositCells& cells,
      const BiomassDepositParameters& parameters) override {
    activate_device();
    return cuda::deposit_biomass(cell_kernels_, spec, cells, parameters, stream_);
  }

 private:
  void activate_device() {
    check_cuda(cudaSetDevice(device_index_), "failed to activate the CUDA device");
  }

  void ensure_species_capacity(std::size_t cell_count, std::size_t instruction_count,
                               std::size_t species_count, std::size_t workspace_count) {
    species_centers_.reserve(cell_count, "species cell centers");
    species_geometry_.reserve(cell_count, "species cell geometry");
    growth_rates_.reserve(cell_count, "species growth rates");
    species_cell_types_.reserve(cell_count, "species cell types");
    species_instructions_.reserve(instruction_count, "species rate instructions");
    species_outputs_.reserve(species_count, "species rate outputs");
    species_workspace_.reserve(workspace_count, "species rate workspace");
    species_error_.reserve(1, "species error flag");
  }

  // What the transport kernels are told of the grid on the device.
  struct GridStatics {
    cuda::SignalGridBoundariesGpu boundaries{};
    cuda::SignalGridShapeGpu shape{};
    std::uint32_t has_velocity_field{0};
    cuda::SignalFluidGpu fluid{};
  };

  // Which allocation a buffer was last cleared in, and for which obstacles.
  struct ObstacleClearance {
    const float* data{nullptr};
    std::uint64_t stamp{0};
  };

  // The transport kernels write fluid levels only, so a buffer they write
  // must hold zero wherever the grid has an obstacle. A buffer does once it
  // has been cleared for the obstacles the device holds.
  void clear_obstacle_levels(CudaBuffer<float>& buffer, ObstacleClearance& cleared,
                             std::size_t level_count) {
    if (cleared.data == buffer.data() && cleared.stamp == obstacle_stamp_) {
      return;
    }
    check_cuda(cudaMemsetAsync(buffer.data(), 0, level_count * sizeof(float), stream_),
               "failed to clear a CUDA signal-grid buffer");
    cleared = {.data = buffer.data(), .stamp = obstacle_stamp_};
  }

  // Puts on the device everything transport reads of a grid besides its
  // levels: coefficients, reaction field, obstacles, face velocities,
  // boundary values and the list of fluid sites. They change only with the
  // grid's specification, so a step whose grid the device already holds
  // uploads nothing.
  static float implicit_scale(const SignalGrid& grid, float dt) {
    if (const auto* field = detail::GridAccess::resident(grid))
      return std::max(1.0F, 1.0F - dt * field->least_diagonal);
    return grid.layout().implicit_operator_scale(dt);
  }

  const GridStatics& sync_grid(const SignalGrid& grid) {
    if (grid.revision() == grid_revision_) {
      return grid_statics_;
    }
    grid_revision_ = 0;
    const auto& spec = detail::GridAccess::metadata(grid);
    const auto level_count = spec.level_count();
    const auto signal_count = spec.signal_count;
    const auto boundary_table = detail::fixed_boundary_table(spec);
    std::vector<std::uint32_t> sites;
    if (detail::GridAccess::resident(grid)) {
      for (std::size_t i = 0; i < spec.site_count(); ++i)
        if (!spec.solid_site(i)) sites.push_back(static_cast<std::uint32_t>(i));
    }
    const auto& fluid = detail::GridAccess::resident(grid) ? sites : grid.layout().fluid_sites;
    // A refresh usually changes only values. Reuse the graph when all its
    // bindings survive. Value arguments are checked by the graph key.
    if (signal_count > signal_diffusion_.capacity() ||
        level_count > signal_reaction_source_.capacity() ||
        spec.site_count() > signal_obstacles_.capacity() ||
        spec.x_face_count() > signal_x_faces_.capacity() ||
        spec.y_face_count() > signal_y_faces_.capacity() ||
        spec.z_face_count() > signal_z_faces_.capacity() ||
        boundary_table.values.size() > signal_fixed_values_.capacity() ||
        fluid.size() > signal_fluid_sites_.capacity()) {
      for (auto& graph : signal_graphs_) graph.reset();
    }
    signal_diffusion_.reserve(signal_count, "signal-grid diffusion");
    signal_advection_.reserve(signal_count, "signal-grid advection");
    signal_reaction_source_.reserve(level_count, "signal-grid affine sources");
    signal_reaction_loss_.reserve(level_count, "signal-grid affine losses");
    signal_obstacles_.reserve(spec.site_count(), "signal-grid obstacles");
    signal_x_faces_.reserve(std::max<std::size_t>(spec.x_face_count(), 1), "signal x faces");
    signal_y_faces_.reserve(std::max<std::size_t>(spec.y_face_count(), 1), "signal y faces");
    signal_z_faces_.reserve(std::max<std::size_t>(spec.z_face_count(), 1), "signal z faces");

    std::vector<float4> advection;
    advection.reserve(signal_count);
    for (const auto velocity : spec.advection) {
      advection.push_back(make_float4(velocity.x, velocity.y, velocity.z, 0.0F));
    }
    signal_fixed_values_.reserve(boundary_table.values.size(), "signal-grid boundary values");
    std::vector<float> reaction_source(level_count, 0.0F);
    std::vector<float> reaction_loss(level_count, 0.0F);
    if (spec.reaction.has_value()) {
      reaction_source = spec.reaction->source_rates;
      reaction_loss = spec.reaction->loss_rates;
    }
    std::vector<std::uint8_t> obstacles(spec.site_count(), 0);
    if (spec.has_obstacles()) {
      obstacles = spec.obstacles;
    }
    signal_fluid_sites_.reserve(std::max<std::size_t>(fluid.size(), 1), "signal-grid fluid sites");

    upload_cached(signal_diffusion_, spec.diffusion, "failed to upload CUDA signal-grid diffusion");
    upload_cached(signal_advection_, advection, "failed to upload CUDA signal-grid advection");
    upload_cached(signal_fixed_values_, boundary_table.values,
                  "failed to upload CUDA signal-grid boundary values");
    upload_cached(signal_reaction_source_, reaction_source,
                  "failed to upload CUDA signal-grid affine sources");
    upload_cached(signal_reaction_loss_, reaction_loss,
                  "failed to upload CUDA signal-grid affine losses");
    upload_cached(signal_obstacles_, obstacles, "failed to upload CUDA signal-grid obstacles");
    if (detail::GridAccess::flowing(grid)) {
      const float* resident = depth_flow_.resident_field(grid);
      if (resident) {
        // Preserve the stable addresses captured by transport graphs.
        const auto bind = [&](PlanBuffer<float>& target, std::size_t count) {
          target.previous.clear();
          check_cuda(cudaMemcpyAsync(target.data(), resident, count * sizeof(float),
                                     cudaMemcpyDeviceToDevice, stream_),
                     "failed to bind reconstructed signal velocities");
          resident += count;
        };
        bind(signal_x_faces_, spec.x_face_count());
        bind(signal_y_faces_, spec.y_face_count());
        bind(signal_z_faces_, spec.z_face_count());
      } else {
        const auto& field = *grid.spec().velocity_field;
        upload_cached(signal_x_faces_, field.x_faces, "failed to upload CUDA signal x faces");
        upload_cached(signal_y_faces_, field.y_faces, "failed to upload CUDA signal y faces");
        upload_cached(signal_z_faces_, field.z_faces, "failed to upload CUDA signal z faces");
      }
    }
    if (!fluid.empty()) {
      upload_cached(signal_fluid_sites_, fluid, "failed to upload CUDA signal-grid fluid sites");
    }
    if (obstacles != grid_obstacles_) {
      grid_obstacles_ = std::move(obstacles);
      ++obstacle_stamp_;
    }

    grid_statics_.boundaries = {
        .x_lower = static_cast<std::uint32_t>(spec.x_lower.kind),
        .x_upper = static_cast<std::uint32_t>(spec.x_upper.kind),
        .y_lower = static_cast<std::uint32_t>(spec.y_lower.kind),
        .y_upper = static_cast<std::uint32_t>(spec.y_upper.kind),
        .z_lower = static_cast<std::uint32_t>(spec.z_lower.kind),
        .z_upper = static_cast<std::uint32_t>(spec.z_upper.kind),
        .offsets = {},
        .advection_scheme = static_cast<std::uint32_t>(spec.advection_scheme),
    };
    std::copy(boundary_table.offsets.begin(), boundary_table.offsets.end(),
              grid_statics_.boundaries.offsets);
    grid_statics_.shape = {
        .x = spec.shape.x,
        .y = spec.shape.y,
        .z = spec.shape.z,
        .sites = static_cast<std::uint32_t>(spec.site_count()),
    };
    grid_statics_.has_velocity_field =
        static_cast<std::uint32_t>(detail::GridAccess::flowing(grid));
    grid_statics_.fluid = {.sites = signal_fluid_sites_.data(),
                           .count = static_cast<std::uint32_t>(fluid.size())};
    grid_revision_ = grid.revision();
    return grid_statics_;
  }

  void ensure_signal_solve_capacity(std::uint32_t level_count) {
    if (level_count > signal_cn_a_.capacity())
      for (auto& graph : signal_graphs_) graph.reset();
    signal_cn_a_.reserve(level_count, "signal Jacobi field A");
    signal_cn_b_.reserve(level_count, "signal Jacobi field B");
    clear_obstacle_levels(signal_cn_a_, signal_cn_a_cleared_, level_count);
    clear_obstacle_levels(signal_cn_b_, signal_cn_b_cleared_, level_count);
    signal_cn_terms_.reserve(level_count, "signal residual terms");
    signal_cn_reduce_a_.reserve(cuda::signal_tiles(level_count), "signal reduction A");
    signal_cn_reduce_b_.reserve(cuda::signal_tiles(level_count), "signal reduction B");
  }

  // Put the initial residual and RHS norm side by side for one host read.
  // A final single-tile reduction can write directly into the requested slot.
  void reduce_signal_terms(std::uint32_t term_count, float* sum) {
    if (term_count == 0) {
      check_cuda(cudaMemsetAsync(sum, 0, sizeof(float), stream_), "failed to zero CUDA signal sum");
      return;
    }
    if (term_count == 1) {
      check_cuda(cudaMemcpyAsync(sum, signal_cn_terms_.data(), sizeof(float),
                                 cudaMemcpyDeviceToDevice, stream_),
                 "failed to copy CUDA signal sum");
      return;
    }
    const float* input = signal_cn_terms_.data();
    float* output = signal_cn_reduce_a_.data();
    auto element_count = term_count;
    while (element_count > 1) {
      if (element_count <= cuda::signal_tile) output = sum;
      cuda::launch_reduce_sum_pairs(input, output, element_count, stream_);
      check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-reduction kernel");
      input = output;
      output = output == signal_cn_reduce_a_.data() ? signal_cn_reduce_b_.data()
                                                    : signal_cn_reduce_a_.data();
      element_count = cuda::signal_tiles(element_count);
    }
  }

  void enqueue_signal_norms(const float* current, const float* right_hand_side,
                            const float* diffusion, const float4* advection,
                            const float* fixed_values, const float* reaction_source,
                            const float* reaction_loss, const std::uint8_t* obstacles,
                            const float* x_faces, const float* y_faces, const float* z_faces,
                            std::uint32_t has_velocity_field,
                            cuda::SignalGridBoundariesGpu boundaries,
                            cuda::SignalGridShapeGpu shape, float4 spacing, float half_dt,
                            std::uint32_t signal_count) {
    // This prefix has no host decisions until both reductions are complete.
    signal_graphs_.back().run(
        stream_,
        [&] {
          cuda::launch_signal_crank_nicolson_residual_terms(
              current, right_hand_side, signal_cn_terms_.data(), diffusion, advection, fixed_values,
              reaction_source, reaction_loss, obstacles, x_faces, y_faces, z_faces,
              has_velocity_field, boundaries, shape, spacing, half_dt, signal_count,
              grid_statics_.fluid, stream_);
          check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-residual kernel");
          const auto count = signal_count * grid_statics_.fluid.count;
          reduce_signal_terms(cuda::signal_tiles(count), signal_start_.data()->sums);
          cuda::launch_signal_square_terms(right_hand_side, signal_cn_terms_.data(), signal_count,
                                           grid_statics_.shape.sites, grid_statics_.fluid, stream_);
          check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-norm kernel");
          reduce_signal_terms(count, signal_start_.data()->sums + 1);
        },
        current, right_hand_side, spacing, half_dt, signal_count, boundaries, shape,
        has_velocity_field, grid_statics_.fluid.count);
  }

  [[nodiscard]] std::pair<const float*, SignalSolveReport> solve_signal_crank_nicolson(
      const float* initial, const float* right_hand_side, const float* diffusion,
      const float4* advection, const float* fixed_values, const float* reaction_source,
      const float* reaction_loss, const std::uint8_t* obstacles, const float* x_faces,
      const float* y_faces, const float* z_faces, std::uint32_t has_velocity_field,
      std::uint32_t* error, cuda::SignalGridBoundariesGpu boundaries,
      cuda::SignalGridShapeGpu shape, float4 spacing, float dt, std::uint32_t signal_count,
      std::uint32_t level_count, const SignalSolveParameters& parameters, float operator_scale,
      const char* invalid) {
    ensure_signal_solve_capacity(level_count);
    const auto half_dt = dt;
    const float* current = initial;
    enqueue_signal_norms(initial, right_hand_side, diffusion, advection, fixed_values,
                         reaction_source, reaction_loss, obstacles, x_faces, y_faces, z_faces,
                         has_velocity_field, boundaries, shape, spacing, half_dt, signal_count);
    const bool grouped = signal_count * grid_statics_.fluid.count <= cuda::signal_group_limit;
    // Longer solves amortize the host read over more sweeps. History only
    // changes submission size. The shared driver still controls the budget.
    const auto batch = grouped ? 16U : next_signal_batch_;
    signal_sweep_state_.reserve(1, "signal sweep state");
    auto* state = signal_sweep_state_.data();
    cuda::launch_signal_start(signal_start_.data()->sums, error, state, level_count, operator_scale,
                              parameters.absolute_tolerance, parameters.relative_tolerance,
                              stream_);
    check_cuda(cudaGetLastError(), "failed to initialize CUDA signal convergence");
    const auto run_batch = [&](std::uint32_t count) {
      const auto* gate = &state->done;
      const auto term_count = signal_count * grid_statics_.fluid.count;
      // Sweeps write the two scratch iterates in turn, never the one the
      // solve started from.
      auto* first = current == signal_cn_a_.data() ? signal_cn_b_.data() : signal_cn_a_.data();
      auto* second = first == signal_cn_a_.data() ? signal_cn_b_.data() : signal_cn_a_.data();
      if (grouped) {
        cuda::launch_signal_grouped(current, first, second, right_hand_side, diffusion, advection,
                                    fixed_values, reaction_source, reaction_loss, obstacles,
                                    x_faces, y_faces, z_faces, has_velocity_field, error,
                                    boundaries, shape, spacing, half_dt, signal_count,
                                    grid_statics_.fluid, state, level_count, count, stream_);
        check_cuda(cudaGetLastError(), "failed to launch grouped CUDA signal sweeps");
      } else {
        const auto binding = current == signal_cn_a_.data()   ? 1U
                             : current == signal_cn_b_.data() ? 2U
                                                              : 0U;
        const auto slot = batch == 4 ? 0U : batch == 8 ? 1U : 2U;
        auto& graph = signal_graphs_[3 * slot + binding];
        graph.run(
            stream_,
            [&] {
              const float* from = current;
              for (std::uint32_t sweep = 0; sweep < count; ++sweep) {
                float* to = from == signal_cn_a_.data() ? signal_cn_b_.data() : signal_cn_a_.data();

                cuda::launch_signal_crank_nicolson_jacobi(
                    from, to, right_hand_side, diffusion, advection, fixed_values, reaction_source,
                    reaction_loss, obstacles, x_faces, y_faces, z_faces, has_velocity_field, error,
                    boundaries, shape, spacing, half_dt, signal_count, grid_statics_.fluid, stream_,
                    gate);
                check_cuda(cudaGetLastError(), "failed to launch the CUDA signal Jacobi kernel");
                cuda::launch_signal_crank_nicolson_residual_terms(
                    to, right_hand_side, signal_cn_terms_.data(), diffusion, advection,
                    fixed_values, reaction_source, reaction_loss, obstacles, x_faces, y_faces,
                    z_faces, has_velocity_field, boundaries, shape, spacing, half_dt, signal_count,
                    grid_statics_.fluid, stream_, gate);
                check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-residual kernel");
                const float* input = signal_cn_terms_.data();
                float* output = signal_cn_reduce_a_.data();
                auto element_count = cuda::signal_tiles(term_count);
                while (element_count > cuda::signal_tile) {
                  cuda::launch_reduce_sum_pairs(input, output, element_count, stream_, gate);
                  check_cuda(cudaGetLastError(),
                             "failed to launch the CUDA signal-reduction kernel");
                  input = output;
                  output = output == signal_cn_reduce_a_.data() ? signal_cn_reduce_b_.data()
                                                                : signal_cn_reduce_a_.data();
                  element_count = cuda::signal_tiles(element_count);
                }
                cuda::launch_signal_sweep_check(input, element_count, error, state, level_count,
                                                term_count, stream_);
                check_cuda(cudaGetLastError(), "failed to launch the CUDA sweep-check kernel");
                from = to;
              }
            },
            current, right_hand_side, error, spacing, half_dt, signal_count, count, boundaries,
            shape, has_velocity_field, grid_statics_.fluid.count);
      }
      cuda::SignalSweepStateGpu result{};
      check_cuda(cudaMemcpyAsync(&result, state, sizeof(result), cudaMemcpyDeviceToHost, stream_),
                 "failed to download the CUDA signal sweep state");
      check_cuda(cudaStreamSynchronize(stream_), "CUDA signal Jacobi batch failed");
      if (result.iterations) current = result.iterations % 2 ? first : second;
      return result;
    };

    // Read the starting norms and first gated batch together. The common
    // driver still owns the stopping policy and iteration accounting.
    auto result = run_batch(std::min(batch, parameters.max_iterations));
    if (result.initial_error) throw std::domain_error(invalid);
    bool first_batch = true;
    const detail::SignalJacobiOperations operations{
        .initial_residual_rms = [&] { return result.initial_rms; },
        .right_hand_side_rms = [&] { return result.rhs_rms; },
        .operator_scale = operator_scale,
        .begin_sweeps = [] {},
        .sweep_batch =
            [&](std::uint32_t count, float) {
              if (!first_batch) {
                // Keep the original threshold for the entire solve.
                check_cuda(cudaMemsetAsync(state, 0, offsetof(cuda::SignalSweepStateGpu, threshold),
                                           stream_),
                           "failed to clear CUDA signal batch progress");
                result = run_batch(count);
              }
              first_batch = false;
              return detail::SignalSweepBatch{
                  .iterations = result.iterations,
                  .residual_rms = result.residual_rms,
                  .valid = result.invalid == 0,
              };
            },
        .batch = batch,
    };
    const auto report = detail::solve_signal_jacobi(operations, parameters);
    if (!grouped && report.converged) {
      next_signal_batch_ = report.iterations <= 4 ? 4U : report.iterations <= 8 ? 8U : 16U;
    }
    return {current, report};
  }

  void ensure_contact_dynamics_capacity(std::size_t body_count, std::size_t row_count) {
    contact_bodies_.reserve(body_count, "contact bodies");
    contact_response_.reserve(body_count, "contact response");
    contact_incidence_offsets_.reserve(body_count + 1, "contact incidence offsets");
    contact_rows_.reserve(row_count, "contact rows");
    contact_incidence_entries_.reserve(row_count * 2, "contact incidence entries");
    const auto partials =
        (row_count + shared::contact_reduction_width - 1) / shared::contact_reduction_width;
    for (std::size_t index = 0; index < 2; ++index) {
      contact_multipliers_[index].reserve(row_count, "contact multipliers");
      contact_gaps_[index].reserve(2 * row_count, "contact gaps");
      contact_reduce_[index].reserve(partials, "contact partial sums");
    }
  }

  // The same bytes as a host-side shared structure, in its CUDA spelling.
  template <typename Cuda, typename Host>
  [[nodiscard]] static Cuda as_cuda(const Host& value) {
    static_assert(sizeof(Cuda) == sizeof(Host));
    Cuda result;
    std::memcpy(&result, &value, sizeof(result));
    return result;
  }

  template <typename Cuda, typename Host>
  void upload_bytes(CudaBuffer<Cuda>& destination, const std::vector<Host>& source,
                    const char* operation) {
    static_assert(sizeof(Cuda) == sizeof(Host));
    check_cuda(cudaMemcpyAsync(destination.data(), source.data(), source.size() * sizeof(Host),
                               cudaMemcpyHostToDevice, stream_),
               operation);
  }

  // Uploads nothing from an empty span.
  void upload_contact_plan(const detail::ContactSolvePlan& plan) {
    upload_bytes(contact_rows_, plan.rows, "failed to upload CUDA contact rows");
    upload_bytes(contact_bodies_, plan.bodies, "failed to upload CUDA contact bodies");
    upload_bytes(contact_incidence_offsets_, plan.incidence_offsets,
                 "failed to upload CUDA contact incidence offsets");
    upload_bytes(contact_incidence_entries_, plan.incidence_entries,
                 "failed to upload CUDA contact incidence entries");
    upload_bytes(contact_multipliers_[0], plan.multipliers,
                 "failed to upload CUDA contact multipliers");
  }

  [[nodiscard]] cuda::device::ContactSolveState read_contact_state() {
    cuda::device::ContactSolveState state{};
    check_cuda(cudaMemcpyAsync(&state, contact_state_.data(), sizeof(state), cudaMemcpyDeviceToHost,
                               stream_),
               "failed to download the CUDA contact solve state");
    check_cuda(cudaStreamSynchronize(stream_), "CUDA contact solve failed");
    return state;
  }

  // These buffers are only read by kernels. An identical representation
  // implies an identical logical length and no intervening reallocation.
  template <typename T, typename Range>
  void upload_cached(PlanBuffer<T>& destination, const Range& source, const char* operation) {
    static_assert(sizeof(T) == sizeof(*source.data()));
    auto& previous = destination.previous;
    const auto size = source.size() * sizeof(T);
    if (!size) return;
    if (previous.size() == size && std::memcmp(previous.data(), source.data(), size) == 0) return;
    // Own temporary grid inputs until the next result read. A failed call
    // can leave uploads queued, so drain those before replacing their bytes.
    const auto* bytes = reinterpret_cast<const std::byte*>(source.data());
    previous.assign(bytes, bytes + size);
    const auto status =
        cudaMemcpyAsync(destination.data(), previous.data(), size, cudaMemcpyHostToDevice, stream_);
    if (status != cudaSuccess) {
      previous.clear();
      check_cuda(status, operation);
    }
  }
  template <typename T, typename Range>
  void copy_to_device(CudaBuffer<T>& destination, const Range& source, const char* operation) {
    static_assert(sizeof(T) == sizeof(*source.data()));
    // The backend stream is nonblocking; a default-stream cudaMemcpy can race its kernels.
    check_cuda(cudaMemcpyAsync(destination.data(), source.data(), source.size() * sizeof(T),
                               cudaMemcpyHostToDevice, stream_),
               operation);
  }

  [[nodiscard]] ContactResponse download_contact_response(std::uint32_t body_count) {
    std::vector<device::ContactResponse> packed(body_count);
    static_assert(sizeof(device::ContactResponse) == sizeof(cuda::device::ContactResponse));
    check_cuda(cudaMemcpyAsync(packed.data(), contact_response_.data(),
                               packed.size() * sizeof(cuda::device::ContactResponse),
                               cudaMemcpyDeviceToHost, stream_),
               "failed to download the CUDA contact response");
    check_cuda(cudaStreamSynchronize(stream_), "CUDA contact response download failed");
    return detail::unpack_contact_response(packed);
  }

  template <typename T>
  void copy_to_host(std::vector<T>& destination, const CudaBuffer<T>& source,
                    const char* operation) {
    check_cuda(cudaMemcpyAsync(destination.data(), source.data(), destination.size() * sizeof(T),
                               cudaMemcpyDeviceToHost, stream_),
               operation);
  }

  // Systems of up to this many rows are solved in one block. Above it, the
  // solve spreads over the whole device a batch of steps at a time.
  static constexpr std::uint32_t contact_solve_block_rows = 4096;
  // Steps launched before the host waits, above that size.
  static constexpr std::uint32_t contact_solve_batch = 32;
  // Start with a short batch and adapt only after a successful solve.
  std::uint32_t next_signal_batch_{4};

  int device_index_{0};
  cudaDeviceProp device_properties_{};
  cudaStream_t stream_{nullptr};
  std::unique_ptr<cuda::ContactDevice> step_device_;
  cuda::DepthFlowState depth_flow_;
  cuda::CellKernelState cell_kernels_;
  cuda::ResolvedFlowState resolved_flow_;

  std::vector<float4> rate_centers_, rate_shapes_;
  std::vector<cuda::RateInstructionGpu> rate_instructions_;
  ResidentField lengths_, species_levels_;
  PlanBuffer<float> growth_rates_;
  PlanBuffer<float4> species_centers_, species_geometry_;
  PlanBuffer<std::int32_t> species_cell_types_;
  PlanBuffer<cuda::RateInstructionGpu> species_instructions_;
  PlanBuffer<std::uint32_t> species_outputs_;
  CudaBuffer<float> species_workspace_;
  CudaBuffer<std::uint32_t> species_error_;

  CudaBuffer<float> signal_levels_;
  CudaBuffer<float> signal_output_;
  PlanBuffer<float> signal_diffusion_;
  PlanBuffer<float4> signal_advection_;
  PlanBuffer<float> signal_fixed_values_;
  PlanBuffer<float> signal_reaction_source_;
  PlanBuffer<float> signal_reaction_loss_;
  PlanBuffer<std::uint8_t> signal_obstacles_;
  PlanBuffer<float> signal_x_faces_;
  PlanBuffer<float> signal_y_faces_;
  PlanBuffer<float> signal_z_faces_;
  PlanBuffer<std::uint32_t> signal_fluid_sites_;
  // Both input kernels write every active RHS value even on failure. Reduce
  // into scratch and validate the error flag with the norms before any sweep.
  struct SignalStart {
    std::uint32_t error;
    float sums[2];
  };
  CudaBuffer<SignalStart> signal_start_;
  // The grid specification the transport buffers hold, zero for none, and
  // what the kernels are told of it.
  std::uint64_t grid_revision_{0};
  GridStatics grid_statics_;
  // The obstacle mask on the device, and a number that changes with it.
  std::vector<std::uint8_t> grid_obstacles_;
  std::uint64_t obstacle_stamp_{0};
  ObstacleClearance signal_output_cleared_;
  ObstacleClearance signal_cn_a_cleared_;
  ObstacleClearance signal_cn_b_cleared_;
  CudaBuffer<float> signal_cn_a_;
  CudaBuffer<float> signal_cn_b_;
  CudaBuffer<float> signal_cn_terms_;
  CudaBuffer<float> signal_cn_reduce_a_;
  CudaBuffer<float> signal_cn_reduce_b_;

  bool matches_levels(std::span<const float> levels) const {
    return resident_levels_ && !levels.empty() && levels.size() == accepted_levels_.size() &&
           std::memcmp(levels.data(), accepted_levels_.data(), levels.size_bytes()) == 0;
  }
  const float* resident_levels_{};
  std::vector<float> accepted_levels_;
  PackedInputs inputs_;
  PlanBuffer<cuda::RateInstructionGpu> coupled_instructions_;
  PlanBuffer<std::uint32_t> coupled_species_outputs_;
  PlanBuffer<std::uint32_t> coupled_signal_outputs_;
  CudaBuffer<float> coupled_workspace_;
  CudaBuffer<float> coupled_cell_signal_rates_;
  CudaBuffer<uint2> coupled_scatter_stencils_;
  CudaBuffer<std::uint32_t> coupled_scatter_cells_;
  CudaBuffer<std::uint32_t> coupled_scatter_counts_;
  CudaBuffer<std::uint32_t> coupled_scatter_cursors_;
  CudaBuffer<unsigned char> coupled_scan_;
  CudaBuffer<std::uint32_t> coupled_merge_;
  std::size_t coupled_grid_capacity_{};
  CudaBuffer<float> coupled_grid_levels_;
  CudaBuffer<float> coupled_grid_output_;

  PlanBuffer<cuda::RateInstructionGpu> cell_rule_instructions_;
  PlanBuffer<std::uint32_t> cell_rule_outputs_;
  CudaBuffer<float> cell_rule_samples_;
  CudaBuffer<float> cell_rule_workspace_;
  CudaBuffer<float> cell_rule_results_;
  CudaBuffer<std::uint32_t> cell_rule_error_;

  CudaBuffer<cuda::device::ContactRowData> contact_rows_;
  CudaBuffer<cuda::device::ContactBodyData> contact_bodies_;
  CudaBuffer<cuda::device::ContactResponse> contact_response_;
  CudaBuffer<cuda::device::ContactSolveState> contact_state_;
  CudaBuffer<cuda::SignalSweepStateGpu> signal_sweep_state_;
  CudaBuffer<std::uint32_t> contact_incidence_offsets_;
  CudaBuffer<std::uint32_t> contact_incidence_entries_;
  std::array<CudaBuffer<float>, 2> contact_multipliers_;
  std::array<CudaBuffer<float>, 2> contact_gaps_;
  std::array<CudaBuffer<float4>, 2> contact_reduce_;
  // Three input bindings for each batch size, plus the initial norm graph.
  std::array<cuda::LaunchGraph, 10> signal_graphs_;
};

// A backend that leaves out any provider method is abstract.
static_assert(!std::is_abstract_v<CudaBackend>, "the CUDA backend must implement every provider");

}  // namespace

std::unique_ptr<ComputeBackend> make_cuda_backend(std::uint32_t device_index) {
  return std::make_unique<CudaBackend>(device_index);
}

std::size_t cuda_backend_device_count() noexcept {
  int device_count = 0;
  const auto result = cudaGetDeviceCount(&device_count);
  if (result != cudaSuccess) {
    static_cast<void>(cudaGetLastError());
    return 0;
  }
  return device_count > 0 ? static_cast<std::size_t>(device_count) : 0;
}

}  // namespace microsimulator

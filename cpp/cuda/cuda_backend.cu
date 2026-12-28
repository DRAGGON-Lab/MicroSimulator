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
#include "core/rate_launch.hpp"
#include "core/reaction_launch.hpp"
#include "core/shared_constants.hpp"
#include "core/signal_jacobi.hpp"
#include "cuda_buffer.cuh"
#include "cuda_cell_weights.cuh"
#include "cuda_contact_step.cuh"
#include "cuda_deposition.cuh"
#include "cuda_flow.cuh"
#include "cuda_graph.cuh"
#include "cuda_packed_inputs.cuh"
#include "kernels/coupled_rates.cuh"
#include "kernels/signals.cuh"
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

class CudaBackend final : public ComputeBackend {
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

  std::optional<SignalSolveReport> advance_rates(WorldState& state, SignalGrid* grid,
                                                 std::span<const FluidContact> contacts,
                                                 const RatePlan& plan,
                                                 std::span<const float> previous_lengths,
                                                 std::span<const float> increments,
                                                 float dt) override {
    activate_device();
    const DrainOnFailure drain{stream_};
    const auto launch =
        detail::plan_rates(state, grid, contacts, plan, previous_lengths, increments, dt);
    if (launch.cell_count == 0 && grid == nullptr) {
      return std::nullopt;
    }

    // Reuse only the exact last accepted field. The next solve can overwrite
    // either Jacobi scratch buffer, so consume this binding before any reserve.
    const auto* prior =
        grid != nullptr && matches_levels(grid->levels()) ? resident_levels_ : nullptr;
    if (grid != nullptr) {
      resident_levels_ = nullptr;
      sync_grid(*grid, dt);
    }
    coupled_species_levels_.reserve(launch.species_level_count(), "coupled species levels");
    coupled_instructions_.reserve(launch.instruction_count, "coupled rate instructions");
    coupled_species_outputs_.reserve(launch.species_count, "coupled species outputs");
    coupled_signal_outputs_.reserve(launch.signal_count, "coupled signal outputs");
    coupled_workspace_.reserve(launch.workspace_count(), "coupled rate workspace");
    coupled_cell_signal_rates_.reserve(launch.cell_signal_count(), "coupled cell signal rates");
    coupled_cell_readings_.reserve(launch.cell_signal_count(), "coupled cell readings");
    if (launch.level_count > coupled_grid_capacity_) {
      for (auto& graph : signal_graphs_) graph.reset();
      coupled_grid_capacity_ = launch.level_count;
    }
    coupled_grid_levels_.reserve(launch.level_count, "coupled grid levels");
    coupled_grid_output_.reserve(launch.level_count, "coupled grid output");
    signal_start_.reserve(1, "signal status");

    auto species_levels = state.species_state().levels;
    if (!species_levels.empty()) {
      copy_to_device(coupled_species_levels_, species_levels,
                     "failed to upload CUDA coupled species levels");
    }
    const auto [centers_device, shapes_device, growth_device, types_device, properties_device,
                tents_device, shares_device] =
        inputs_.upload<float4, float4, float, std::int32_t, float, float4, float>(
            stream_, launch.centers, launch.geometry, launch.growth_rates, launch.cell_types,
            launch.properties, launch.exchange.centers, launch.exchange.shares);
    upload_cached(coupled_instructions_, launch.instructions,
                  "failed to upload CUDA coupled instructions");
    upload_cached(coupled_species_outputs_, launch.species_outputs,
                  "failed to upload CUDA coupled species outputs");
    upload_cached(coupled_signal_outputs_, launch.signal_outputs,
                  "failed to upload CUDA coupled signal outputs");
    if (prior != nullptr) {
      if (prior != coupled_grid_levels_.data())
        check_cuda(
            cudaMemcpyAsync(coupled_grid_levels_.data(), prior, launch.level_count * sizeof(float),
                            cudaMemcpyDeviceToDevice, stream_),
            "failed to reuse CUDA coupled levels");
    } else if (grid != nullptr) {
      copy_to_device(coupled_grid_levels_, grid->levels(),
                     "failed to upload CUDA coupled grid levels");
    }
    check_cuda(cudaMemsetAsync(&signal_start_.data()->error, 0, sizeof(std::uint32_t), stream_),
               "failed to clear the CUDA coupled error flag");

    if (launch.exchanges()) {
      cell_weights_.launch_weights(launch.exchange, tents_device, shares_device,
                                   signal_obstacles_.data(), stream_);
      cell_weights_.launch_site_cells(stream_);
    }
    check_cuda(
        cuda::launch_advance_coupled(
            coupled_species_levels_.data(), properties_device, centers_device, shapes_device,
            growth_device, types_device, coupled_instructions_.data(),
            coupled_species_outputs_.data(), coupled_signal_outputs_.data(),
            coupled_workspace_.data(), coupled_grid_levels_.data(), coupled_grid_output_.data(),
            coupled_cell_readings_.data(), coupled_cell_signal_rates_.data(),
            &signal_start_.data()->error, cell_weights_.view(), dt, launch.species_count,
            launch.property_count, launch.signal_count, launch.instruction_count, launch.cell_count,
            launch.exchanges() ? launch.level_count : 0, cell_weights_.site_ends(),
            cell_weights_.site_cells(), stream_),
        "failed to launch the CUDA coupled kernels");

    std::optional<SignalSolveReport> report;
    const float* result = nullptr;
    std::uint32_t error = 0;
    std::vector<float> next_species(launch.species_level_count());
    std::vector<float> next_grid(launch.level_count);
    if (grid != nullptr) {
      if (!launch.exchanges()) {
        check_cuda(cudaMemsetAsync(coupled_grid_output_.data(), 0,
                                   launch.level_count * sizeof(float), stream_),
                   "failed to clear what cells add to the CUDA grid");
      }
      std::tie(result, report) =
          solve_signal_implicit(*grid, coupled_grid_levels_.data(), coupled_grid_output_.data());
      check_cuda(cudaMemcpyAsync(next_grid.data(), result, next_grid.size() * sizeof(float),
                                 cudaMemcpyDeviceToHost, stream_),
                 "failed to download CUDA coupled grid levels");
    } else {
      check_cuda(cudaMemcpyAsync(&error, &signal_start_.data()->error, sizeof(error),
                                 cudaMemcpyDeviceToHost, stream_),
                 "failed to download the CUDA rate error flag");
    }
    if (!next_species.empty()) {
      copy_to_host(next_species, coupled_species_levels_, "failed to download CUDA species levels");
    }
    check_cuda(cudaStreamSynchronize(stream_), "CUDA rate execution failed");
    if (error != 0) {
      throw std::domain_error("CUDA rate kernels produced a non-finite value");
    }
    // The grid refuses levels it cannot hold, so it takes its own before the
    // species take theirs: a refused step changes neither.
    if (grid != nullptr) {
      accepted_levels_.assign(next_grid.begin(), next_grid.end());
      grid->accept_step(std::move(next_grid));
      resident_levels_ = result;
    }
    std::ranges::copy(next_species, species_levels.begin());
    return report;
  }

  [[nodiscard]] std::vector<float> evaluate_cell_rules(const WorldState& state,
                                                       const SignalGrid* grid,
                                                       std::span<const FluidContact> contacts,
                                                       const CellRulePlan& plan) override {
    activate_device();
    const DrainOnFailure drain{stream_};
    const auto launch = detail::plan_cell_rules(state, grid, contacts, plan);
    std::vector<float> results(launch.result_count());
    if (results.empty()) {
      return results;
    }

    const auto rules = upload_cell_rules(launch);
    cell_rule_results_.reserve(results.size(), "cell rule results");
    cell_rule_error_.reserve(1, "cell rule error flag");
    check_cuda(cudaMemsetAsync(cell_rule_error_.data(), 0, sizeof(std::uint32_t), stream_),
               "failed to clear the CUDA cell rule error flag");
    check_cuda(cuda::launch_evaluate_cell_rules(
                   rules.centers, rules.shapes, rules.growth_rates, rules.cell_types, rules.species,
                   rules.properties, rules.levels, cell_rule_instructions_.data(),
                   cell_rule_outputs_.data(), cell_rule_samples_.data(),
                   cell_rule_workspace_.data(), cell_rule_results_.data(), cell_rule_error_.data(),
                   as_cuda<cuda::device::CellRuleData>(launch.data), cell_weights_.view(), stream_),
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

  void advance_reactions(WorldState& state, const SignalGrid* grid,
                         std::span<const FluidContact> contacts, const ReactionPlan& plan,
                         std::span<const std::uint64_t> streams, float dt) override {
    activate_device();
    const DrainOnFailure drain{stream_};
    const auto launch = detail::plan_reactions(state, grid, contacts, plan, streams, dt);
    const auto rules = upload_cell_rules(launch.rules);
    const auto [ends_device, changes_device, streams_device, progress_device] =
        reaction_inputs_.upload<std::uint32_t, cuda::device::CountChange, std::uint64_t,
                                cuda::device::ReactionProgress>(
            stream_, launch.change_ends, launch.changes, launch.streams, launch.progress);
    cell_rule_error_.reserve(1, "reaction status");
    std::uint32_t status = 0;
    do {
      check_cuda(cudaMemsetAsync(cell_rule_error_.data(), 0, sizeof(std::uint32_t), stream_),
                 "failed to clear the CUDA reaction status");
      check_cuda(
          cuda::launch_advance_reactions(
              rules.centers, rules.shapes, rules.growth_rates, rules.cell_types, rules.species,
              rules.properties, rules.levels, cell_rule_instructions_.data(),
              cell_rule_outputs_.data(), cell_rule_samples_.data(), cell_rule_workspace_.data(),
              ends_device, changes_device, streams_device, progress_device, cell_rule_error_.data(),
              as_cuda<cuda::device::CellRuleData>(launch.rules.data),
              as_cuda<cuda::device::ReactionData>(launch.data), cell_weights_.view(), stream_),
          "failed to launch the CUDA reaction kernel");
      check_cuda(cudaMemcpyAsync(&status, cell_rule_error_.data(), sizeof(status),
                                 cudaMemcpyDeviceToHost, stream_),
                 "failed to download the CUDA reaction status");
      check_cuda(cudaStreamSynchronize(stream_), "CUDA reaction execution failed");
    } while (detail::reactions_unfinished(status));
    auto counts = state.property_state().values;
    check_cuda(cudaMemcpyAsync(counts.data(), rules.properties, counts.size_bytes(),
                               cudaMemcpyDeviceToHost, stream_),
               "failed to download CUDA reaction counts");
    check_cuda(cudaStreamSynchronize(stream_), "CUDA reaction download failed");
  }

  [[nodiscard]] detail::ContactStepDevice& contact_step_device() override {
    activate_device();
    if (!step_device_) {
      step_device_ = cuda::make_contact_step_device(stream_);
    }
    return *step_device_;
  }

  [[nodiscard]] FlowResult solve_flow(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                                      const FlowParameters& parameters) override {
    activate_device();
    return cuda::solve_flow(depth_flow_, resolved_flow_, spec, ports, parameters, stream_);
  }

  [[nodiscard]] BiomassDeposit deposit_biomass(
      const SignalGridSpec& spec, const DepositCells& cells,
      const BiomassDepositParameters& parameters) override {
    activate_device();
    return cuda::deposit_biomass(deposition_, cell_weights_, spec, cells, parameters, stream_);
  }

 private:
  // Where the device holds what the program of a cell rule plan reads.
  struct CellRuleInputs {
    float4* centers;
    float4* shapes;
    float* growth_rates;
    std::int32_t* cell_types;
    float* species;
    float* properties;
    const float* levels;
  };

  // Puts them there, weighs the cells against the grid, and makes room for
  // what the program samples and works out.
  CellRuleInputs upload_cell_rules(const detail::CellRuleLaunch& launch) {
    // Sample scratch is unused when the plan reads no grid values.
    const auto held = [](std::size_t count) { return std::max<std::size_t>(count, 1); };
    cell_rule_instructions_.reserve(launch.instructions.size(), "cell rule instructions");
    cell_rule_outputs_.reserve(launch.outputs.size(), "cell rule outputs");
    cell_rule_samples_.reserve(held(launch.sample_count()), "cell rule signal samples");
    cell_rule_workspace_.reserve(launch.workspace_count(), "cell rule workspace");
    const bool reuse = matches_levels(launch.levels);
    const auto [centers, shapes, growth_rates, cell_types, species, properties, levels, solid,
                tents, shares] = inputs_.upload<float4, float4, float, std::int32_t, float, float,
                                                float, std::uint8_t, float4, float>(
        stream_, launch.centers, launch.geometry, launch.growth_rates, launch.cell_types,
        launch.species, launch.properties, reuse ? std::span<const float>{} : launch.levels,
        launch.solid, launch.exchange.centers, launch.exchange.shares);
    upload_cached(cell_rule_instructions_, launch.instructions,
                  "failed to upload CUDA cell rule instructions");
    upload_cached(cell_rule_outputs_, launch.outputs, "failed to upload CUDA cell rule outputs");
    cell_weights_.launch_weights(launch.exchange, tents, shares, solid, stream_);
    return {centers,
            shapes,
            growth_rates,
            cell_types,
            species,
            properties,
            reuse ? resident_levels_ : levels};
  }

  void activate_device() {
    check_cuda(cudaSetDevice(device_index_), "failed to activate the CUDA device");
  }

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
  void sync_grid(const SignalGrid& grid, float dt) {
    grid_operator_.dt = dt;
    if (grid.revision() == grid_revision_) {
      return;
    }
    grid_revision_ = 0;
    const auto& spec = grid.spec();
    const auto level_count = spec.level_count();
    const auto signal_count = spec.signal_count;
    const auto boundary_table = detail::fixed_boundary_table(spec);
    const auto& fluid = grid.layout().fluid_sites;
    // A refresh usually changes only values. Reuse the graph when all its
    // bindings survive. Value arguments are checked by the graph key.
    if (signal_count > signal_diffusion_.capacity() ||
        spec.diffusion_share.size() > signal_diffusion_share_.capacity() ||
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
    signal_diffusion_share_.reserve(std::max<std::size_t>(spec.diffusion_share.size(), 1),
                                    "signal-grid diffusion share");
    signal_reaction_source_.reserve(level_count, "signal-grid affine sources");
    signal_reaction_loss_.reserve(level_count, "signal-grid affine losses");
    signal_obstacles_.reserve(spec.site_count(), "signal-grid obstacles");
    signal_x_faces_.reserve(std::max<std::size_t>(spec.x_face_count(), 1), "signal x faces");
    signal_y_faces_.reserve(std::max<std::size_t>(spec.y_face_count(), 1), "signal y faces");
    signal_z_faces_.reserve(std::max<std::size_t>(spec.z_face_count(), 1), "signal z faces");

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
    if (!spec.diffusion_share.empty()) {
      upload_cached(signal_diffusion_share_, spec.diffusion_share,
                    "failed to upload CUDA signal-grid diffusion share");
    }
    upload_cached(signal_fixed_values_, boundary_table.values,
                  "failed to upload CUDA signal-grid boundary values");
    upload_cached(signal_reaction_source_, reaction_source,
                  "failed to upload CUDA signal-grid affine sources");
    upload_cached(signal_reaction_loss_, reaction_loss,
                  "failed to upload CUDA signal-grid affine losses");
    upload_cached(signal_obstacles_, obstacles, "failed to upload CUDA signal-grid obstacles");
    if (spec.velocity_field.has_value()) {
      upload_cached(signal_x_faces_, spec.velocity_field->x_faces,
                    "failed to upload CUDA signal x faces");
      upload_cached(signal_y_faces_, spec.velocity_field->y_faces,
                    "failed to upload CUDA signal y faces");
      upload_cached(signal_z_faces_, spec.velocity_field->z_faces,
                    "failed to upload CUDA signal z faces");
    }
    if (!fluid.empty()) {
      upload_cached(signal_fluid_sites_, fluid, "failed to upload CUDA signal-grid fluid sites");
    }
    if (obstacles != grid_obstacles_) {
      grid_obstacles_ = std::move(obstacles);
      ++obstacle_stamp_;
    }

    grid_operator_.boundaries = {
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
              grid_operator_.boundaries.offsets);
    grid_operator_.shape = {
        .x = spec.shape.x,
        .y = spec.shape.y,
        .z = spec.shape.z,
        .sites = static_cast<std::uint32_t>(spec.site_count()),
    };
    grid_operator_.spacing = make_float4(spec.spacing.x, spec.spacing.y, spec.spacing.z, 0.0F);
    grid_operator_.has_velocity_field = static_cast<std::uint32_t>(spec.velocity_field.has_value());
    grid_operator_.signal_count = static_cast<std::uint32_t>(signal_count);
    grid_operator_.diffusion = signal_diffusion_.data();
    grid_operator_.diffusion_share =
        spec.diffusion_share.empty() ? nullptr : signal_diffusion_share_.data();
    grid_operator_.fixed_values = signal_fixed_values_.data();
    grid_operator_.reaction_source = signal_reaction_source_.data();
    grid_operator_.reaction_loss = signal_reaction_loss_.data();
    grid_operator_.obstacles = signal_obstacles_.data();
    grid_operator_.x_faces = signal_x_faces_.data();
    grid_operator_.y_faces = signal_y_faces_.data();
    grid_operator_.z_faces = signal_z_faces_.data();
    grid_operator_.fluid = {.sites = signal_fluid_sites_.data(),
                            .count = static_cast<std::uint32_t>(fluid.size())};
    grid_revision_ = grid.revision();
  }

  void ensure_signal_solve_capacity(std::uint32_t level_count) {
    if (level_count > signal_solve_a_.capacity())
      for (auto& graph : signal_graphs_) graph.reset();
    signal_solve_a_.reserve(level_count, "signal Jacobi field A");
    signal_solve_b_.reserve(level_count, "signal Jacobi field B");
    clear_obstacle_levels(signal_solve_a_, signal_solve_a_cleared_, level_count);
    clear_obstacle_levels(signal_solve_b_, signal_solve_b_cleared_, level_count);
    signal_solve_terms_.reserve(level_count, "signal residual terms");
    signal_solve_reduce_a_.reserve(cuda::signal_tiles(level_count), "signal reduction A");
    signal_solve_reduce_b_.reserve(cuda::signal_tiles(level_count), "signal reduction B");
  }

  // Put the initial residual and the size of the RHS side by side for one host read.
  // A final single-tile reduction can write directly into the requested slot.
  void reduce_signal_terms(std::uint32_t term_count, float* largest) {
    if (term_count == 0) {
      check_cuda(cudaMemsetAsync(largest, 0, sizeof(float), stream_),
                 "failed to zero a CUDA signal norm");
      return;
    }
    if (term_count == 1) {
      check_cuda(cudaMemcpyAsync(largest, signal_solve_terms_.data(), sizeof(float),
                                 cudaMemcpyDeviceToDevice, stream_),
                 "failed to copy a CUDA signal norm");
      return;
    }
    const float* input = signal_solve_terms_.data();
    float* output = signal_solve_reduce_a_.data();
    auto element_count = term_count;
    while (element_count > 1) {
      if (element_count <= cuda::signal_tile) output = largest;
      cuda::launch_reduce_max_pairs(input, output, element_count, stream_);
      check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-reduction kernel");
      input = output;
      output = output == signal_solve_reduce_a_.data() ? signal_solve_reduce_b_.data()
                                                       : signal_solve_reduce_a_.data();
      element_count = cuda::signal_tiles(element_count);
    }
  }

  // Completes the right-hand side first.
  [[nodiscard]] std::array<float, 2> begin_signal_solve(const float* current,
                                                        float* right_hand_side) {
    // This prefix has no host decisions until both reductions are complete.
    signal_graphs_.back().run(
        stream_,
        [&] {
          cuda::launch_begin_signal_change(right_hand_side, grid_operator_, stream_);
          check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-change kernel");
          cuda::launch_signal_implicit_residual_terms(
              current, right_hand_side, signal_solve_terms_.data(), grid_operator_, stream_);
          check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-residual kernel");
          const auto count = grid_operator_.level_count();
          reduce_signal_terms(cuda::signal_tiles(count), signal_start_.data()->sizes);
          cuda::launch_signal_size_terms(right_hand_side, signal_solve_terms_.data(),
                                         grid_operator_, stream_);
          check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-norm kernel");
          reduce_signal_terms(count, signal_start_.data()->sizes + 1);
        },
        current, right_hand_side, grid_operator_.levels, grid_operator_.spacing, grid_operator_.dt,
        grid_operator_.signal_count, grid_operator_.boundaries, grid_operator_.shape,
        grid_operator_.has_velocity_field, grid_operator_.fluid.count);
    SignalStart start{};
    check_cuda(cudaMemcpyAsync(&start, signal_start_.data(), sizeof(start), cudaMemcpyDeviceToHost,
                               stream_),
               "failed to download CUDA signal status");
    check_cuda(cudaStreamSynchronize(stream_), "CUDA signal norms failed");
    if (start.error) throw std::domain_error("CUDA rate kernels produced a non-finite value");
    return {start.sizes[0], start.sizes[1]};
  }

  // The largest size of a field's fluid levels.
  [[nodiscard]] float signal_field_size(const float* field) {
    auto* size = signal_start_.data()->sizes;
    cuda::launch_signal_size_terms(field, signal_solve_terms_.data(), grid_operator_, stream_);
    check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-norm kernel");
    reduce_signal_terms(grid_operator_.level_count(), size);
    float result = 0.0F;
    check_cuda(cudaMemcpyAsync(&result, size, sizeof(result), cudaMemcpyDeviceToHost, stream_),
               "failed to download a CUDA signal norm");
    check_cuda(cudaStreamSynchronize(stream_), "CUDA signal norm failed");
    return result;
  }

  // Takes the implicit step of the grid on the device from `levels`, and
  // returns where the new levels are. `right_hand_side` holds what the cells
  // add over the step. The solve is for the change of the levels.
  [[nodiscard]] std::pair<const float*, SignalSolveReport> solve_signal_implicit(
      const SignalGrid& grid, const float* levels, float* right_hand_side) {
    const auto& spec = grid.spec();
    const auto level_count = static_cast<std::uint32_t>(spec.level_count());
    auto* error = &signal_start_.data()->error;
    ensure_signal_solve_capacity(level_count);
    grid_operator_.levels = levels;
    check_cuda(cudaMemsetAsync(signal_solve_a_.data(), 0, level_count * sizeof(float), stream_),
               "failed to clear the CUDA signal change");
    const float* current = signal_solve_a_.data();
    const auto norms = begin_signal_solve(current, right_hand_side);
    const bool grouped = grid_operator_.level_count() <= cuda::signal_group_limit;
    // Longer solves amortize the host read over more sweeps. History only
    // changes submission size. The shared driver still controls the budget.
    const auto batch = grouped ? 16U : next_signal_batch_;
    const detail::SignalJacobiOperations operations{
        .initial_residual = [&] { return norms[0]; },
        .right_hand_side_size = [&] { return norms[1]; },
        .level_size = [&] { return signal_field_size(levels); },
        .operator_scale = grid.layout().implicit_operator_scale(grid_operator_.dt),
        .begin_sweeps =
            [&] {
              check_cuda(cudaMemsetAsync(error, 0, sizeof(std::uint32_t), stream_),
                         "failed to clear the CUDA signal solver error flag");
            },
        .sweep_batch =
            [&](std::uint32_t count, float threshold) {
              signal_sweep_state_.reserve(1, "signal sweep state");
              auto* state = signal_sweep_state_.data();
              check_cuda(cudaMemsetAsync(state, 0, sizeof(cuda::SignalSweepStateGpu), stream_),
                         "failed to clear the CUDA signal sweep state");
              const auto* gate = &state->done;
              const auto term_count = grid_operator_.level_count();
              // Sweeps write the two iterates in turn.
              auto* first = current == signal_solve_a_.data() ? signal_solve_b_.data()
                                                              : signal_solve_a_.data();
              auto* second =
                  first == signal_solve_a_.data() ? signal_solve_b_.data() : signal_solve_a_.data();
              if (grouped) {
                cuda::launch_signal_grouped(current, first, second, right_hand_side, grid_operator_,
                                            error, state, threshold, count, stream_);
                check_cuda(cudaGetLastError(), "failed to launch grouped CUDA signal sweeps");
              } else {
                check_cuda(cudaMemcpyAsync(&state->threshold, &threshold, sizeof(float),
                                           cudaMemcpyHostToDevice, stream_),
                           "upload signal threshold");
                const auto binding = current == signal_solve_a_.data() ? 0U : 1U;
                const auto slot = batch == 4 ? 0U : batch == 8 ? 1U : 2U;
                auto& graph = signal_graphs_[2 * slot + binding];
                graph.run(
                    stream_,
                    [&] {
                      const float* from = current;
                      for (std::uint32_t sweep = 0; sweep < count; ++sweep) {
                        float* to = from == signal_solve_a_.data() ? signal_solve_b_.data()
                                                                   : signal_solve_a_.data();

                        cuda::launch_signal_implicit_jacobi(from, to, right_hand_side,
                                                            grid_operator_, error, stream_, gate);
                        check_cuda(cudaGetLastError(),
                                   "failed to launch the CUDA signal Jacobi kernel");
                        cuda::launch_signal_implicit_residual_terms(to, right_hand_side,
                                                                    signal_solve_terms_.data(),
                                                                    grid_operator_, stream_, gate);
                        check_cuda(cudaGetLastError(),
                                   "failed to launch the CUDA signal-residual kernel");
                        const float* input = signal_solve_terms_.data();
                        float* output = signal_solve_reduce_a_.data();
                        auto element_count = cuda::signal_tiles(term_count);
                        while (element_count > cuda::signal_tile) {
                          cuda::launch_reduce_max_pairs(input, output, element_count, stream_,
                                                        gate);
                          check_cuda(cudaGetLastError(),
                                     "failed to launch the CUDA signal-reduction kernel");
                          input = output;
                          output = output == signal_solve_reduce_a_.data()
                                       ? signal_solve_reduce_b_.data()
                                       : signal_solve_reduce_a_.data();
                          element_count = cuda::signal_tiles(element_count);
                        }
                        cuda::launch_signal_sweep_check(input, element_count, error, state,
                                                        term_count, stream_);
                        check_cuda(cudaGetLastError(),
                                   "failed to launch the CUDA sweep-check kernel");
                        from = to;
                      }
                    },
                    current, right_hand_side, error, grid_operator_.levels, grid_operator_.spacing,
                    grid_operator_.dt, grid_operator_.signal_count, count,
                    grid_operator_.boundaries, grid_operator_.shape,
                    grid_operator_.has_velocity_field, grid_operator_.fluid.count);
              }
              cuda::SignalSweepStateGpu result{};
              check_cuda(
                  cudaMemcpyAsync(&result, state, sizeof(result), cudaMemcpyDeviceToHost, stream_),
                  "failed to download the CUDA signal sweep state");
              check_cuda(cudaStreamSynchronize(stream_), "CUDA signal Jacobi batch failed");
              if (result.iterations) current = result.iterations % 2 ? first : second;
              return detail::SignalSweepBatch{
                  .iterations = result.iterations,
                  .residual = result.residual,
                  .valid = result.invalid == 0,
              };
            },
        .batch = batch,
    };
    const auto report = detail::solve_signal_jacobi(operations, spec.solver, grid_operator_.dt);
    if (!report.converged) {
      throw std::runtime_error(
          signal_solve_failure("CUDA implicit signal solve", spec, report.iterations));
    }
    if (!grouped) {
      next_signal_batch_ = report.iterations <= 4 ? 4U : report.iterations <= 8 ? 8U : 16U;
    }
    auto* result =
        current == signal_solve_a_.data() ? signal_solve_b_.data() : signal_solve_a_.data();
    cuda::launch_add_signal_change(current, result, grid_operator_, stream_);
    check_cuda(cudaGetLastError(), "failed to launch the CUDA signal-change kernel");
    return {result, report};
  }

  // The same bytes as a host-side shared structure, in its CUDA spelling.
  template <typename Cuda, typename Host>
  [[nodiscard]] static Cuda as_cuda(const Host& value) {
    static_assert(sizeof(Cuda) == sizeof(Host));
    Cuda result;
    std::memcpy(&result, &value, sizeof(result));
    return result;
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

  template <typename T>
  void copy_to_host(std::vector<T>& destination, const CudaBuffer<T>& source,
                    const char* operation) {
    check_cuda(cudaMemcpyAsync(destination.data(), source.data(), destination.size() * sizeof(T),
                               cudaMemcpyDeviceToHost, stream_),
               operation);
  }

  // Start with a short batch and adapt only after a successful solve.
  std::uint32_t next_signal_batch_{4};

  int device_index_{0};
  cudaDeviceProp device_properties_{};
  cudaStream_t stream_{nullptr};
  std::unique_ptr<detail::ContactStepDevice> step_device_;
  cuda::DepthFlowState depth_flow_;
  // Weighs the cells of one call at a time, whichever kernels read them.
  cuda::CellWeights cell_weights_;
  cuda::DepositionState deposition_;
  cuda::ResolvedFlowState resolved_flow_;

  PlanBuffer<float> signal_diffusion_;
  PlanBuffer<float> signal_diffusion_share_;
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
    float sizes[2];
  };
  CudaBuffer<SignalStart> signal_start_;
  // The grid specification the transport buffers hold, zero for none, and
  // what the kernels are told of it.
  std::uint64_t grid_revision_{0};
  cuda::SignalOperatorGpu grid_operator_{};
  // The obstacle mask on the device, and a number that changes with it.
  std::vector<std::uint8_t> grid_obstacles_;
  std::uint64_t obstacle_stamp_{0};
  ObstacleClearance signal_solve_a_cleared_;
  ObstacleClearance signal_solve_b_cleared_;
  CudaBuffer<float> signal_solve_a_;
  CudaBuffer<float> signal_solve_b_;
  CudaBuffer<float> signal_solve_terms_;
  CudaBuffer<float> signal_solve_reduce_a_;
  CudaBuffer<float> signal_solve_reduce_b_;

  bool matches_levels(std::span<const float> levels) const {
    return resident_levels_ && !levels.empty() && levels.size() == accepted_levels_.size() &&
           std::memcmp(levels.data(), accepted_levels_.data(), levels.size_bytes()) == 0;
  }
  const float* resident_levels_{};
  std::vector<float> accepted_levels_;
  PackedInputs inputs_;
  CudaBuffer<float> coupled_species_levels_;
  PlanBuffer<cuda::RateInstructionGpu> coupled_instructions_;
  PlanBuffer<std::uint32_t> coupled_species_outputs_;
  PlanBuffer<std::uint32_t> coupled_signal_outputs_;
  CudaBuffer<float> coupled_workspace_;
  CudaBuffer<float> coupled_cell_signal_rates_;
  CudaBuffer<float> coupled_cell_readings_;
  std::size_t coupled_grid_capacity_{};
  CudaBuffer<float> coupled_grid_levels_;
  CudaBuffer<float> coupled_grid_output_;

  PlanBuffer<cuda::RateInstructionGpu> cell_rule_instructions_;
  PlanBuffer<std::uint32_t> cell_rule_outputs_;
  CudaBuffer<float> cell_rule_samples_;
  CudaBuffer<float> cell_rule_workspace_;
  CudaBuffer<float> cell_rule_results_;
  CudaBuffer<std::uint32_t> cell_rule_error_;
  PackedInputs reaction_inputs_;

  CudaBuffer<cuda::SignalSweepStateGpu> signal_sweep_state_;
  // Two input bindings for each batch size, plus the initial norm graph.
  std::array<cuda::LaunchGraph, 7> signal_graphs_;
};

// A backend that leaves out any method is abstract.
static_assert(!std::is_abstract_v<CudaBackend>, "the CUDA backend must implement every method");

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

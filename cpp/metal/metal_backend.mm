#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

#include "core/boundary_values.hpp"
#include "core/cell_rule_launch.hpp"
#include "core/device_types.hpp"
#include "core/rate_launch.hpp"
#include "core/reaction_launch.hpp"
#include "core/shared_constants.hpp"
#include "core/signal_jacobi.hpp"
#include "metal_contact_step.hpp"
#include "metal_deposition.hpp"
#include "metal_flow.hpp"
#include "metal_support.hpp"
#include "microsimulator/backend.hpp"
#include "microsimulator/metal/coupled_rates_source.hpp"
#include "microsimulator/metal/signals_source.hpp"

namespace microsimulator {
namespace {

using MetalFloat2 = device::float2;
using MetalUInt2 = device::uint2;
using MetalFloat4 = device::float4;
using MetalUInt4 = device::uint4;
using MetalRateInstruction = device::RateInstruction;
using MetalGridShape = device::GridShape;
using MetalSweepState = device::SignalSweepState;

using metal::Buffer;
using metal::compile_library;
using metal::dispatch;
using metal::make_pipeline;
using metal::wait_for_command;

// Writes a grid's boundary kinds and fixed reservoir concentrations as the
// transport kernels read them, growing `buffer` to hold the concentrations.
// The result is the six boundary kinds, the six block offsets of
// detail::FixedBoundaryTable, and the grid's advection scheme.
std::array<std::uint32_t, 14> write_boundaries(id<MTLDevice> device, const SignalGridSpec& spec,
                                               Buffer& buffer) {
  const auto table = detail::fixed_boundary_table(spec);
  buffer.write(device, table.values, "signal-grid boundary values");
  constexpr std::array<GridFace, 6> faces{GridFace::x_lower, GridFace::x_upper, GridFace::y_lower,
                                          GridFace::y_upper, GridFace::z_lower, GridFace::z_upper};
  std::array<std::uint32_t, 14> boundaries{};
  for (std::size_t face = 0; face < faces.size(); ++face) {
    boundaries[face] = static_cast<std::uint32_t>(spec.boundary(faces[face]).kind);
    boundaries[faces.size() + face] = table.offsets[face];
  }
  boundaries[12] = static_cast<std::uint32_t>(spec.advection_scheme);
  return boundaries;
}

class MetalBackend final : public ComputeBackend {
 public:
  explicit MetalBackend(std::uint32_t device_index) : device_index_(device_index) {
    @autoreleasepool {
      device_ = metal::select_device(device_index_);
      queue_ = metal::make_queue(device_);

      const auto signals = compile_library(device_, metal::signals_source, "signals", nil);
      signals_implicit_jacobi_pipeline_ = make_pipeline(device_, signals, @"implicit_jacobi");
      signals_implicit_residual_pipeline_ =
          make_pipeline(device_, signals, @"implicit_residual_terms");
      signals_square_pipeline_ = make_pipeline(device_, signals, @"signal_square_terms");
      signals_sweep_check_pipeline_ = make_pipeline(device_, signals, @"signal_sweep_check");
      signals_reduce_pipeline_ = make_pipeline(device_, signals, @"reduce_signal_sum_pairs");
      signal_gate_open_.zero(device_, sizeof(std::uint32_t), "signal gate");
      signal_sweep_state_.reserve(device_, sizeof(MetalSweepState), "signal sweep state");

      const auto rates =
          compile_library(device_, metal::coupled_rates_source, "coupled rates", nil);
      coupled_cells_pipeline_ = make_pipeline(device_, rates, @"advance_coupled_cells");
      coupled_grid_pipeline_ = make_pipeline(device_, rates, @"advance_coupled_grid");
      coupled_scatter_stencil_pipeline_ =
          make_pipeline(device_, rates, @"coupled_scatter_stencils");
      coupled_scatter_count_pipeline_ = make_pipeline(device_, rates, @"coupled_scatter_count");
      coupled_scatter_fill_pipeline_ = make_pipeline(device_, rates, @"coupled_scatter_fill");
      coupled_scatter_sort_pipeline_ = make_pipeline(device_, rates, @"coupled_scatter_sort");
      cell_rules_pipeline_ = make_pipeline(device_, rates, @"evaluate_cell_rules");
      reactions_pipeline_ = make_pipeline(device_, rates, @"advance_reactions");
      inclusive_scan_pipeline_ = make_pipeline(device_, rates, @"inclusive_scan_step");

      flow_solver_ = std::make_unique<metal::FlowSolver>(device_index_);
      deposition_ = std::make_unique<metal::Deposition>(device_, queue_);
    }
  }

  [[nodiscard]] BackendInfo info() const override {
    @autoreleasepool {
      const char* device_name = device_.name.UTF8String;
      return {
          .kind = BackendKind::metal,
          .name = "metal",
          .device = device_name == nullptr ? "unknown Apple GPU" : device_name,
          .device_index = device_index_,
          .native = true,
      };
    }
  }

  [[nodiscard]] std::vector<float> evaluate_cell_rules(const WorldState& state,
                                                       const SignalGrid* grid,
                                                       std::span<const FluidContact> contacts,
                                                       const CellRulePlan& plan) override {
    const auto launch = detail::plan_cell_rules(state, grid, contacts, plan);
    std::vector<float> results(launch.result_count());
    if (results.empty()) {
      return results;
    }
    write_cell_rules(launch);
    auto& buffers = cell_rule_buffers_;
    buffers[12].reserve(device_, results.size() * sizeof(float), "cell rule results");
    buffers[13].zero(device_, sizeof(std::uint32_t), "cell rule status");

    @autoreleasepool {
      id<MTLCommandBuffer> command_buffer = [queue_ commandBuffer];
      id<MTLComputeCommandEncoder> encoder = [command_buffer computeCommandEncoder];
      if (command_buffer == nil || encoder == nil) {
        throw std::runtime_error("failed to create a Metal cell-rule command");
      }
      for (std::size_t slot = 0; slot < buffers.size(); ++slot) {
        [encoder setBuffer:buffers[slot] offset:0 atIndex:slot];
      }
      [encoder setBytes:&launch.data length:sizeof(launch.data) atIndex:buffers.size()];
      [encoder setBuffer:cell_rule_contacts_ offset:0 atIndex:buffers.size() + 1];
      dispatch(encoder, cell_rules_pipeline_, launch.data.cell_count);
      [encoder endEncoding];
      wait_for_command(command_buffer, "Metal cell-rule command failed");
    }
    detail::check_cell_rule_status(*buffers[13].data<std::uint32_t>());
    std::memcpy(results.data(), buffers[12].data<float>(), results.size() * sizeof(float));
    return results;
  }

  void advance_reactions(WorldState& state, const SignalGrid* grid,
                         std::span<const FluidContact> contacts, const ReactionPlan& plan,
                         std::span<const std::uint64_t> streams, float dt) override {
    const auto launch = detail::plan_reactions(state, grid, contacts, plan, streams, dt);
    write_cell_rules(launch.rules);
    auto& buffers = reaction_buffers_;
    constexpr auto what = "reaction storage";
    buffers[0].write(device_, launch.change_ends, what);
    buffers[1].write(device_, launch.changes, what);
    buffers[2].write(device_, launch.streams, what);
    buffers[3].write(device_, launch.progress, what);
    const auto& data = launch.rules.data;
    do {
      buffers[4].zero(device_, sizeof(std::uint32_t), what);
      @autoreleasepool {
        id<MTLCommandBuffer> command_buffer = [queue_ commandBuffer];
        id<MTLComputeCommandEncoder> encoder = [command_buffer computeCommandEncoder];
        if (command_buffer == nil || encoder == nil) {
          throw std::runtime_error("failed to create a Metal reaction command");
        }
        constexpr std::size_t inputs = 12;
        for (std::size_t slot = 0; slot < inputs; ++slot) {
          [encoder setBuffer:cell_rule_buffers_[slot] offset:0 atIndex:slot];
        }
        for (std::size_t slot = 0; slot < buffers.size(); ++slot) {
          [encoder setBuffer:buffers[slot] offset:0 atIndex:inputs + slot];
        }
        [encoder setBytes:&data length:sizeof(data) atIndex:inputs + buffers.size()];
        [encoder setBytes:&launch.data
                   length:sizeof(launch.data)
                  atIndex:inputs + buffers.size() + 1];
        [encoder setBuffer:cell_rule_contacts_ offset:0 atIndex:inputs + buffers.size() + 2];
        dispatch(encoder, reactions_pipeline_, data.cell_count);
        [encoder endEncoding];
        wait_for_command(command_buffer, "Metal reaction command failed");
      }
    } while (detail::reactions_unfinished(*buffers[4].data<std::uint32_t>()));
    auto counts = state.property_state().values;
    std::memcpy(counts.data(), cell_rule_buffers_[5].data<float>(), counts.size_bytes());
  }

  std::optional<SignalSolveReport> advance_rates(WorldState& state, SignalGrid* grid,
                                                 std::span<const FluidContact> contacts,
                                                 const RatePlan& plan,
                                                 std::span<const float> previous_lengths,
                                                 std::span<const float> increments,
                                                 float dt) override {
    const auto launch =
        detail::plan_rates(state, grid, contacts, plan, previous_lengths, increments, dt);
    const auto& [shape, origin, spacing] = std::tie(launch.shape, launch.origin, launch.spacing);
    const auto cell_count = launch.cell_count;
    if (cell_count == 0 && grid == nullptr) {
      return std::nullopt;
    }
    auto species_levels = state.species_state().levels;
    coupled_species_levels_.write(device_, species_levels, "coupled species levels");
    coupled_growth_rates_.write(device_, launch.growth_rates, "coupled growth rates");
    coupled_cell_types_.write(device_, launch.cell_types, "coupled cell types");
    coupled_properties_.write(device_, launch.properties, "coupled cell properties");
    coupled_centers_.write(device_, launch.centers, "coupled cell centers");
    coupled_contacts_.write(device_, launch.contacts, "coupled fluid contacts");
    coupled_geometry_.write(device_, launch.geometry, "coupled cell geometry");
    coupled_instructions_.write(device_, launch.instructions, "coupled rate instructions");
    coupled_species_outputs_.write(device_, launch.species_outputs, "coupled species outputs");
    coupled_signal_outputs_.write(device_, launch.signal_outputs, "coupled signal outputs");
    coupled_workspace_.reserve(device_, launch.workspace_count() * sizeof(float),
                               "coupled workspace");
    coupled_cell_signal_rates_.reserve(device_, launch.cell_signal_count() * sizeof(float),
                                       "coupled cell signal rates");
    coupled_error_.zero(device_, sizeof(std::uint32_t), "coupled error flag");
    if (grid != nullptr) {
      coupled_grid_levels_.write(device_, grid->levels(), "coupled grid levels");
      sync_grid(*grid);
    }
    if (launch.exchanges()) {
      coupled_grid_output_.reserve(device_, launch.level_count * sizeof(float),
                                   "coupled grid output");
    }
    // The cell stage binds the grid's buffers, which it reads only for a
    // signal; without a grid any buffer stands in.
    id<MTLBuffer> grid_levels_buffer = grid != nullptr ? coupled_grid_levels_ : coupled_workspace_;
    id<MTLBuffer> obstacles_buffer = grid != nullptr ? signal_obstacles_ : coupled_workspace_;

    const auto species_count = launch.species_count;
    const auto signal_count = launch.signal_count;
    const auto instruction_count = launch.instruction_count;
    const auto level_count = launch.level_count;
    if (cell_count != 0) @autoreleasepool {
        id<MTLCommandBuffer> command_buffer = [queue_ commandBuffer];
        id<MTLComputeCommandEncoder> encoder = [command_buffer computeCommandEncoder];
        if (command_buffer == nil || encoder == nil) {
          throw std::runtime_error("failed to create a Metal coupled-rate command");
        }
        [encoder setBuffer:coupled_species_levels_ offset:0 atIndex:0];
        [encoder setBuffer:coupled_properties_ offset:0 atIndex:1];
        [encoder setBuffer:coupled_centers_ offset:0 atIndex:2];
        [encoder setBuffer:coupled_geometry_ offset:0 atIndex:3];
        [encoder setBuffer:coupled_growth_rates_ offset:0 atIndex:4];
        [encoder setBuffer:coupled_cell_types_ offset:0 atIndex:5];
        [encoder setBuffer:coupled_instructions_ offset:0 atIndex:6];
        [encoder setBuffer:coupled_species_outputs_ offset:0 atIndex:7];
        [encoder setBuffer:coupled_signal_outputs_ offset:0 atIndex:8];
        [encoder setBuffer:coupled_workspace_ offset:0 atIndex:9];
        [encoder setBuffer:grid_levels_buffer offset:0 atIndex:10];
        [encoder setBuffer:coupled_cell_signal_rates_ offset:0 atIndex:11];
        [encoder setBuffer:coupled_error_ offset:0 atIndex:12];
        [encoder setBytes:&shape length:sizeof(shape) atIndex:13];
        [encoder setBytes:&origin length:sizeof(origin) atIndex:14];
        [encoder setBytes:&spacing length:sizeof(spacing) atIndex:15];
        [encoder setBytes:&dt length:sizeof(dt) atIndex:16];
        [encoder setBytes:&species_count length:sizeof(species_count) atIndex:17];
        [encoder setBytes:&signal_count length:sizeof(signal_count) atIndex:18];
        [encoder setBytes:&instruction_count length:sizeof(instruction_count) atIndex:19];
        [encoder setBytes:&cell_count length:sizeof(cell_count) atIndex:20];
        [encoder setBuffer:obstacles_buffer offset:0 atIndex:21];
        [encoder setBytes:&launch.property_count length:sizeof(launch.property_count) atIndex:22];
        [encoder setBuffer:coupled_contacts_ offset:0 atIndex:23];
        dispatch(encoder, coupled_cells_pipeline_, cell_count);
        if (launch.exchanges()) {
          id<MTLBuffer> scatter_ends =
              encode_coupled_scatter_lists(encoder, shape, origin, spacing, cell_count);
          [encoder setBuffer:coupled_grid_levels_ offset:0 atIndex:0];
          [encoder setBuffer:coupled_grid_output_ offset:0 atIndex:1];
          [encoder setBuffer:coupled_contacts_ offset:0 atIndex:2];
          [encoder setBuffer:coupled_cell_signal_rates_ offset:0 atIndex:3];
          [encoder setBuffer:coupled_error_ offset:0 atIndex:4];
          [encoder setBytes:&shape length:sizeof(shape) atIndex:5];
          [encoder setBytes:&origin length:sizeof(origin) atIndex:6];
          [encoder setBytes:&spacing length:sizeof(spacing) atIndex:7];
          [encoder setBytes:&dt length:sizeof(dt) atIndex:8];
          [encoder setBytes:&signal_count length:sizeof(signal_count) atIndex:9];
          [encoder setBytes:&level_count length:sizeof(level_count) atIndex:10];
          [encoder setBuffer:signal_obstacles_ offset:0 atIndex:11];
          [encoder setBuffer:scatter_ends offset:0 atIndex:12];
          [encoder setBuffer:coupled_scatter_cells_ offset:0 atIndex:13];
          dispatch(encoder, coupled_grid_pipeline_, level_count);
        }
        [encoder endEncoding];
        wait_for_command(command_buffer, "Metal rate command failed");
      }

    const auto error = *coupled_error_.data<std::uint32_t>();
    if (error != 0) {
      throw std::domain_error("Metal rate kernels produced a non-finite value");
    }
    std::optional<SignalSolveReport> report;
    if (grid != nullptr) {
      id<MTLBuffer> right_hand_side =
          launch.exchanges() ? coupled_grid_output_ : coupled_grid_levels_;
      id<MTLBuffer> result = nil;
      std::tie(result, report) =
          solve_signal_implicit(*grid, coupled_grid_levels_, right_hand_side, coupled_error_, dt);
      // The grid refuses levels it cannot hold, so it takes its own before the
      // species take theirs: a refused step changes neither.
      const auto* output = static_cast<const float*>(result.contents);
      grid->accept_step(std::vector<float>(output, output + level_count));
    }
    if (launch.species_level_count() != 0) {
      std::memcpy(species_levels.data(), coupled_species_levels_.data<float>(),
                  species_levels.size_bytes());
    }
    return report;
  }

  [[nodiscard]] detail::ContactStepDevice& contact_step_device() override {
    if (!step_device_) {
      step_device_ = metal::make_contact_step_device(device_, queue_);
    }
    return *step_device_;
  }

  [[nodiscard]] FlowResult solve_flow(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                                      const FlowParameters& parameters) override {
    return flow_solver_->solve(spec, ports, parameters);
  }

  [[nodiscard]] BiomassDeposit deposit_biomass(
      const SignalGridSpec& spec, const DepositCells& cells,
      const BiomassDepositParameters& parameters) override {
    return deposition_->deposit(spec, cells, parameters);
  }

 private:
  // Puts on the device what the program of a cell rule plan reads, and makes
  // room for what it samples and works out.
  void write_cell_rules(const detail::CellRuleLaunch& launch) {
    auto& buffers = cell_rule_buffers_;
    constexpr auto what = "cell rule storage";
    buffers[0].write(device_, launch.centers, what);
    buffers[1].write(device_, launch.geometry, what);
    buffers[2].write(device_, launch.growth_rates, what);
    buffers[3].write(device_, launch.cell_types, what);
    buffers[4].write(device_, launch.species, what);
    buffers[5].write(device_, launch.properties, what);
    buffers[6].write(device_, launch.levels, what);
    buffers[7].write(device_, launch.solid, what);
    buffers[8].write(device_, launch.instructions, what);
    buffers[9].write(device_, launch.outputs, what);
    buffers[10].reserve(device_, launch.sample_count() * sizeof(float), what);
    buffers[11].reserve(device_, launch.workspace_count() * sizeof(float), what);
    cell_rule_contacts_.write(device_, launch.contacts, what);
  }

  // What the transport kernels are told of the grid on the device.
  struct GridStatics {
    // The six boundary kinds, the six block offsets of
    // detail::FixedBoundaryTable, and the advection scheme.
    std::array<std::uint32_t, 14> boundary_kinds{};
    std::uint32_t has_velocity_field{0};
    std::uint32_t fluid_count{0};
    std::uint32_t signal_count{0};
    std::uint32_t level_count{0};
    MetalGridShape shape{};
    MetalFloat4 spacing{};

    [[nodiscard]] std::uint32_t fluid_level_count() const noexcept {
      return signal_count * fluid_count;
    }
  };

  // Puts on the device everything transport reads of a grid besides its
  // levels: coefficients, reaction field, obstacles, face velocities,
  // boundary values and the list of fluid sites. They change only with the
  // grid's specification, so a step whose grid the device already holds
  // uploads nothing.
  const GridStatics& sync_grid(const SignalGrid& grid) {
    if (grid.revision() == grid_revision_) {
      return grid_statics_;
    }
    grid_revision_ = 0;
    const auto& spec = grid.spec();
    const auto level_count = spec.level_count();
    const auto sites = spec.site_count();
    signal_diffusion_.write(device_, spec.diffusion, "signal-grid diffusion");
    if (spec.reaction.has_value()) {
      signal_reaction_source_.write(device_, spec.reaction->source_rates,
                                    "signal-grid affine sources");
      signal_reaction_loss_.write(device_, spec.reaction->loss_rates, "signal-grid affine losses");
    } else {
      signal_reaction_source_.zero(device_, level_count * sizeof(float),
                                   "signal-grid affine sources");
      signal_reaction_loss_.zero(device_, level_count * sizeof(float), "signal-grid affine losses");
    }
    // The kernels write fluid levels only, so their output buffers must hold
    // zero wherever this grid has an obstacle. They do unless the device last
    // held a grid with other obstacles.
    const auto replaced = signal_obstacles_.reserve(device_, sites, "signal-grid obstacles");
    auto* obstacles = signal_obstacles_.data<std::uint8_t>();
    auto obstacles_differ = replaced || grid_site_count_ != sites;
    if (spec.has_obstacles()) {
      obstacles_differ =
          obstacles_differ || std::memcmp(obstacles, spec.obstacles.data(), sites) != 0;
      std::memcpy(obstacles, spec.obstacles.data(), sites);
    } else {
      obstacles_differ =
          obstacles_differ ||
          std::any_of(obstacles, obstacles + sites, [](std::uint8_t value) { return value != 0; });
      std::fill_n(obstacles, sites, std::uint8_t{0});
    }
    if (obstacles_differ) {
      for (id<MTLBuffer> buffer : {signal_solve_a_, signal_solve_b_}) {
        if (buffer != nil) {
          std::memset(buffer.contents, 0, buffer.length);
        }
      }
    }
    const SignalGridVelocityField still;
    const auto& field = spec.velocity_field.has_value() ? *spec.velocity_field : still;
    signal_x_faces_.write(device_, field.x_faces, "signal-grid x faces");
    signal_y_faces_.write(device_, field.y_faces, "signal-grid y faces");
    signal_z_faces_.write(device_, field.z_faces, "signal-grid z faces");
    grid_statics_.boundary_kinds = write_boundaries(device_, spec, signal_fixed_values_);
    grid_statics_.boundary_kinds[13] = spec.diffusion_share.empty() ? 0U : 1U;
    signal_diffusion_share_.write(
        device_, spec.diffusion_share.empty() ? std::vector<float>{1.0F} : spec.diffusion_share,
        "signal-grid diffusion share");
    grid_statics_.has_velocity_field = static_cast<std::uint32_t>(spec.velocity_field.has_value());
    const std::span<const std::uint32_t> fluid = grid.layout().fluid_sites;
    signal_fluid_sites_.write(device_, fluid, "signal-grid fluid sites");
    grid_statics_.fluid_count = static_cast<std::uint32_t>(fluid.size());
    grid_statics_.signal_count = static_cast<std::uint32_t>(spec.signal_count);
    grid_statics_.level_count = static_cast<std::uint32_t>(level_count);
    grid_statics_.shape = {spec.shape.x, spec.shape.y, spec.shape.z,
                           static_cast<std::uint32_t>(sites)};
    grid_statics_.spacing = {spec.spacing.x, spec.spacing.y, spec.spacing.z, 0.0F};
    grid_site_count_ = sites;
    grid_revision_ = grid.revision();
    return grid_statics_;
  }

  // Encodes the sum of the first `element_count` terms. Its dispatches do
  // nothing while `gate` holds a nonzero value.
  id<MTLBuffer> encode_signal_reduction(id<MTLComputeCommandEncoder> encoder,
                                        std::uint32_t element_count, id<MTLBuffer> gate) {
    id<MTLBuffer> input = signal_solve_terms_;
    id<MTLBuffer> output = signal_solve_reduce_a_;
    auto count = element_count;
    while (count > 1) {
      const auto output_count = (count + 1) / 2;
      [encoder setBuffer:input offset:0 atIndex:0];
      [encoder setBuffer:output offset:0 atIndex:1];
      [encoder setBytes:&count length:sizeof(count) atIndex:2];
      [encoder setBuffer:gate offset:0 atIndex:3];
      dispatch(encoder, signals_reduce_pipeline_, output_count);
      input = output;
      output = output == signal_solve_reduce_a_ ? signal_solve_reduce_b_ : signal_solve_reduce_a_;
      count = output_count;
    }
    return input;
  }

  // Binds what a transport kernel reads of the grid from `first` on: the
  // boundary kinds, shape, spacing, step, and counts.
  void bind_grid_constants(id<MTLComputeCommandEncoder> encoder, float dt, NSUInteger first) {
    const auto& grid = grid_statics_;
    [encoder setBytes:grid.boundary_kinds.data()
               length:grid.boundary_kinds.size() * sizeof(std::uint32_t)
              atIndex:first];
    [encoder setBytes:&grid.shape length:sizeof(grid.shape) atIndex:first + 1];
    [encoder setBytes:&grid.spacing length:sizeof(grid.spacing) atIndex:first + 2];
    [encoder setBytes:&dt length:sizeof(dt) atIndex:first + 3];
    [encoder setBytes:&grid.signal_count length:sizeof(grid.signal_count) atIndex:first + 4];
    [encoder setBuffer:signal_reaction_source_ offset:0 atIndex:first + 5];
    [encoder setBuffer:signal_reaction_loss_ offset:0 atIndex:first + 6];
    [encoder setBuffer:signal_obstacles_ offset:0 atIndex:first + 7];
    [encoder setBuffer:signal_x_faces_ offset:0 atIndex:first + 8];
    [encoder setBuffer:signal_y_faces_ offset:0 atIndex:first + 9];
    [encoder setBuffer:signal_z_faces_ offset:0 atIndex:first + 10];
    [encoder setBytes:&grid.has_velocity_field
               length:sizeof(grid.has_velocity_field)
              atIndex:first + 11];
    [encoder setBuffer:signal_fluid_sites_ offset:0 atIndex:first + 12];
    [encoder setBytes:&grid.fluid_count length:sizeof(grid.fluid_count) atIndex:first + 13];
    [encoder setBuffer:signal_diffusion_share_ offset:0 atIndex:first + 14];
  }

  // Encodes the sum of an iterate's squared residuals, which does nothing
  // while `gate` holds a nonzero value, and returns the buffer that holds it.
  id<MTLBuffer> encode_signal_residual(id<MTLComputeCommandEncoder> encoder, id<MTLBuffer> current,
                                       id<MTLBuffer> right_hand_side, float dt,
                                       id<MTLBuffer> gate) {
    [encoder setBuffer:current offset:0 atIndex:0];
    [encoder setBuffer:right_hand_side offset:0 atIndex:1];
    [encoder setBuffer:signal_solve_terms_ offset:0 atIndex:2];
    [encoder setBuffer:signal_diffusion_ offset:0 atIndex:3];
    [encoder setBuffer:signal_fixed_values_ offset:0 atIndex:4];
    bind_grid_constants(encoder, dt, 5);
    [encoder setBuffer:gate offset:0 atIndex:20];
    dispatch(encoder, signals_implicit_residual_pipeline_, grid_statics_.fluid_level_count());
    return encode_signal_reduction(encoder, grid_statics_.fluid_level_count(), gate);
  }

  // The root mean square over the grid's levels of the terms whose sum
  // `encode` encodes.
  template <typename Encode>
  [[nodiscard]] float signal_rms(const Encode& encode) {
    if (grid_statics_.fluid_level_count() == 0) {
      return 0.0F;
    }
    @autoreleasepool {
      id<MTLCommandBuffer> command_buffer = [queue_ commandBuffer];
      id<MTLComputeCommandEncoder> encoder = [command_buffer computeCommandEncoder];
      if (command_buffer == nil || encoder == nil) {
        throw std::runtime_error("failed to create a Metal signal norm command");
      }
      const id<MTLBuffer> reduction = encode(encoder);
      [encoder endEncoding];
      wait_for_command(command_buffer, "Metal signal norm failed");
      return std::sqrt(*static_cast<const float*>(reduction.contents) /
                       static_cast<float>(grid_statics_.level_count));
    }
  }

  // Takes the implicit step of the grid on the device from `initial`, and
  // returns the buffer that holds the levels. Throws when it does not
  // converge.
  [[nodiscard]] std::pair<id<MTLBuffer>, SignalSolveReport> solve_signal_implicit(
      const SignalGrid& grid, id<MTLBuffer> initial, id<MTLBuffer> right_hand_side,
      id<MTLBuffer> error, float dt) {
    const auto& statics = grid_statics_;
    const auto fluid_level_count = statics.fluid_level_count();
    for (Buffer* buffer : {&signal_solve_a_, &signal_solve_b_, &signal_solve_terms_,
                           &signal_solve_reduce_a_, &signal_solve_reduce_b_}) {
      buffer->reserve(device_, statics.level_count * sizeof(float), "signal solve");
    }
    id<MTLBuffer> current = initial;
    // Encodes one Jacobi sweep from `from` into `to` and its residual terms'
    // sum, all skipped once the batch is finished. Returns the buffer that
    // holds the sum.
    const auto encode_sweep = [&](id<MTLComputeCommandEncoder> encoder, id<MTLBuffer> from,
                                  id<MTLBuffer> to) {
      [encoder setBuffer:from offset:0 atIndex:0];
      [encoder setBuffer:to offset:0 atIndex:1];
      [encoder setBuffer:right_hand_side offset:0 atIndex:2];
      [encoder setBuffer:signal_diffusion_ offset:0 atIndex:3];
      [encoder setBuffer:signal_fixed_values_ offset:0 atIndex:4];
      [encoder setBuffer:error offset:0 atIndex:5];
      bind_grid_constants(encoder, dt, 6);
      [encoder setBuffer:signal_sweep_state_ offset:0 atIndex:21];
      dispatch(encoder, signals_implicit_jacobi_pipeline_, fluid_level_count);
      return encode_signal_residual(encoder, to, right_hand_side, dt, signal_sweep_state_);
    };
    const detail::SignalJacobiOperations operations{
        .initial_residual_rms =
            [&] {
              return signal_rms([&](id<MTLComputeCommandEncoder> encoder) {
                return encode_signal_residual(encoder, initial, right_hand_side, dt,
                                              signal_gate_open_);
              });
            },
        .right_hand_side_rms =
            [&] {
              return signal_rms([&](id<MTLComputeCommandEncoder> encoder) {
                [encoder setBuffer:right_hand_side offset:0 atIndex:0];
                [encoder setBuffer:signal_solve_terms_ offset:0 atIndex:1];
                [encoder setBytes:&fluid_level_count length:sizeof(fluid_level_count) atIndex:2];
                [encoder setBuffer:signal_fluid_sites_ offset:0 atIndex:3];
                [encoder setBytes:&statics.fluid_count
                           length:sizeof(statics.fluid_count)
                          atIndex:4];
                [encoder setBytes:&statics.shape.sites
                           length:sizeof(statics.shape.sites)
                          atIndex:5];
                dispatch(encoder, signals_square_pipeline_, fluid_level_count);
                return encode_signal_reduction(encoder, fluid_level_count, signal_gate_open_);
              });
            },
        .operator_scale = grid.layout().implicit_operator_scale(dt),
        .begin_sweeps = [&] { *static_cast<std::uint32_t*>(error.contents) = 0; },
        .sweep_batch =
            [&](std::uint32_t count, float threshold) {
              auto* state = signal_sweep_state_.data<MetalSweepState>();
              *state = {};
              // Sweeps write the two scratch iterates in turn, never the one the
              // solve started from.
              std::vector<id<MTLBuffer>> iterates{current};
              for (std::uint32_t sweep = 0; sweep < count; ++sweep) {
                iterates.push_back(iterates.back() == signal_solve_a_ ? signal_solve_b_
                                                                      : signal_solve_a_);
              }
              @autoreleasepool {
                id<MTLCommandBuffer> command_buffer = [queue_ commandBuffer];
                id<MTLComputeCommandEncoder> encoder = [command_buffer computeCommandEncoder];
                if (command_buffer == nil || encoder == nil) {
                  throw std::runtime_error("failed to create a Metal signal Jacobi command");
                }
                for (std::uint32_t sweep = 0; sweep < count; ++sweep) {
                  const auto reduction =
                      encode_sweep(encoder, iterates[sweep], iterates[sweep + 1]);
                  [encoder setBuffer:reduction offset:0 atIndex:0];
                  [encoder setBuffer:error offset:0 atIndex:1];
                  [encoder setBuffer:signal_sweep_state_ offset:0 atIndex:2];
                  [encoder setBytes:&threshold length:sizeof(threshold) atIndex:3];
                  [encoder setBytes:&statics.level_count
                             length:sizeof(statics.level_count)
                            atIndex:4];
                  [encoder setBytes:&fluid_level_count length:sizeof(fluid_level_count) atIndex:5];
                  dispatch(encoder, signals_sweep_check_pipeline_, 1);
                }
                [encoder endEncoding];
                wait_for_command(command_buffer, "Metal signal Jacobi batch failed");
              }
              current = iterates[state->iterations];
              return detail::SignalSweepBatch{
                  .iterations = state->iterations,
                  .residual_rms = state->residual_rms,
                  .valid = state->invalid == 0,
              };
            },
        .batch = signal_sweep_batch,
    };
    const auto report = detail::solve_signal_jacobi(operations, grid.spec().solver);
    if (!report.converged) {
      throw std::runtime_error(
          signal_solve_failure("Metal implicit signal solve", grid.spec(), report.iterations));
    }
    return {current, report};
  }

  // Encodes an inclusive prefix sum of `counts` and returns the buffer that
  // holds it: one of the two scratch buffers, or `counts` itself when there is
  // a single element.
  id<MTLBuffer> encode_inclusive_scan(id<MTLComputeCommandEncoder> encoder, id<MTLBuffer> counts,
                                      id<MTLBuffer> scratch_a, id<MTLBuffer> scratch_b,
                                      std::uint32_t element_count) {
    id<MTLBuffer> scan_input = counts;
    id<MTLBuffer> scan_output = scratch_a;
    std::uint32_t offset = 1;
    while (offset < element_count) {
      [encoder setBuffer:scan_input offset:0 atIndex:0];
      [encoder setBuffer:scan_output offset:0 atIndex:1];
      [encoder setBytes:&offset length:sizeof(offset) atIndex:2];
      [encoder setBytes:&element_count length:sizeof(element_count) atIndex:3];
      dispatch(encoder, inclusive_scan_pipeline_, element_count);
      scan_input = scan_output;
      scan_output = scan_output == scratch_a ? scratch_b : scratch_a;
      if (offset > element_count / 2) {
        break;
      }
      offset *= 2;
    }
    return scan_input;
  }

  // Encodes the per-site cell lists the coupled grid kernel gathers from and
  // returns the buffer holding each site's inclusive end offset into
  // `coupled_scatter_cells_`.
  id<MTLBuffer> encode_coupled_scatter_lists(id<MTLComputeCommandEncoder> encoder,
                                             const MetalGridShape& shape, const MetalFloat4& origin,
                                             const MetalFloat4& spacing, std::uint32_t cell_count) {
    const auto site_count = shape.sites;
    const auto site_bytes = site_count * sizeof(std::uint32_t);
    coupled_scatter_stencils_.reserve(device_, cell_count * sizeof(MetalUInt2),
                                      "coupled scatter stencils");
    coupled_scatter_cells_.reserve(device_,
                                   cell_count * scatter_stencil_sites * sizeof(std::uint32_t),
                                   "coupled scatter cell lists");
    coupled_scatter_counts_.zero(device_, site_bytes, "coupled scatter counts");
    coupled_scatter_cursors_.zero(device_, site_bytes, "coupled scatter cursors");
    coupled_scatter_scan_a_.reserve(device_, site_bytes, "coupled scatter scan A");
    coupled_scatter_scan_b_.reserve(device_, site_bytes, "coupled scatter scan B");

    [encoder setBuffer:coupled_contacts_ offset:0 atIndex:0];
    [encoder setBuffer:coupled_scatter_stencils_ offset:0 atIndex:1];
    [encoder setBytes:&shape length:sizeof(shape) atIndex:2];
    [encoder setBytes:&origin length:sizeof(origin) atIndex:3];
    [encoder setBytes:&spacing length:sizeof(spacing) atIndex:4];
    [encoder setBytes:&cell_count length:sizeof(cell_count) atIndex:5];
    dispatch(encoder, coupled_scatter_stencil_pipeline_, cell_count);

    [encoder setBuffer:coupled_scatter_stencils_ offset:0 atIndex:0];
    [encoder setBuffer:coupled_scatter_counts_ offset:0 atIndex:1];
    [encoder setBytes:&shape length:sizeof(shape) atIndex:2];
    [encoder setBytes:&cell_count length:sizeof(cell_count) atIndex:3];
    dispatch(encoder, coupled_scatter_count_pipeline_, cell_count);

    id<MTLBuffer> ends =
        encode_inclusive_scan(encoder, coupled_scatter_counts_, coupled_scatter_scan_a_,
                              coupled_scatter_scan_b_, site_count);

    [encoder setBuffer:coupled_scatter_stencils_ offset:0 atIndex:0];
    [encoder setBuffer:coupled_scatter_cursors_ offset:0 atIndex:1];
    [encoder setBuffer:ends offset:0 atIndex:2];
    [encoder setBuffer:coupled_scatter_cells_ offset:0 atIndex:3];
    [encoder setBytes:&shape length:sizeof(shape) atIndex:4];
    [encoder setBytes:&cell_count length:sizeof(cell_count) atIndex:5];
    dispatch(encoder, coupled_scatter_fill_pipeline_, cell_count);

    [encoder setBuffer:ends offset:0 atIndex:0];
    [encoder setBuffer:coupled_scatter_cells_ offset:0 atIndex:1];
    [encoder setBytes:&site_count length:sizeof(site_count) atIndex:2];
    dispatch(encoder, coupled_scatter_sort_pipeline_, site_count);
    return ends;
  }

  // Implicit signal sweeps encoded per command. A step takes about a dozen.
  static constexpr std::uint32_t signal_sweep_batch = 16;

  std::uint32_t device_index_{0};
  id<MTLDevice> device_{nil};
  id<MTLCommandQueue> queue_{nil};
  id<MTLComputePipelineState> signals_implicit_jacobi_pipeline_{nil};
  id<MTLComputePipelineState> signals_implicit_residual_pipeline_{nil};
  id<MTLComputePipelineState> signals_square_pipeline_{nil};
  id<MTLComputePipelineState> signals_reduce_pipeline_{nil};
  id<MTLComputePipelineState> signals_sweep_check_pipeline_{nil};
  // A gate that is always open, and the progress of a batch of sweeps.
  Buffer signal_gate_open_;
  Buffer signal_sweep_state_;
  id<MTLComputePipelineState> coupled_cells_pipeline_{nil};
  id<MTLComputePipelineState> coupled_grid_pipeline_{nil};
  id<MTLComputePipelineState> coupled_scatter_stencil_pipeline_{nil};
  id<MTLComputePipelineState> coupled_scatter_count_pipeline_{nil};
  id<MTLComputePipelineState> coupled_scatter_fill_pipeline_{nil};
  id<MTLComputePipelineState> coupled_scatter_sort_pipeline_{nil};
  id<MTLComputePipelineState> inclusive_scan_pipeline_{nil};
  id<MTLComputePipelineState> cell_rules_pipeline_{nil};
  id<MTLComputePipelineState> reactions_pipeline_{nil};
  // The inputs, scratch, results, and status of a cell rule evaluation, in the
  // order its kernel binds them. The reactions bind the first twelve too.
  std::array<Buffer, 14> cell_rule_buffers_{};
  Buffer cell_rule_contacts_;
  std::array<Buffer, 5> reaction_buffers_{};
  std::unique_ptr<metal::FlowSolver> flow_solver_;
  std::unique_ptr<metal::Deposition> deposition_;
  std::unique_ptr<detail::ContactStepDevice> step_device_;

  Buffer signal_diffusion_;
  Buffer signal_diffusion_share_;
  Buffer signal_fixed_values_;
  Buffer signal_reaction_source_;
  Buffer signal_reaction_loss_;
  Buffer signal_obstacles_;
  Buffer signal_x_faces_;
  Buffer signal_y_faces_;
  Buffer signal_z_faces_;
  Buffer signal_fluid_sites_;
  // The grid specification the transport buffers hold, zero for none, and
  // what the kernels are told of it.
  std::uint64_t grid_revision_{0};
  GridStatics grid_statics_;
  // The site count of the obstacle mask on the device, zero for none.
  std::size_t grid_site_count_{0};
  Buffer signal_solve_a_;
  Buffer signal_solve_b_;
  Buffer signal_solve_terms_;
  Buffer signal_solve_reduce_a_;
  Buffer signal_solve_reduce_b_;

  Buffer coupled_species_levels_;
  Buffer coupled_centers_;
  Buffer coupled_contacts_;
  Buffer coupled_geometry_;
  Buffer coupled_growth_rates_;
  Buffer coupled_cell_types_;
  Buffer coupled_properties_;
  Buffer coupled_instructions_;
  Buffer coupled_species_outputs_;
  Buffer coupled_signal_outputs_;
  Buffer coupled_workspace_;
  Buffer coupled_cell_signal_rates_;
  Buffer coupled_grid_levels_;
  Buffer coupled_grid_output_;
  Buffer coupled_error_;
  // A trilinear stencil covers at most eight lattice sites.
  static constexpr std::size_t scatter_stencil_sites = 8;
  Buffer coupled_scatter_stencils_;
  Buffer coupled_scatter_cells_;
  Buffer coupled_scatter_counts_;
  Buffer coupled_scatter_cursors_;
  Buffer coupled_scatter_scan_a_;
  Buffer coupled_scatter_scan_b_;
};

// A backend that leaves out any method is abstract.
static_assert(!std::is_abstract_v<MetalBackend>, "the Metal backend must implement every method");

}  // namespace

std::unique_ptr<ComputeBackend> make_metal_backend(std::uint32_t device_index) {
  return std::make_unique<MetalBackend>(device_index);
}

std::size_t metal_backend_device_count() noexcept {
  @autoreleasepool {
    const auto count = MTLCopyAllDevices().count;
    return count == 0 && MTLCreateSystemDefaultDevice() != nil ? 1 : count;
  }
}

}  // namespace microsimulator

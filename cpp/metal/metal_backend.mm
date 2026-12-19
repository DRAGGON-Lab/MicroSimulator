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
#include "core/shared_constants.hpp"
#include "core/signal_jacobi.hpp"
#include "metal_cell_kernels.hpp"
#include "metal_compile_options.hpp"
#include "metal_contact_step.hpp"
#include "metal_flow.hpp"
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

[[noreturn]] void throw_metal_error(const char* operation, NSError* error) {
  const char* detail = error == nil ? "unknown Metal error" : error.localizedDescription.UTF8String;
  throw std::runtime_error(std::string(operation) + ": " + detail);
}

id<MTLLibrary> compile_library(id<MTLDevice> device, const char* source_text, const char* operation,
                               MTLCompileOptions* options = nil) {
  NSString* source = [NSString stringWithUTF8String:source_text];
  if (source == nil) {
    throw std::runtime_error(std::string(operation) + ": source is not valid UTF-8");
  }
  NSError* error = nil;
  id<MTLLibrary> library = [device newLibraryWithSource:source options:options error:&error];
  if (library == nil) {
    throw_metal_error(operation, error);
  }
  return library;
}

id<MTLComputePipelineState> compile_pipeline(id<MTLDevice> device, id<MTLLibrary> library,
                                             NSString* function_name, const char* operation) {
  id<MTLFunction> function = [library newFunctionWithName:function_name];
  if (function == nil) {
    throw std::runtime_error(std::string(operation) + ": function is missing from the library");
  }
  NSError* error = nil;
  id<MTLComputePipelineState> pipeline = [device newComputePipelineStateWithFunction:function
                                                                               error:&error];
  if (pipeline == nil) {
    throw_metal_error(operation, error);
  }
  return pipeline;
}

id<MTLBuffer> allocate_shared_buffer(id<MTLDevice> device, std::size_t byte_count,
                                     const char* description) {
  id<MTLBuffer> buffer = [device newBufferWithLength:byte_count
                                             options:MTLResourceStorageModeShared];
  if (buffer == nil) {
    throw std::runtime_error(std::string("failed to allocate Metal ") + description);
  }
  return buffer;
}

// Writes a grid's boundary kinds and fixed reservoir concentrations as the
// transport kernels read them, growing `buffer` to hold the concentrations.
// The result is the six boundary kinds, the six block offsets of
// detail::FixedBoundaryTable, and the grid's advection scheme.
std::array<std::uint32_t, 13> write_boundaries(id<MTLDevice> device, const SignalGridSpec& spec,
                                               id<MTLBuffer> __strong& buffer,
                                               const char* description) {
  const auto table = detail::fixed_boundary_table(spec);
  const auto byte_count = table.values.size() * sizeof(float);
  if (buffer == nil || buffer.length < byte_count) {
    buffer = allocate_shared_buffer(device, std::bit_ceil(byte_count), description);
  }
  std::memcpy(buffer.contents, table.values.data(), byte_count);
  constexpr std::array<GridFace, 6> faces{GridFace::x_lower, GridFace::x_upper, GridFace::y_lower,
                                          GridFace::y_upper, GridFace::z_lower, GridFace::z_upper};
  std::array<std::uint32_t, 13> boundaries{};
  for (std::size_t face = 0; face < faces.size(); ++face) {
    boundaries[face] = static_cast<std::uint32_t>(spec.boundary(faces[face]).kind);
    boundaries[faces.size() + face] = table.offsets[face];
  }
  boundaries[12] = static_cast<std::uint32_t>(spec.advection_scheme);
  return boundaries;
}

void wait_for_command(id<MTLCommandBuffer> command_buffer, const char* operation) {
  [command_buffer commit];
  [command_buffer waitUntilCompleted];
  if (command_buffer.status == MTLCommandBufferStatusError) {
    throw_metal_error(operation, command_buffer.error);
  }
}

void dispatch_1d(id<MTLComputeCommandEncoder> encoder, id<MTLComputePipelineState> pipeline,
                 std::uint32_t count) {
  if (count == 0) {
    return;
  }
  const auto width = std::min<NSUInteger>(pipeline.maxTotalThreadsPerThreadgroup, 256);
  [encoder dispatchThreads:MTLSizeMake(count, 1, 1) threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
}

id<MTLDevice> select_metal_device(std::uint32_t device_index) {
  NSArray<id<MTLDevice>>* devices = MTLCopyAllDevices();
  if (devices.count == 0) {
    id<MTLDevice> default_device = MTLCreateSystemDefaultDevice();
    if (device_index == 0 && default_device != nil) {
      return default_device;
    }
    if (default_device == nil) {
      throw std::runtime_error("Metal is unavailable on this system");
    }
  }
  if (static_cast<NSUInteger>(device_index) >= devices.count) {
    throw std::out_of_range("Metal device index is unavailable");
  }
  return devices[device_index];
}

class MetalBackend final : public ComputeBackend {
 public:
  explicit MetalBackend(std::uint32_t device_index) : device_index_(device_index) {
    @autoreleasepool {
      device_ = select_metal_device(device_index_);
      queue_ = [device_ newCommandQueue];
      if (queue_ == nil) {
        throw std::runtime_error("failed to create a Metal command queue");
      }

      const auto signals_library =
          compile_library(device_, metal::signals_source, "failed to compile Metal signals");
      signals_implicit_jacobi_pipeline_ =
          compile_pipeline(device_, signals_library, @"implicit_jacobi",
                           "failed to create the Metal signal Jacobi pipeline");
      signals_implicit_residual_pipeline_ =
          compile_pipeline(device_, signals_library, @"implicit_residual_terms",
                           "failed to create the Metal signal residual pipeline");
      signals_square_pipeline_ =
          compile_pipeline(device_, signals_library, @"signal_square_terms",
                           "failed to create the Metal signal square pipeline");
      signals_sweep_check_pipeline_ =
          compile_pipeline(device_, signals_library, @"signal_sweep_check",
                           "failed to create the Metal signal sweep check pipeline");
      signal_gate_open_ = allocate_shared_buffer(device_, sizeof(std::uint32_t), "signal gate");
      *static_cast<std::uint32_t*>(signal_gate_open_.contents) = 0;
      signal_sweep_state_ =
          allocate_shared_buffer(device_, sizeof(MetalSweepState), "signal sweep state");
      signals_reduce_pipeline_ =
          compile_pipeline(device_, signals_library, @"reduce_signal_sum_pairs",
                           "failed to create the Metal signal reduction pipeline");

      const auto coupled_library = compile_library(device_, metal::coupled_rates_source,
                                                   "failed to compile Metal coupled rates");
      coupled_cells_pipeline_ =
          compile_pipeline(device_, coupled_library, @"advance_coupled_cells",
                           "failed to create the Metal coupled-cell pipeline");
      coupled_grid_pipeline_ = compile_pipeline(device_, coupled_library, @"advance_coupled_grid",
                                                "failed to create the Metal coupled-grid pipeline");
      coupled_scatter_stencil_pipeline_ =
          compile_pipeline(device_, coupled_library, @"coupled_scatter_stencils",
                           "failed to create the Metal coupled scatter-stencil pipeline");
      coupled_scatter_count_pipeline_ =
          compile_pipeline(device_, coupled_library, @"coupled_scatter_count",
                           "failed to create the Metal coupled scatter-count pipeline");
      coupled_scatter_fill_pipeline_ =
          compile_pipeline(device_, coupled_library, @"coupled_scatter_fill",
                           "failed to create the Metal coupled scatter-fill pipeline");
      coupled_scatter_sort_pipeline_ =
          compile_pipeline(device_, coupled_library, @"coupled_scatter_sort",
                           "failed to create the Metal coupled scatter-sort pipeline");
      cell_rules_pipeline_ = compile_pipeline(device_, coupled_library, @"evaluate_cell_rules",
                                              "failed to create the Metal cell-rule pipeline");
      inclusive_scan_pipeline_ =
          compile_pipeline(device_, coupled_library, @"inclusive_scan_step",
                           "failed to create the Metal inclusive-scan pipeline");

      flow_solver_ = std::make_unique<metal::FlowSolver>(device_index_);
      cell_kernels_ = std::make_unique<metal::CellKernels>(device_index_);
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
                                                       const CellRulePlan& plan) override {
    const auto launch = detail::plan_cell_rules(state, grid, plan);
    std::vector<float> results(launch.result_count());
    if (results.empty()) {
      return results;
    }
    // Writes `bytes` of `values` to the buffer in a slot, which grows to hold
    // them. An empty input still binds a buffer the kernel never reads.
    const auto hold = [this](std::size_t slot, std::size_t bytes, const void* values) {
      auto& buffer = cell_rule_buffers_[slot];
      const auto capacity = std::bit_ceil(std::max<std::size_t>(bytes, sizeof(float)));
      if (buffer == nil || buffer.length < capacity) {
        buffer = allocate_shared_buffer(device_, capacity, "cell rule storage");
      }
      if (values != nullptr && bytes != 0) {
        std::memcpy(buffer.contents, values, bytes);
      }
    };
    hold(0, launch.centers.size() * sizeof(MetalFloat4), launch.centers.data());
    hold(1, launch.geometry.size() * sizeof(MetalFloat4), launch.geometry.data());
    hold(2, launch.growth_rates.size_bytes(), launch.growth_rates.data());
    hold(3, launch.cell_types.size_bytes(), launch.cell_types.data());
    hold(4, launch.species.size_bytes(), launch.species.data());
    hold(5, launch.properties.size_bytes(), launch.properties.data());
    hold(6, launch.levels.size_bytes(), launch.levels.data());
    hold(7, launch.solid.size(), launch.solid.data());
    hold(8, launch.instructions.size() * sizeof(MetalRateInstruction), launch.instructions.data());
    hold(9, launch.outputs.size_bytes(), launch.outputs.data());
    hold(10, launch.sample_count() * sizeof(float), nullptr);
    hold(11, launch.workspace_count() * sizeof(float), nullptr);
    hold(12, results.size() * sizeof(float), nullptr);
    const std::uint32_t clear = 0;
    hold(13, sizeof(clear), &clear);

    @autoreleasepool {
      id<MTLCommandBuffer> command_buffer = [queue_ commandBuffer];
      id<MTLComputeCommandEncoder> encoder = [command_buffer computeCommandEncoder];
      if (command_buffer == nil || encoder == nil) {
        throw std::runtime_error("failed to create a Metal cell-rule command");
      }
      [encoder setComputePipelineState:cell_rules_pipeline_];
      for (std::size_t slot = 0; slot < cell_rule_buffers_.size(); ++slot) {
        [encoder setBuffer:cell_rule_buffers_[slot] offset:0 atIndex:slot];
      }
      [encoder setBytes:&launch.data length:sizeof(launch.data) atIndex:cell_rule_buffers_.size()];
      dispatch_1d(encoder, cell_rules_pipeline_, launch.data.cell_count);
      [encoder endEncoding];
      wait_for_command(command_buffer, "Metal cell-rule command failed");
    }
    detail::check_cell_rule_status(
        *static_cast<const std::uint32_t*>(cell_rule_buffers_[13].contents));
    std::memcpy(results.data(), cell_rule_buffers_[12].contents, results.size() * sizeof(float));
    return results;
  }

  std::optional<SignalSolveReport> advance_rates(WorldState& state, SignalGrid* grid,
                                                 const RatePlan& plan,
                                                 std::span<const float> previous_lengths,
                                                 std::span<const float> increments,
                                                 float dt) override {
    const auto launch = detail::plan_rates(state, grid, plan, previous_lengths, increments, dt);
    const auto& [shape, origin, spacing] = std::tie(launch.shape, launch.origin, launch.spacing);
    const auto cell_count = launch.cell_count;
    if (cell_count == 0 && grid == nullptr) {
      return std::nullopt;
    }
    if (launch.exchanges()) {
      ensure_coupled_scatter_capacity(cell_count, shape.sites);
    }
    ensure_coupled_capacity(cell_count, launch.species_level_count(), launch.instruction_count,
                            launch.species_count, launch.signal_count, launch.workspace_count(),
                            launch.cell_signal_count(), launch.level_count);
    auto species_levels = state.species_state().levels;
    const auto upload = [](id<MTLBuffer> buffer, const auto& values) {
      if (!values.empty()) {
        std::memcpy(buffer.contents, values.data(), values.size() * sizeof(*values.data()));
      }
    };
    upload(coupled_species_levels_, species_levels);
    upload(coupled_growth_rates_, launch.growth_rates);
    upload(coupled_cell_types_, launch.cell_types);
    upload(coupled_centers_, launch.centers);
    upload(coupled_geometry_, launch.geometry);
    upload(coupled_instructions_, launch.instructions);
    upload(coupled_species_outputs_, launch.species_outputs);
    upload(coupled_signal_outputs_, launch.signal_outputs);
    if (grid != nullptr) {
      upload(coupled_grid_levels_, grid->levels());
      sync_grid(*grid);
    }
    // The cell stage binds the grid's buffers, which it reads only for a
    // signal; without a grid any buffer stands in.
    id<MTLBuffer> grid_levels_buffer = grid != nullptr ? coupled_grid_levels_ : coupled_workspace_;
    id<MTLBuffer> obstacles_buffer = grid != nullptr ? signal_obstacles_ : coupled_workspace_;
    *static_cast<std::uint32_t*>(coupled_error_.contents) = 0;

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
        [encoder setComputePipelineState:coupled_cells_pipeline_];
        [encoder setBuffer:coupled_species_levels_ offset:0 atIndex:0];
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
        dispatch_1d(encoder, coupled_cells_pipeline_, cell_count);
        if (launch.exchanges()) {
          [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
          id<MTLBuffer> scatter_ends =
              encode_coupled_scatter_lists(encoder, shape, origin, spacing, cell_count);
          [encoder setComputePipelineState:coupled_grid_pipeline_];
          [encoder setBuffer:coupled_grid_levels_ offset:0 atIndex:0];
          [encoder setBuffer:coupled_grid_output_ offset:0 atIndex:1];
          [encoder setBuffer:coupled_centers_ offset:0 atIndex:5];
          [encoder setBuffer:coupled_cell_signal_rates_ offset:0 atIndex:6];
          [encoder setBuffer:coupled_error_ offset:0 atIndex:7];
          [encoder setBytes:&shape length:sizeof(shape) atIndex:9];
          [encoder setBytes:&origin length:sizeof(origin) atIndex:10];
          [encoder setBytes:&spacing length:sizeof(spacing) atIndex:11];
          [encoder setBytes:&dt length:sizeof(dt) atIndex:12];
          [encoder setBytes:&signal_count length:sizeof(signal_count) atIndex:13];
          [encoder setBytes:&cell_count length:sizeof(cell_count) atIndex:14];
          [encoder setBytes:&level_count length:sizeof(level_count) atIndex:15];
          [encoder setBuffer:signal_obstacles_ offset:0 atIndex:19];
          [encoder setBuffer:scatter_ends offset:0 atIndex:24];
          [encoder setBuffer:coupled_scatter_cells_ offset:0 atIndex:25];
          dispatch_1d(encoder, coupled_grid_pipeline_, level_count);
        }
        [encoder endEncoding];
        wait_for_command(command_buffer, "Metal rate command failed");
      }

    const auto error = *static_cast<const std::uint32_t*>(coupled_error_.contents);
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
      std::memcpy(species_levels.data(), coupled_species_levels_.contents,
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

  [[nodiscard]] ContactGraph find_cell_contacts(const WorldState& state,
                                                const ContactParameters& parameters) override {
    return cell_kernels_->cell_contacts(state, parameters);
  }

  [[nodiscard]] ExternalContactGraph find_external_contacts(
      const WorldState& state, const ConstraintSet& constraints,
      const ConstraintContactParameters& parameters) override {
    return cell_kernels_->external_contacts(state, constraints, parameters);
  }

  [[nodiscard]] FlowResult solve_flow(const SignalGridSpec& spec, std::span<const FlowPort> ports,
                                      const FlowParameters& parameters) override {
    return flow_solver_->solve(spec, ports, parameters);
  }

  [[nodiscard]] BiomassDeposit deposit_biomass(
      const SignalGridSpec& spec, const DepositCells& cells,
      const BiomassDepositParameters& parameters) override {
    return cell_kernels_->deposit(spec, cells, parameters);
  }

 private:
  static std::size_t largest_face_count(const SignalGridSpec& spec) {
    return std::max({spec.x_face_count(), spec.y_face_count(), spec.z_face_count(),
                     static_cast<std::size_t>(1)});
  }

  void fill_velocity_faces(const SignalGridSpec& spec, id<MTLBuffer> x_buffer,
                           id<MTLBuffer> y_buffer, id<MTLBuffer> z_buffer) {
    if (!spec.velocity_field.has_value()) {
      return;
    }
    const auto& field = *spec.velocity_field;
    std::memcpy(x_buffer.contents, field.x_faces.data(), field.x_faces.size() * sizeof(float));
    std::memcpy(y_buffer.contents, field.y_faces.data(), field.y_faces.size() * sizeof(float));
    std::memcpy(z_buffer.contents, field.z_faces.data(), field.z_faces.size() * sizeof(float));
  }

  // What the transport kernels are told of the grid on the device.
  struct GridStatics {
    // The six boundary kinds, the six block offsets of
    // detail::FixedBoundaryTable, and the advection scheme.
    std::array<std::uint32_t, 13> boundary_kinds{};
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
    ensure_grid_static_capacity(level_count, spec.signal_count);
    std::memcpy(signal_diffusion_.contents, spec.diffusion.data(),
                spec.diffusion.size() * sizeof(float));
    auto* reaction_source = static_cast<float*>(signal_reaction_source_.contents);
    auto* reaction_loss = static_cast<float*>(signal_reaction_loss_.contents);
    if (spec.reaction.has_value()) {
      std::memcpy(reaction_source, spec.reaction->source_rates.data(), level_count * sizeof(float));
      std::memcpy(reaction_loss, spec.reaction->loss_rates.data(), level_count * sizeof(float));
    } else {
      std::fill_n(reaction_source, level_count, 0.0F);
      std::fill_n(reaction_loss, level_count, 0.0F);
    }
    // The kernels write fluid levels only, so their output buffers must hold
    // zero wherever this grid has an obstacle. They do unless the device last
    // held a grid with other obstacles.
    auto* obstacles = static_cast<std::uint8_t*>(signal_obstacles_.contents);
    auto obstacles_differ = grid_site_count_ != sites;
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
      for (id<MTLBuffer> buffer : {signal_cn_a_, signal_cn_b_}) {
        if (buffer != nil) {
          std::memset(buffer.contents, 0, buffer.length);
        }
      }
    }
    ensure_signal_face_capacity(largest_face_count(spec));
    fill_velocity_faces(spec, signal_x_faces_, signal_y_faces_, signal_z_faces_);
    grid_statics_.boundary_kinds =
        write_boundaries(device_, spec, signal_fixed_values_, "signal-grid boundary values");
    grid_statics_.has_velocity_field = static_cast<std::uint32_t>(spec.velocity_field.has_value());
    const std::span<const std::uint32_t> fluid = grid.layout().fluid_sites;
    const auto fluid_bytes = std::max<std::size_t>(fluid.size(), 1) * sizeof(std::uint32_t);
    if (signal_fluid_sites_ == nil || signal_fluid_sites_.length < fluid_bytes) {
      signal_fluid_sites_ =
          allocate_shared_buffer(device_, std::bit_ceil(fluid_bytes), "signal-grid fluid sites");
    }
    std::memcpy(signal_fluid_sites_.contents, fluid.data(), fluid.size_bytes());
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

  void ensure_grid_static_capacity(std::size_t level_count, std::size_t signal_count) {
    if (level_count > grid_static_capacity_) {
      const auto capacity = std::bit_ceil(level_count);
      const auto byte_count = capacity * sizeof(float);
      signal_reaction_source_ =
          allocate_shared_buffer(device_, byte_count, "signal-grid affine sources");
      signal_reaction_loss_ =
          allocate_shared_buffer(device_, byte_count, "signal-grid affine losses");
      signal_obstacles_ = allocate_shared_buffer(device_, capacity, "signal-grid obstacles");
      grid_static_capacity_ = capacity;
      grid_site_count_ = 0;
    }
    if (signal_count > signal_count_capacity_) {
      const auto signal_count_capacity = std::bit_ceil(signal_count);
      signal_diffusion_ = allocate_shared_buffer(device_, signal_count_capacity * sizeof(float),
                                                 "signal-grid diffusion");
      signal_count_capacity_ = signal_count_capacity;
    }
  }

  void ensure_signal_face_capacity(std::size_t face_count) {
    if (face_count > signal_face_capacity_) {
      const auto signal_face_capacity = std::bit_ceil(face_count);
      const auto byte_count = signal_face_capacity * sizeof(float);
      signal_x_faces_ = allocate_shared_buffer(device_, byte_count, "signal-grid x faces");
      signal_y_faces_ = allocate_shared_buffer(device_, byte_count, "signal-grid y faces");
      signal_z_faces_ = allocate_shared_buffer(device_, byte_count, "signal-grid z faces");
      signal_face_capacity_ = signal_face_capacity;
    }
  }

  void ensure_signal_solve_capacity(std::uint32_t level_count) {
    if (level_count <= signal_solve_capacity_) {
      return;
    }
    const auto signal_solve_capacity = std::bit_ceil(static_cast<std::size_t>(level_count));
    const auto byte_count = signal_solve_capacity * sizeof(float);
    signal_cn_a_ = allocate_shared_buffer(device_, byte_count, "signal Jacobi field A");
    signal_cn_b_ = allocate_shared_buffer(device_, byte_count, "signal Jacobi field B");
    signal_cn_terms_ = allocate_shared_buffer(device_, byte_count, "signal residual terms");
    signal_cn_reduce_a_ = allocate_shared_buffer(device_, byte_count, "signal reduction A");
    signal_cn_reduce_b_ = allocate_shared_buffer(device_, byte_count, "signal reduction B");
    signal_solve_capacity_ = signal_solve_capacity;
  }

  // Encodes the sum of the first `element_count` terms. Its dispatches do
  // nothing while `gate` holds a nonzero value.
  id<MTLBuffer> encode_signal_reduction(id<MTLComputeCommandEncoder> encoder,
                                        std::uint32_t element_count, id<MTLBuffer> gate) {
    id<MTLBuffer> input = signal_cn_terms_;
    id<MTLBuffer> output = signal_cn_reduce_a_;
    auto count = element_count;
    while (count > 1) {
      const auto output_count = (count + 1) / 2;
      [encoder setComputePipelineState:signals_reduce_pipeline_];
      [encoder setBuffer:input offset:0 atIndex:0];
      [encoder setBuffer:output offset:0 atIndex:1];
      [encoder setBytes:&count length:sizeof(count) atIndex:2];
      [encoder setBuffer:gate offset:0 atIndex:3];
      dispatch_1d(encoder, signals_reduce_pipeline_, output_count);
      [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
      input = output;
      output = output == signal_cn_reduce_a_ ? signal_cn_reduce_b_ : signal_cn_reduce_a_;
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
    [encoder setBytes:&grid.level_count length:sizeof(grid.level_count) atIndex:first + 5];
    [encoder setBuffer:signal_reaction_source_ offset:0 atIndex:first + 6];
    [encoder setBuffer:signal_reaction_loss_ offset:0 atIndex:first + 7];
    [encoder setBuffer:signal_obstacles_ offset:0 atIndex:first + 8];
    [encoder setBuffer:signal_x_faces_ offset:0 atIndex:first + 9];
    [encoder setBuffer:signal_y_faces_ offset:0 atIndex:first + 10];
    [encoder setBuffer:signal_z_faces_ offset:0 atIndex:first + 11];
    [encoder setBytes:&grid.has_velocity_field
               length:sizeof(grid.has_velocity_field)
              atIndex:first + 12];
    [encoder setBuffer:signal_fluid_sites_ offset:0 atIndex:first + 13];
    [encoder setBytes:&grid.fluid_count length:sizeof(grid.fluid_count) atIndex:first + 14];
  }

  // Encodes the sum of an iterate's squared residuals, which does nothing
  // while `gate` holds a nonzero value, and returns the buffer that holds it.
  id<MTLBuffer> encode_signal_residual(id<MTLComputeCommandEncoder> encoder, id<MTLBuffer> current,
                                       id<MTLBuffer> right_hand_side, float dt,
                                       id<MTLBuffer> gate) {
    [encoder setComputePipelineState:signals_implicit_residual_pipeline_];
    [encoder setBuffer:current offset:0 atIndex:0];
    [encoder setBuffer:right_hand_side offset:0 atIndex:1];
    [encoder setBuffer:signal_cn_terms_ offset:0 atIndex:2];
    [encoder setBuffer:signal_diffusion_ offset:0 atIndex:3];
    [encoder setBuffer:signal_fixed_values_ offset:0 atIndex:4];
    bind_grid_constants(encoder, dt, 5);
    [encoder setBuffer:gate offset:0 atIndex:20];
    dispatch_1d(encoder, signals_implicit_residual_pipeline_, grid_statics_.fluid_level_count());
    [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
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
    const auto& statics = sync_grid(grid);
    const auto fluid_level_count = statics.fluid_level_count();
    ensure_signal_solve_capacity(statics.level_count);
    id<MTLBuffer> current = initial;
    // Encodes one Jacobi sweep from `from` into `to` and its residual terms'
    // sum, all skipped once the batch is finished. Returns the buffer that
    // holds the sum.
    const auto encode_sweep = [&](id<MTLComputeCommandEncoder> encoder, id<MTLBuffer> from,
                                  id<MTLBuffer> to) {
      [encoder setComputePipelineState:signals_implicit_jacobi_pipeline_];
      [encoder setBuffer:from offset:0 atIndex:0];
      [encoder setBuffer:to offset:0 atIndex:1];
      [encoder setBuffer:right_hand_side offset:0 atIndex:2];
      [encoder setBuffer:signal_diffusion_ offset:0 atIndex:3];
      [encoder setBuffer:signal_fixed_values_ offset:0 atIndex:4];
      [encoder setBuffer:error offset:0 atIndex:5];
      bind_grid_constants(encoder, dt, 6);
      [encoder setBuffer:signal_sweep_state_ offset:0 atIndex:21];
      dispatch_1d(encoder, signals_implicit_jacobi_pipeline_, fluid_level_count);
      [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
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
                [encoder setComputePipelineState:signals_square_pipeline_];
                [encoder setBuffer:right_hand_side offset:0 atIndex:0];
                [encoder setBuffer:signal_cn_terms_ offset:0 atIndex:1];
                [encoder setBytes:&fluid_level_count length:sizeof(fluid_level_count) atIndex:2];
                [encoder setBuffer:signal_fluid_sites_ offset:0 atIndex:3];
                [encoder setBytes:&statics.fluid_count
                           length:sizeof(statics.fluid_count)
                          atIndex:4];
                [encoder setBytes:&statics.shape.sites
                           length:sizeof(statics.shape.sites)
                          atIndex:5];
                dispatch_1d(encoder, signals_square_pipeline_, fluid_level_count);
                [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
                return encode_signal_reduction(encoder, fluid_level_count, signal_gate_open_);
              });
            },
        .operator_scale = grid.layout().implicit_operator_scale(dt),
        .begin_sweeps = [&] { *static_cast<std::uint32_t*>(error.contents) = 0; },
        .sweep_batch =
            [&](std::uint32_t count, float threshold) {
              auto* state = static_cast<MetalSweepState*>(signal_sweep_state_.contents);
              *state = {};
              // Sweeps write the two scratch iterates in turn, never the one the
              // solve started from.
              std::vector<id<MTLBuffer>> iterates{current};
              for (std::uint32_t sweep = 0; sweep < count; ++sweep) {
                iterates.push_back(iterates.back() == signal_cn_a_ ? signal_cn_b_ : signal_cn_a_);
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
                  [encoder setComputePipelineState:signals_sweep_check_pipeline_];
                  [encoder setBuffer:reduction offset:0 atIndex:0];
                  [encoder setBuffer:error offset:0 atIndex:1];
                  [encoder setBuffer:signal_sweep_state_ offset:0 atIndex:2];
                  [encoder setBytes:&threshold length:sizeof(threshold) atIndex:3];
                  [encoder setBytes:&statics.level_count
                             length:sizeof(statics.level_count)
                            atIndex:4];
                  [encoder setBytes:&fluid_level_count length:sizeof(fluid_level_count) atIndex:5];
                  dispatch_1d(encoder, signals_sweep_check_pipeline_, 1);
                  [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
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

  void ensure_coupled_capacity(std::size_t cell_count, std::size_t species_level_count,
                               std::size_t instruction_count, std::size_t species_count,
                               std::size_t signal_count, std::size_t workspace_count,
                               std::size_t cell_signal_count, std::size_t grid_level_count) {
    const auto at_least_one = [](std::size_t count) { return std::max<std::size_t>(count, 1); };
    const auto requested_cells = at_least_one(cell_count);
    if (requested_cells > coupled_cell_capacity_) {
      const auto coupled_cell_capacity = std::bit_ceil(requested_cells);
      coupled_centers_ = allocate_shared_buffer(
          device_, coupled_cell_capacity * sizeof(MetalFloat4), "coupled cell centers");
      coupled_geometry_ = allocate_shared_buffer(
          device_, coupled_cell_capacity * sizeof(MetalFloat4), "coupled cell geometry");
      coupled_growth_rates_ = allocate_shared_buffer(device_, coupled_cell_capacity * sizeof(float),
                                                     "coupled growth rates");
      coupled_cell_types_ = allocate_shared_buffer(
          device_, coupled_cell_capacity * sizeof(std::int32_t), "coupled cell types");
      coupled_cell_capacity_ = coupled_cell_capacity;
    }
    const auto requested_species_levels = at_least_one(species_level_count);
    if (requested_species_levels > coupled_species_level_capacity_) {
      const auto coupled_species_level_capacity = std::bit_ceil(requested_species_levels);
      coupled_species_levels_ = allocate_shared_buffer(
          device_, coupled_species_level_capacity * sizeof(float), "coupled species levels");
      coupled_species_level_capacity_ = coupled_species_level_capacity;
    }
    const auto requested_instructions = at_least_one(instruction_count);
    if (requested_instructions > coupled_instruction_capacity_) {
      const auto coupled_instruction_capacity = std::bit_ceil(requested_instructions);
      coupled_instructions_ = allocate_shared_buffer(
          device_, coupled_instruction_capacity * sizeof(MetalRateInstruction),
          "coupled rate instructions");
      coupled_instruction_capacity_ = coupled_instruction_capacity;
    }
    const auto requested_species_outputs = at_least_one(species_count);
    if (requested_species_outputs > coupled_species_output_capacity_) {
      const auto coupled_species_output_capacity = std::bit_ceil(requested_species_outputs);
      coupled_species_outputs_ =
          allocate_shared_buffer(device_, coupled_species_output_capacity * sizeof(std::uint32_t),
                                 "coupled species outputs");
      coupled_species_output_capacity_ = coupled_species_output_capacity;
    }
    const auto requested_signal_outputs = at_least_one(signal_count);
    if (requested_signal_outputs > coupled_signal_output_capacity_) {
      const auto coupled_signal_output_capacity = std::bit_ceil(requested_signal_outputs);
      coupled_signal_outputs_ =
          allocate_shared_buffer(device_, coupled_signal_output_capacity * sizeof(std::uint32_t),
                                 "coupled signal outputs");
      coupled_signal_output_capacity_ = coupled_signal_output_capacity;
    }
    const auto requested_workspace = at_least_one(workspace_count);
    if (requested_workspace > coupled_workspace_capacity_) {
      const auto coupled_workspace_capacity = std::bit_ceil(requested_workspace);
      coupled_workspace_ = allocate_shared_buffer(
          device_, coupled_workspace_capacity * sizeof(float), "coupled workspace");
      coupled_workspace_capacity_ = coupled_workspace_capacity;
    }
    const auto requested_cell_signals = at_least_one(cell_signal_count);
    if (requested_cell_signals > coupled_cell_signal_capacity_) {
      const auto coupled_cell_signal_capacity = std::bit_ceil(requested_cell_signals);
      coupled_cell_signal_rates_ = allocate_shared_buffer(
          device_, coupled_cell_signal_capacity * sizeof(float), "coupled cell signal rates");
      coupled_cell_signal_capacity_ = coupled_cell_signal_capacity;
    }
    if (grid_level_count > coupled_grid_level_capacity_) {
      const auto coupled_grid_level_capacity = std::bit_ceil(grid_level_count);
      const auto byte_count = coupled_grid_level_capacity * sizeof(float);
      coupled_grid_levels_ = allocate_shared_buffer(device_, byte_count, "coupled grid levels");
      coupled_grid_output_ = allocate_shared_buffer(device_, byte_count, "coupled grid output");
      coupled_grid_level_capacity_ = coupled_grid_level_capacity;
    }
    if (coupled_error_ == nil) {
      coupled_error_ = allocate_shared_buffer(device_, sizeof(std::uint32_t), "coupled error flag");
    }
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
      [encoder setComputePipelineState:inclusive_scan_pipeline_];
      [encoder setBuffer:scan_input offset:0 atIndex:0];
      [encoder setBuffer:scan_output offset:0 atIndex:1];
      [encoder setBytes:&offset length:sizeof(offset) atIndex:2];
      [encoder setBytes:&element_count length:sizeof(element_count) atIndex:3];
      dispatch_1d(encoder, inclusive_scan_pipeline_, element_count);
      [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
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
    std::memset(coupled_scatter_counts_.contents, 0, site_count * sizeof(std::uint32_t));
    std::memset(coupled_scatter_cursors_.contents, 0, site_count * sizeof(std::uint32_t));

    [encoder setComputePipelineState:coupled_scatter_stencil_pipeline_];
    [encoder setBuffer:coupled_centers_ offset:0 atIndex:0];
    [encoder setBuffer:coupled_scatter_stencils_ offset:0 atIndex:1];
    [encoder setBytes:&shape length:sizeof(shape) atIndex:2];
    [encoder setBytes:&origin length:sizeof(origin) atIndex:3];
    [encoder setBytes:&spacing length:sizeof(spacing) atIndex:4];
    [encoder setBytes:&cell_count length:sizeof(cell_count) atIndex:5];
    dispatch_1d(encoder, coupled_scatter_stencil_pipeline_, cell_count);
    [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];

    [encoder setComputePipelineState:coupled_scatter_count_pipeline_];
    [encoder setBuffer:coupled_scatter_stencils_ offset:0 atIndex:0];
    [encoder setBuffer:coupled_scatter_counts_ offset:0 atIndex:1];
    [encoder setBytes:&shape length:sizeof(shape) atIndex:2];
    [encoder setBytes:&cell_count length:sizeof(cell_count) atIndex:3];
    dispatch_1d(encoder, coupled_scatter_count_pipeline_, cell_count);
    [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];

    id<MTLBuffer> ends =
        encode_inclusive_scan(encoder, coupled_scatter_counts_, coupled_scatter_scan_a_,
                              coupled_scatter_scan_b_, site_count);

    [encoder setComputePipelineState:coupled_scatter_fill_pipeline_];
    [encoder setBuffer:coupled_scatter_stencils_ offset:0 atIndex:0];
    [encoder setBuffer:coupled_scatter_cursors_ offset:0 atIndex:1];
    [encoder setBuffer:ends offset:0 atIndex:2];
    [encoder setBuffer:coupled_scatter_cells_ offset:0 atIndex:3];
    [encoder setBytes:&shape length:sizeof(shape) atIndex:4];
    [encoder setBytes:&cell_count length:sizeof(cell_count) atIndex:5];
    dispatch_1d(encoder, coupled_scatter_fill_pipeline_, cell_count);
    [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];

    [encoder setComputePipelineState:coupled_scatter_sort_pipeline_];
    [encoder setBuffer:ends offset:0 atIndex:0];
    [encoder setBuffer:coupled_scatter_cells_ offset:0 atIndex:1];
    [encoder setBytes:&site_count length:sizeof(site_count) atIndex:2];
    dispatch_1d(encoder, coupled_scatter_sort_pipeline_, site_count);
    [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
    return ends;
  }

  void ensure_coupled_scatter_capacity(std::size_t cell_count, std::size_t site_count) {
    const auto requested_cells = std::max<std::size_t>(cell_count, 1);
    if (requested_cells > coupled_scatter_cell_capacity_) {
      const auto coupled_scatter_cell_capacity = std::bit_ceil(requested_cells);
      coupled_scatter_stencils_ = allocate_shared_buffer(
          device_, coupled_scatter_cell_capacity * sizeof(MetalUInt2), "coupled scatter stencils");
      coupled_scatter_cells_ = allocate_shared_buffer(
          device_, coupled_scatter_cell_capacity * scatter_stencil_sites * sizeof(std::uint32_t),
          "coupled scatter cell lists");
      coupled_scatter_cell_capacity_ = coupled_scatter_cell_capacity;
    }
    if (site_count > coupled_scatter_site_capacity_) {
      const auto coupled_scatter_site_capacity = std::bit_ceil(site_count);
      const auto byte_count = coupled_scatter_site_capacity * sizeof(std::uint32_t);
      coupled_scatter_counts_ =
          allocate_shared_buffer(device_, byte_count, "coupled scatter counts");
      coupled_scatter_cursors_ =
          allocate_shared_buffer(device_, byte_count, "coupled scatter cursors");
      coupled_scatter_scan_a_ =
          allocate_shared_buffer(device_, byte_count, "coupled scatter scan A");
      coupled_scatter_scan_b_ =
          allocate_shared_buffer(device_, byte_count, "coupled scatter scan B");
      coupled_scatter_site_capacity_ = coupled_scatter_site_capacity;
    }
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
  id<MTLBuffer> signal_gate_open_{nil};
  id<MTLBuffer> signal_sweep_state_{nil};
  id<MTLComputePipelineState> coupled_cells_pipeline_{nil};
  id<MTLComputePipelineState> coupled_grid_pipeline_{nil};
  id<MTLComputePipelineState> coupled_scatter_stencil_pipeline_{nil};
  id<MTLComputePipelineState> coupled_scatter_count_pipeline_{nil};
  id<MTLComputePipelineState> coupled_scatter_fill_pipeline_{nil};
  id<MTLComputePipelineState> coupled_scatter_sort_pipeline_{nil};
  id<MTLComputePipelineState> inclusive_scan_pipeline_{nil};
  id<MTLComputePipelineState> cell_rules_pipeline_{nil};
  // The buffers of a cell rule evaluation, in the order its kernel binds them.
  std::array<id<MTLBuffer>, 14> cell_rule_buffers_{};
  std::unique_ptr<metal::FlowSolver> flow_solver_;
  std::unique_ptr<metal::CellKernels> cell_kernels_;
  std::unique_ptr<detail::ContactStepDevice> step_device_;

  id<MTLBuffer> signal_diffusion_{nil};
  id<MTLBuffer> signal_fixed_values_{nil};
  id<MTLBuffer> signal_reaction_source_{nil};
  id<MTLBuffer> signal_reaction_loss_{nil};
  id<MTLBuffer> signal_obstacles_{nil};
  id<MTLBuffer> signal_x_faces_{nil};
  id<MTLBuffer> signal_y_faces_{nil};
  id<MTLBuffer> signal_z_faces_{nil};
  std::size_t signal_face_capacity_{0};
  id<MTLBuffer> signal_fluid_sites_{nil};
  std::size_t grid_static_capacity_{0};
  std::size_t signal_count_capacity_{0};
  // The grid specification the transport buffers hold, zero for none, and
  // what the kernels are told of it.
  std::uint64_t grid_revision_{0};
  GridStatics grid_statics_;
  // The site count of the obstacle mask on the device, zero for none.
  std::size_t grid_site_count_{0};
  id<MTLBuffer> signal_cn_a_{nil};
  id<MTLBuffer> signal_cn_b_{nil};
  id<MTLBuffer> signal_cn_terms_{nil};
  id<MTLBuffer> signal_cn_reduce_a_{nil};
  id<MTLBuffer> signal_cn_reduce_b_{nil};
  std::size_t signal_solve_capacity_{0};

  id<MTLBuffer> coupled_species_levels_{nil};
  id<MTLBuffer> coupled_centers_{nil};
  id<MTLBuffer> coupled_geometry_{nil};
  id<MTLBuffer> coupled_growth_rates_{nil};
  id<MTLBuffer> coupled_cell_types_{nil};
  id<MTLBuffer> coupled_instructions_{nil};
  id<MTLBuffer> coupled_species_outputs_{nil};
  id<MTLBuffer> coupled_signal_outputs_{nil};
  id<MTLBuffer> coupled_workspace_{nil};
  id<MTLBuffer> coupled_cell_signal_rates_{nil};
  id<MTLBuffer> coupled_grid_levels_{nil};
  id<MTLBuffer> coupled_grid_output_{nil};
  id<MTLBuffer> coupled_error_{nil};
  std::size_t coupled_cell_capacity_{0};
  std::size_t coupled_species_level_capacity_{0};
  std::size_t coupled_instruction_capacity_{0};
  std::size_t coupled_species_output_capacity_{0};
  std::size_t coupled_signal_output_capacity_{0};
  std::size_t coupled_workspace_capacity_{0};
  std::size_t coupled_cell_signal_capacity_{0};
  std::size_t coupled_grid_level_capacity_{0};
  // A trilinear stencil covers at most eight lattice sites.
  static constexpr std::size_t scatter_stencil_sites = 8;
  id<MTLBuffer> coupled_scatter_stencils_{nil};
  id<MTLBuffer> coupled_scatter_cells_{nil};
  id<MTLBuffer> coupled_scatter_counts_{nil};
  id<MTLBuffer> coupled_scatter_cursors_{nil};
  id<MTLBuffer> coupled_scatter_scan_a_{nil};
  id<MTLBuffer> coupled_scatter_scan_b_{nil};
  std::size_t coupled_scatter_cell_capacity_{0};
  std::size_t coupled_scatter_site_capacity_{0};
};

// A backend that leaves out any provider method is abstract.
static_assert(!std::is_abstract_v<MetalBackend>, "the Metal backend must implement every provider");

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

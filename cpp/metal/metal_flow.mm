#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "core/conjugate_gradient.hpp"
#include "core/device_types.hpp"
#include "core/flexible_gmres.hpp"
#include "core/flow_depth_system.hpp"
#include "core/flow_multigrid.hpp"
#include "core/flow_resolved_system.hpp"
#include "core/flow_solve_probe.hpp"
#include "core/shared_constants.hpp"
#include "metal_compile_options.hpp"
#include "metal_flow.hpp"
#include "microsimulator/metal/depth_flow_source.hpp"
#include "microsimulator/metal/flow_source.hpp"

namespace microsimulator::metal {
namespace {

using MetalUInt4 = device::uint4;
using MetalFloat4 = device::float4;
using MetalFlowGridParameters = device::FlowGridParameters;
using MetalDepthFlowScales = device::DepthFlowScales;

// A double-word value: an unevaluated sum of two floats, laid out as a Metal
// float2.
struct MetalFloatPair {
  float high;
  float low;
};

static_assert(sizeof(MetalFloatPair) == sizeof(device::float2));

MetalFloatPair split(double value) {
  const auto high = static_cast<float>(value);
  return {high, static_cast<float>(value - static_cast<double>(high))};
}

// Binary64 values as pairs of binary32 words, each value exact as its pair.
std::vector<MetalFloatPair> pairs_of(const std::vector<double>& values, const char* description) {
  std::vector<MetalFloatPair> pairs;
  pairs.reserve(values.size());
  for (const auto value : values) {
    pairs.push_back(split(value));
    if (static_cast<double>(pairs.back().high) + static_cast<double>(pairs.back().low) != value) {
      throw std::invalid_argument(std::string(description) + " is not exact as a pair");
    }
  }
  return pairs;
}

// Pairs of binary32 words read as the binary64 sum of their words.
std::vector<double> sums_of(const MetalFloatPair* pairs, std::size_t count) {
  std::vector<double> result(count);
  for (std::size_t index = 0; index < count; ++index) {
    result[index] = static_cast<double>(pairs[index].high) + static_cast<double>(pairs[index].low);
  }
  return result;
}

// The pressure at every site of a grid, from the pressures of a system's
// active sites, each written to the site it names, into a buffer that is
// zero elsewhere.
void scatter_depth_pressure(std::span<const std::uint32_t> sites, const MetalFloatPair* solved,
                            MetalFloatPair* pressure) {
  for (std::size_t index = 0; index < sites.size(); ++index) {
    pressure[sites[index]] = solved[index];
  }
}

// The inverse square spacing of each axis, computed in binary64 and handed to
// the depth-averaged kernels as a pair of binary32 words.
MetalDepthFlowScales depth_flow_scales(const MetalFloat4& spacing) {
  const std::array inverse_square{
      split(1.0 / (static_cast<double>(spacing.x) * spacing.x)),
      split(1.0 / (static_cast<double>(spacing.y) * spacing.y)),
      split(1.0 / (static_cast<double>(spacing.z) * spacing.z)),
  };
  return {
      .inverse_square_high = {inverse_square[0].high, inverse_square[1].high,
                              inverse_square[2].high, 0.0F},
      .inverse_square_low = {inverse_square[0].low, inverse_square[1].low, inverse_square[2].low,
                             0.0F},
  };
}

[[noreturn]] void throw_metal_error(const char* operation, NSError* error) {
  const char* detail = error == nil ? "unknown Metal error" : error.localizedDescription.UTF8String;
  throw std::runtime_error(std::string(operation) + ": " + detail);
}

id<MTLLibrary> compile_library(id<MTLDevice> device, const char* text, MTLCompileOptions* options,
                               const char* operation) {
  NSString* source = [NSString stringWithUTF8String:text];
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

id<MTLDevice> select_device(std::uint32_t device_index) {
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

id<MTLComputePipelineState> make_pipeline(id<MTLDevice> device, id<MTLLibrary> library,
                                          NSString* name) {
  id<MTLFunction> function = [library newFunctionWithName:name];
  if (function == nil) {
    throw std::runtime_error(std::string("Metal flow function is missing: ") + name.UTF8String);
  }
  NSError* error = nil;
  id<MTLComputePipelineState> pipeline = [device newComputePipelineStateWithFunction:function
                                                                               error:&error];
  if (pipeline == nil) {
    throw_metal_error("failed to create a Metal flow pipeline", error);
  }
  return pipeline;
}

void wait_for_command(id<MTLCommandBuffer> command, const char* operation) {
  [command commit];
  [command waitUntilCompleted];
  if (command.status == MTLCommandBufferStatusError) {
    throw_metal_error(operation, command.error);
  }
}

std::uint32_t checked_count(std::size_t count, const char* description) {
  if (count == 0 || count > std::numeric_limits<std::uint32_t>::max()) {
    throw std::overflow_error(std::string("Metal flow ") + description +
                              " must fit the nonzero uint32 index space");
  }
  return static_cast<std::uint32_t>(count);
}

MetalFlowGridParameters make_grid_parameters(const detail::FlowGridLayout& layout) {
  const auto site_count = checked_count(layout.site_count(), "site count");
  const auto face_count = checked_count(layout.total_face_count(), "face count");
  const auto offsets = layout.face_offsets();
  const auto counts = layout.face_counts();
  for (const auto value : offsets) {
    static_cast<void>(checked_count(value == 0 ? 1 : value, "face offset"));
  }
  for (const auto value : counts) {
    static_cast<void>(checked_count(value, "component face count"));
  }
  const auto spacing = layout.spacing();
  return {
      .dimensions = {layout.dimensions()[0], layout.dimensions()[1], layout.dimensions()[2], 0},
      .spacing = {spacing[0], spacing[1], spacing[2], 0.0F},
      .inverse_spacing_squared =
          {
              1.0F / (spacing[0] * spacing[0]),
              1.0F / (spacing[1] * spacing[1]),
              1.0F / (spacing[2] * spacing[2]),
              0.0F,
          },
      .face_offsets = {static_cast<std::uint32_t>(offsets[0]),
                       static_cast<std::uint32_t>(offsets[1]),
                       static_cast<std::uint32_t>(offsets[2]), face_count},
      .face_counts = {static_cast<std::uint32_t>(counts[0]), static_cast<std::uint32_t>(counts[1]),
                      static_cast<std::uint32_t>(counts[2]), face_count},
      .site_count = site_count,
      .total_face_count = face_count,
      .padding0 = 0,
      .padding1 = 0,
  };
}

struct PcgReport {
  std::uint32_t iterations{0};
  float relative_residual{0.0F};
};

}  // namespace

struct FlowSolver::Impl {
  explicit Impl(std::uint32_t device_index) {
    @autoreleasepool {
      device = select_device(device_index);
      queue = [device newCommandQueue];
      if (queue == nil) {
        throw std::runtime_error("failed to create a Metal flow command queue");
      }
      id<MTLLibrary> library =
          compile_library(device, flow_source, safe_math_options(), "failed to compile Metal flow");
      id<MTLLibrary> depth_library = compile_library(device, depth_flow_source, safe_math_options(),
                                                     "failed to compile Metal depth flow");
      depth_operator = make_pipeline(device, depth_library, @"depth_pair_operator");
      depth_velocity = make_pipeline(device, depth_library, @"depth_pair_velocity");
      depth_initialize = make_pipeline(device, depth_library, @"depth_pair_initialize");
      depth_update = make_pipeline(device, depth_library, @"depth_pair_update");
      depth_precondition = make_pipeline(device, depth_library, @"depth_pair_precondition");
      depth_direction = make_pipeline(device, depth_library, @"depth_pair_direction");
      depth_dot = make_pipeline(device, depth_library, @"depth_pair_dot");
      depth_sum = make_pipeline(device, depth_library, @"depth_pair_sum");
      depth_fold = make_pipeline(device, depth_library, @"depth_pair_fold");
      depth_step_length = make_pipeline(device, depth_library, @"depth_pair_step_length");
      depth_step_weight = make_pipeline(device, depth_library, @"depth_pair_step_weight");
      depth_solve = make_pipeline(device, depth_library, @"depth_pair_solve");
      momentum = make_pipeline(device, library, @"resolved_flow_momentum");
      gradient = make_pipeline(device, library, @"resolved_flow_gradient");
      divergence = make_pipeline(device, library, @"resolved_flow_divergence");
      wall_shear = make_pipeline(device, library, @"resolved_flow_wall_shear");
      convection = make_pipeline(device, library, @"resolved_flow_convection");
      pcg_initialize = make_pipeline(device, library, @"flow_pcg_initialize");
      pcg_precondition = make_pipeline(device, library, @"flow_pcg_precondition");
      vector_combine = make_pipeline(device, library, @"flow_vector_combine");
      vector_subtract = make_pipeline(device, library, @"flow_vector_subtract");
      pressure_smooth = make_pipeline(device, library, @"pressure_smooth");
      pressure_smooth_pair = make_pipeline(device, library, @"pressure_smooth_pair");
      pressure_smooth_dot = make_pipeline(device, library, @"pressure_smooth_dot");
      pressure_restrict = make_pipeline(device, library, @"pressure_restrict");
      pressure_prolong_smooth = make_pipeline(device, library, @"pressure_prolong_smooth");
      pressure_operator_dot = make_pipeline(device, library, @"pressure_operator_dot");
      pressure_dense_solve = make_pipeline(device, library, @"pressure_dense_solve");
      partial_reduce = make_pipeline(device, library, @"flow_partial_reduce");
      momentum_dot = make_pipeline(device, library, @"resolved_flow_momentum_dot");
      block_operator = make_pipeline(device, library, @"resolved_flow_block_operator");
      pcg_begin = make_pipeline(device, library, @"flow_pcg_begin");
      pcg_step_length = make_pipeline(device, library, @"flow_pcg_step_length");
      pcg_step = make_pipeline(device, library, @"flow_pcg_step");
      pcg_step_weight = make_pipeline(device, library, @"flow_pcg_step_weight");
      pcg_turn = make_pipeline(device, library, @"flow_pcg_turn");
      vector_project_dot = make_pipeline(device, library, @"flow_vector_project_dot");
      scalar_inverse_root = make_pipeline(device, library, @"flow_scalar_inverse_root");
      vector_scale = make_pipeline(device, library, @"flow_vector_scale");
      dot_partial = make_pipeline(device, library, @"flow_dot_partial");
      for (id<MTLComputePipelineState> reducing :
           {dot_partial, partial_reduce, momentum_dot, pressure_operator_dot, pressure_smooth_dot,
            pcg_initialize, pcg_begin, pcg_step_length, pcg_step, pcg_step_weight,
            vector_project_dot}) {
        if (reducing.maxTotalThreadsPerThreadgroup < reduction_width) {
          throw std::runtime_error("Metal flow reduction requires " +
                                   std::to_string(reduction_width) + " threads per threadgroup");
        }
      }
    }
  }

  id<MTLBuffer> allocate(std::size_t byte_count, const char* description) const {
    id<MTLBuffer> buffer = [device newBufferWithLength:byte_count
                                               options:MTLResourceStorageModeShared];
    if (buffer == nil) {
      throw std::runtime_error(std::string("failed to allocate Metal flow ") + description);
    }
    return buffer;
  }

  template <typename T>
  id<MTLBuffer> upload(std::span<const T> values, const char* description) const {
    if (values.empty()) {
      throw std::logic_error(std::string("cannot upload an empty Metal flow ") + description);
    }
    auto buffer = allocate(values.size_bytes(), description);
    std::memcpy(buffer.contents, values.data(), values.size_bytes());
    return buffer;
  }

  id<MTLBuffer> float_buffer(std::size_t count, const char* description) const {
    return allocate(count * sizeof(float), description);
  }

  template <typename Bind>
  void dispatch(id<MTLComputePipelineState> pipeline, std::uint32_t count, const char* operation,
                Bind&& bind) const {
    @autoreleasepool {
      id<MTLCommandBuffer> command = [queue commandBuffer];
      id<MTLComputeCommandEncoder> encoder = [command computeCommandEncoder];
      if (command == nil || encoder == nil) {
        throw std::runtime_error(std::string(operation) + ": failed to create a command");
      }
      [encoder setComputePipelineState:pipeline];
      bind(encoder);
      const auto width = std::min<NSUInteger>(pipeline.maxTotalThreadsPerThreadgroup, 256);
      [encoder dispatchThreads:MTLSizeMake(count, 1, 1)
          threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
      [encoder endEncoding];
      wait_for_command(command, operation);
    }
  }

  double dot(id<MTLBuffer> left, id<MTLBuffer> right, std::uint32_t count,
             id<MTLBuffer> partials) const {
    const auto group_count = (count + reduction_width - 1) / reduction_width;
    @autoreleasepool {
      id<MTLCommandBuffer> command = [queue commandBuffer];
      id<MTLComputeCommandEncoder> encoder = [command computeCommandEncoder];
      if (command == nil || encoder == nil) {
        throw std::runtime_error("Metal flow reduction failed to create a command");
      }
      [encoder setComputePipelineState:dot_partial];
      [encoder setBuffer:left offset:0 atIndex:0];
      [encoder setBuffer:right offset:0 atIndex:1];
      [encoder setBuffer:partials offset:0 atIndex:2];
      [encoder setBytes:&count length:sizeof(count) atIndex:3];
      [encoder dispatchThreadgroups:MTLSizeMake(group_count, 1, 1)
              threadsPerThreadgroup:MTLSizeMake(reduction_width, 1, 1)];
      [encoder endEncoding];
      wait_for_command(command, "Metal flow reduction failed");
    }
    const auto* values = static_cast<const float*>(partials.contents);
    double result = 0.0;
    for (std::uint32_t index = 0; index < group_count; ++index) {
      result += values[index];
    }
    return result;
  }

  id<MTLBuffer> pair_buffer(std::size_t count, const char* description) const {
    return allocate(count * sizeof(MetalFloatPair), description);
  }

  // Where the depth-averaged kernels keep a solve's scalars and counters.
  enum DepthScalar : std::uint32_t {
    depth_rho = 0,
    depth_curvature = 1,
    depth_residual_squared = 2,
    depth_next_rho = 3,
    depth_scalar_count = 6,
  };
  enum DepthCounter : std::uint32_t {
    depth_iterations = 0,
    depth_stopped = 1,
    depth_converged = 2,
    depth_failure = 3,
    depth_counter_count = 4,
  };

  // Encodes one kernel over `count` threads into a command that other
  // dispatches share. Dispatches of one encoder run in the order encoded.
  template <typename Bind>
  static void encode(id<MTLComputeCommandEncoder> encoder, id<MTLComputePipelineState> pipeline,
                     std::uint32_t count, Bind&& bind) {
    [encoder setComputePipelineState:pipeline];
    bind(encoder);
    const auto width = std::min<NSUInteger>(pipeline.maxTotalThreadsPerThreadgroup, 256);
    [encoder dispatchThreads:MTLSizeMake(count, 1, 1)
        threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
  }

  // The blocks a reduction over `count` values leaves partials for.
  static std::uint32_t block_count_of(std::uint32_t count) {
    return (count + reduction_width - 1) / reduction_width;
  }

  // Encodes one kernel that reduces as it goes: one threadgroup for each
  // block of `count` values.
  template <typename Bind>
  static void encode_blocks(id<MTLComputeCommandEncoder> encoder,
                            id<MTLComputePipelineState> pipeline, std::uint32_t count,
                            Bind&& bind) {
    [encoder setComputePipelineState:pipeline];
    bind(encoder);
    [encoder dispatchThreadgroups:MTLSizeMake(block_count_of(count), 1, 1)
            threadsPerThreadgroup:MTLSizeMake(reduction_width, 1, 1)];
  }

  // Encodes one kernel that a single threadgroup runs.
  template <typename Bind>
  static void encode_group(id<MTLComputeCommandEncoder> encoder,
                           id<MTLComputePipelineState> pipeline, Bind&& bind) {
    [encoder setComputePipelineState:pipeline];
    bind(encoder);
    [encoder dispatchThreadgroups:MTLSizeMake(1, 1, 1)
            threadsPerThreadgroup:MTLSizeMake(reduction_width, 1, 1)];
  }

  // Encodes the dot product of two double-word vectors, left among the
  // solve's scalars at `place`.
  void encode_depth_dot(id<MTLComputeCommandEncoder> encoder, id<MTLBuffer> left,
                        id<MTLBuffer> right, std::uint32_t count, id<MTLBuffer> partials,
                        id<MTLBuffer> folded, id<MTLBuffer> scalars, std::uint32_t place) const {
    const auto block_width = reduction_width;
    auto block_count = (count + block_width - 1) / block_width;
    encode(encoder, depth_dot, block_count, [&](id<MTLComputeCommandEncoder> bound) {
      [bound setBuffer:left offset:0 atIndex:0];
      [bound setBuffer:right offset:0 atIndex:1];
      [bound setBuffer:partials offset:0 atIndex:2];
      [bound setBytes:&count length:sizeof(count) atIndex:3];
      [bound setBytes:&block_width length:sizeof(block_width) atIndex:4];
    });
    // The partials are added in groups, and the groups by one thread, so
    // that no thread adds more than a few hundred values.
    id<MTLBuffer> terms = partials;
    if (block_count > 2 * depth_fold_width) {
      const auto group_width = depth_fold_width;
      const auto group_count = (block_count + group_width - 1) / group_width;
      encode(encoder, depth_fold, group_count, [&](id<MTLComputeCommandEncoder> bound) {
        [bound setBuffer:partials offset:0 atIndex:0];
        [bound setBuffer:folded offset:0 atIndex:1];
        [bound setBytes:&block_count length:sizeof(block_count) atIndex:2];
        [bound setBytes:&group_width length:sizeof(group_width) atIndex:3];
      });
      terms = folded;
      block_count = group_count;
    }
    encode(encoder, depth_sum, 1, [&](id<MTLComputeCommandEncoder> bound) {
      [bound setBuffer:terms offset:0 atIndex:0];
      [bound setBuffer:scalars offset:0 atIndex:1];
      [bound setBytes:&block_count length:sizeof(block_count) atIndex:2];
      [bound setBytes:&place length:sizeof(place) atIndex:3];
    });
  }

  // Runs what `body` encodes as one command and waits for it.
  template <typename Body>
  void run_command(const char* operation, Body&& body) const {
    @autoreleasepool {
      id<MTLCommandBuffer> command = [queue commandBuffer];
      id<MTLComputeCommandEncoder> encoder = [command computeCommandEncoder];
      if (command == nil || encoder == nil) {
        throw std::runtime_error(std::string(operation) + ": failed to create a command");
      }
      body(encoder);
      [encoder endEncoding];
      wait_for_command(command, operation);
    }
  }

  // Solves one depth-averaged pressure system for the velocity on every face
  // of its grid and the pressure at every site.
  detail::DepthSystemSolve solve_depth_system(const detail::DepthAveragedFlowSystem& system,
                                              float tolerance, std::uint32_t max_iterations,
                                              PcgReport& report) const {
    const auto grid = make_grid_parameters(system.layout());
    const auto& active = system.active();
    const auto count = static_cast<std::uint32_t>(active.size());
    const auto mobility_buffer = upload<float>(system.mobility(), "depth mobility");
    const auto diagonal_buffer = upload<float>(active.diagonal, "depth diagonal");
    const auto rhs_buffer = upload<float>(active.right_hand_side, "depth right-hand side");
    const auto boundary_buffer =
        upload<float>(active.boundary_conductance, "depth boundary conductance");
    const auto neighbor_buffer = upload<std::uint32_t>(active.neighbors, "depth neighbors");
    const auto conductance_buffer = upload<float>(active.conductance, "depth conductance");
    const auto face_conductance_buffer =
        upload<float>(system.face_conductance(), "depth face conductance");
    const auto face_pressure_buffer = upload<float>(system.face_pressure(), "depth face pressure");
    const auto solution_buffer = pair_buffer(count, "depth active pressure");
    const auto velocity_buffer = float_buffer(grid.total_face_count, "depth velocity");
    report = solve_depth_pcg(rhs_buffer, diagonal_buffer, neighbor_buffer, conductance_buffer,
                             boundary_buffer, solution_buffer, count, grid.spacing, tolerance,
                             max_iterations);
    // The velocity kernel reads a pressure at every site of the grid; a new
    // buffer is zero, which is the pressure of a site that is not active.
    const auto pressure_buffer = pair_buffer(grid.site_count, "depth pressure");
    const auto* solved = static_cast<const MetalFloatPair*>(solution_buffer.contents);
    scatter_depth_pressure(active.sites, solved,
                           static_cast<MetalFloatPair*>(pressure_buffer.contents));
    dispatch(depth_velocity, grid.total_face_count,
             "Metal depth-averaged velocity reconstruction failed",
             [&](id<MTLComputeCommandEncoder> encoder) {
               [encoder setBuffer:pressure_buffer offset:0 atIndex:0];
               [encoder setBuffer:mobility_buffer offset:0 atIndex:1];
               [encoder setBuffer:velocity_buffer offset:0 atIndex:2];
               [encoder setBytes:&grid length:sizeof(grid) atIndex:3];
               [encoder setBuffer:face_conductance_buffer offset:0 atIndex:4];
               [encoder setBuffer:face_pressure_buffer offset:0 atIndex:5];
             });
    const auto* values = static_cast<const float*>(velocity_buffer.contents);
    detail::DepthSystemSolve result{.velocity = {values, values + grid.total_face_count},
                                    .pressure = std::vector<double>(grid.site_count, 0.0)};
    for (std::uint32_t index = 0; index < count; ++index) {
      result.pressure[active.sites[index]] =
          static_cast<double>(solved[index].high) + static_cast<double>(solved[index].low);
    }
    return result;
  }

  // The depth-averaged pressure solve over a system's active sites, on
  // double-word vectors, which follow the double-precision vectors of the CPU
  // and CUDA backends. The solve's scalars stay on the device, so the host
  // waits once for each batch of iterations.
  PcgReport solve_depth_pcg(id<MTLBuffer> right_hand_side, id<MTLBuffer> diagonal,
                            id<MTLBuffer> neighbors, id<MTLBuffer> conductance,
                            id<MTLBuffer> boundary_conductance, id<MTLBuffer> solution,
                            std::uint32_t count, const MetalFloat4& spacing, float tolerance,
                            std::uint32_t max_iterations) const {
    const auto scales = depth_flow_scales(spacing);
    // A system of up to this many sites is solved in one threadgroup, every
    // iteration in one command.
    const auto in_one_group = count <= depth_group_sites;
    const auto residual = pair_buffer(count, "depth residual");
    const auto preconditioned = pair_buffer(count, "depth preconditioned residual");
    const auto direction = pair_buffer(count, "depth direction");
    const auto transformed = pair_buffer(count, "depth transformed vector");
    const auto partial_count = (count + reduction_width - 1) / reduction_width;
    const auto partials = pair_buffer(partial_count, "depth reduction partials");
    const auto folded = pair_buffer((partial_count + depth_fold_width - 1) / depth_fold_width,
                                    "depth folded partials");
    const auto scalars = pair_buffer(depth_scalar_count, "depth solve scalars");
    const auto counters =
        allocate(depth_counter_count * sizeof(std::uint32_t), "depth solve counters");
    const auto scalar = [&](std::uint32_t place) {
      const auto value = static_cast<const MetalFloatPair*>(scalars.contents)[place];
      return static_cast<double>(value.high) + static_cast<double>(value.low);
    };
    const auto counter = [&](std::uint32_t place) {
      return static_cast<const std::uint32_t*>(counters.contents)[place];
    };
    const detail::BatchedConjugateGradientOperations operations{
        .initialize =
            [&] {
              std::memset(scalars.contents, 0, scalars.length);
              std::memset(counters.contents, 0, counters.length);
              run_command("Metal depth-averaged PCG initialization failed",
                          [&](id<MTLComputeCommandEncoder> encoder) {
                            encode(encoder, depth_initialize, count,
                                   [&](id<MTLComputeCommandEncoder> bound) {
                                     [bound setBuffer:right_hand_side offset:0 atIndex:0];
                                     [bound setBuffer:diagonal offset:0 atIndex:1];
                                     [bound setBuffer:solution offset:0 atIndex:2];
                                     [bound setBuffer:residual offset:0 atIndex:3];
                                     [bound setBuffer:preconditioned offset:0 atIndex:4];
                                     [bound setBuffer:direction offset:0 atIndex:5];
                                     [bound setBytes:&count length:sizeof(count) atIndex:6];
                                   });
                            encode_depth_dot(encoder, residual, residual, count, partials, folded,
                                             scalars, depth_residual_squared);
                            encode_depth_dot(encoder, residual, preconditioned, count, partials,
                                             folded, scalars, depth_rho);
                          });
              return scalar(depth_residual_squared);
            },
        .iterate =
            [&](std::uint32_t iterations, double threshold) {
              const auto bound_squared = split(threshold);
              if (in_one_group) {
                run_command(
                    "Metal depth-averaged PCG failed", [&](id<MTLComputeCommandEncoder> encoder) {
                      [encoder setComputePipelineState:depth_solve];
                      [encoder setBuffer:solution offset:0 atIndex:0];
                      [encoder setBuffer:residual offset:0 atIndex:1];
                      [encoder setBuffer:preconditioned offset:0 atIndex:2];
                      [encoder setBuffer:direction offset:0 atIndex:3];
                      [encoder setBuffer:transformed offset:0 atIndex:4];
                      [encoder setBuffer:diagonal offset:0 atIndex:5];
                      [encoder setBuffer:neighbors offset:0 atIndex:6];
                      [encoder setBuffer:conductance offset:0 atIndex:7];
                      [encoder setBuffer:boundary_conductance offset:0 atIndex:8];
                      [encoder setBuffer:scalars offset:0 atIndex:11];
                      [encoder setBuffer:counters offset:0 atIndex:12];
                      [encoder setBytes:&count length:sizeof(count) atIndex:13];
                      [encoder setBytes:&scales length:sizeof(scales) atIndex:14];
                      [encoder setBytes:&bound_squared length:sizeof(bound_squared) atIndex:15];
                      [encoder setBytes:&iterations length:sizeof(iterations) atIndex:16];
                      const auto width =
                          std::min<NSUInteger>(depth_solve.maxTotalThreadsPerThreadgroup, 1024);
                      [encoder dispatchThreadgroups:MTLSizeMake(1, 1, 1)
                              threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
                    });
                return detail::ConjugateGradientProgress{
                    .iterations = counter(depth_iterations),
                    .converged = counter(depth_converged) != 0,
                    .failure =
                        static_cast<detail::ConjugateGradientFailure>(counter(depth_failure)),
                    .residual_squared = scalar(depth_residual_squared),
                };
              }
              run_command(
                  "Metal depth-averaged PCG iteration failed",
                  [&](id<MTLComputeCommandEncoder> encoder) {
                    for (std::uint32_t iteration = 0; iteration < iterations; ++iteration) {
                      encode(encoder, depth_operator, count,
                             [&](id<MTLComputeCommandEncoder> bound) {
                               [bound setBuffer:direction offset:0 atIndex:0];
                               [bound setBuffer:neighbors offset:0 atIndex:1];
                               [bound setBuffer:conductance offset:0 atIndex:2];
                               [bound setBuffer:transformed offset:0 atIndex:3];
                               [bound setBytes:&count length:sizeof(count) atIndex:4];
                               [bound setBytes:&scales length:sizeof(scales) atIndex:5];
                               [bound setBuffer:boundary_conductance offset:0 atIndex:6];
                             });
                      encode_depth_dot(encoder, direction, transformed, count, partials, folded,
                                       scalars, depth_curvature);
                      encode(encoder, depth_step_length, 1,
                             [&](id<MTLComputeCommandEncoder> bound) {
                               [bound setBuffer:scalars offset:0 atIndex:0];
                               [bound setBuffer:counters offset:0 atIndex:1];
                             });
                      encode(encoder, depth_update, count, [&](id<MTLComputeCommandEncoder> bound) {
                        [bound setBuffer:solution offset:0 atIndex:0];
                        [bound setBuffer:residual offset:0 atIndex:1];
                        [bound setBuffer:direction offset:0 atIndex:2];
                        [bound setBuffer:transformed offset:0 atIndex:3];
                        [bound setBuffer:scalars offset:0 atIndex:4];
                        [bound setBytes:&count length:sizeof(count) atIndex:5];
                      });
                      encode_depth_dot(encoder, residual, residual, count, partials, folded,
                                       scalars, depth_residual_squared);
                      encode(encoder, depth_precondition, count,
                             [&](id<MTLComputeCommandEncoder> bound) {
                               [bound setBuffer:residual offset:0 atIndex:0];
                               [bound setBuffer:diagonal offset:0 atIndex:1];
                               [bound setBuffer:preconditioned offset:0 atIndex:2];
                               [bound setBytes:&count length:sizeof(count) atIndex:3];
                             });
                      encode_depth_dot(encoder, residual, preconditioned, count, partials, folded,
                                       scalars, depth_next_rho);
                      encode(
                          encoder, depth_step_weight, 1, [&](id<MTLComputeCommandEncoder> bound) {
                            [bound setBuffer:scalars offset:0 atIndex:0];
                            [bound setBuffer:counters offset:0 atIndex:1];
                            [bound setBytes:&bound_squared length:sizeof(bound_squared) atIndex:2];
                          });
                      encode(encoder, depth_direction, count,
                             [&](id<MTLComputeCommandEncoder> bound) {
                               [bound setBuffer:preconditioned offset:0 atIndex:0];
                               [bound setBuffer:direction offset:0 atIndex:1];
                               [bound setBuffer:scalars offset:0 atIndex:2];
                               [bound setBytes:&count length:sizeof(count) atIndex:3];
                             });
                    }
                  });
              return detail::ConjugateGradientProgress{
                  .iterations = counter(depth_iterations),
                  .converged = counter(depth_converged) != 0,
                  .failure = static_cast<detail::ConjugateGradientFailure>(counter(depth_failure)),
                  .residual_squared = scalar(depth_residual_squared),
              };
            },
    };
    const auto report = detail::batched_conjugate_gradient(
        operations, tolerance, max_iterations, in_one_group ? max_iterations : depth_batch,
        "Metal depth-averaged flow");
    return {.iterations = report.iterations,
            .relative_residual = static_cast<float>(report.relative_residual)};
  }

  void combine(id<MTLBuffer> source, id<MTLBuffer> target, float alpha, float beta,
               std::uint32_t count) const {
    if (!std::isfinite(alpha)) throw std::runtime_error("non-finite Metal Krylov coefficient");
    dispatch(vector_combine, count, "Metal Krylov vector update",
             [&](id<MTLComputeCommandEncoder> encoder) {
               [encoder setBuffer:source offset:0 atIndex:0];
               [encoder setBuffer:target offset:0 atIndex:1];
               [encoder setBytes:&alpha length:sizeof(alpha) atIndex:2];
               [encoder setBytes:&beta length:sizeof(beta) atIndex:3];
               [encoder setBytes:&count length:sizeof(count) atIndex:4];
             });
  }

  // A span of a buffer: where a vector starts in it.
  struct View {
    id<MTLBuffer> buffer;
    NSUInteger offset{0};
  };

  static void bind(id<MTLComputeCommandEncoder> encoder, const View& view, NSUInteger index) {
    [encoder setBuffer:view.buffer offset:view.offset atIndex:index];
  }

  // One level of the pressure operator on the device.
  struct Level {
    device::PressureLevelData data;
    std::uint32_t coarse_count;
    // The coarsest level's inverse, and nil on every other.
    id<MTLBuffer> inverse;
    id<MTLBuffer> diagonal;
    id<MTLBuffer> lower;
    id<MTLBuffer> upper;
    id<MTLBuffer> sought;
    id<MTLBuffer> correction;
    id<MTLBuffer> scratch;
  };

  // The vectors, scalars and counters of one conjugate-gradient solve that
  // iterates on the device, and the iterations its next run encodes.
  struct Solve {
    std::uint32_t count{0};
    std::uint32_t budget{0};
    id<MTLBuffer> residual;
    id<MTLBuffer> preconditioned;
    id<MTLBuffer> direction;
    id<MTLBuffer> transformed;
    id<MTLBuffer> scalars;
    id<MTLBuffer> counters;
  };

  // Everything on the device that depends on a block system's operator and
  // not on its right-hand side. Solves of one operator, as the steps of a
  // flow with inertia and the solves of a port basis are, share it.
  struct Prepared {
    std::vector<std::uint8_t> fluid_mask;
    std::vector<std::uint8_t> active_mask;
    std::vector<std::uint8_t> exists_mask;
    std::vector<float> face_drag_values;
    std::vector<float> flux_weight_values;
    MetalFlowGridParameters grid;
    std::uint32_t total{0};
    float continuity_scale{1.0F};
    id<MTLBuffer> fluid;
    id<MTLBuffer> active;
    id<MTLBuffer> exists;
    id<MTLBuffer> face_drag;
    id<MTLBuffer> flux_weight;
    id<MTLBuffer> face_diagonal;
    id<MTLBuffer> held;
    id<MTLBuffer> free_diagonal;
    // Face and site scratch, and what the operator makes of a direction.
    id<MTLBuffer> gradient;
    id<MTLBuffer> scaled;
    id<MTLBuffer> sought;
    id<MTLBuffer> first;
    id<MTLBuffer> second;
    id<MTLBuffer> work;
    // The block partials of a dot product, those of a residual's dot with
    // what preconditions it, and an Arnoldi step's projections.
    id<MTLBuffer> partials;
    id<MTLBuffer> weighed;
    id<MTLBuffer> projections;
    std::vector<Level> levels;
    // The levels of the momentum operator, for each velocity component.
    std::array<std::vector<Level>, 3> momentum_levels;
    Solve momentum;
    Solve pressure_first;
    Solve pressure_second;
    // Krylov vectors not in use.
    std::vector<id<MTLBuffer>> pool;
  };

  // Where an Arnoldi step keeps its two passes of projections, the square of
  // the norm of what remains, and that norm's inverse.
  static constexpr std::uint32_t projection_stride = 64;
  static constexpr std::uint32_t norm_place = 2 * projection_stride;
  static constexpr std::uint32_t inverse_place = norm_place + 1;

  Solve make_solve(std::uint32_t count, std::uint32_t budget, const char* description) const {
    const auto named = [&](const char* part) { return std::string(description) + " " + part; };
    Solve solve{
        .count = count,
        .budget = budget,
        .residual = float_buffer(count, named("residual").c_str()),
        .preconditioned = float_buffer(count, named("preconditioned residual").c_str()),
        .direction = float_buffer(count, named("direction").c_str()),
        .transformed = float_buffer(count, named("transformed direction").c_str()),
        .scalars = float_buffer(8, named("scalars").c_str()),
        .counters = allocate(4 * sizeof(std::uint32_t), named("counters").c_str()),
    };
    return solve;
  }

  // The device's share of a block system, kept from the last solve when the
  // operator is the same.
  Prepared& prepare(const detail::ResolvedFlowSystem& system) const {
    const auto grid = make_grid_parameters(system.layout());
    if (prepared.has_value() && std::memcmp(&prepared->grid, &grid, sizeof(grid)) == 0 &&
        prepared->fluid_mask == system.fluid() && prepared->active_mask == system.active() &&
        prepared->exists_mask == system.exists() &&
        prepared->face_drag_values == system.face_drag() &&
        prepared->flux_weight_values == system.flux_weight()) {
      return *prepared;
    }
    prepared.reset();
    const auto commutator = detail::pressure_preconditioner(system);
    const auto total = checked_count(
        static_cast<std::size_t>(grid.total_face_count) + grid.site_count, "block system size");
    const auto block_count = block_count_of(total);
    Prepared built{
        .fluid_mask = system.fluid(),
        .active_mask = system.active(),
        .exists_mask = system.exists(),
        .face_drag_values = system.face_drag(),
        .flux_weight_values = system.flux_weight(),
        .grid = grid,
        .total = total,
        .continuity_scale = static_cast<float>(system.continuity_scale()),
        .fluid = upload<std::uint8_t>(system.fluid(), "fluid mask"),
        .active = upload<std::uint8_t>(system.active(), "active face mask"),
        .exists = upload<std::uint8_t>(system.exists(), "face existence mask"),
        .face_drag = upload<float>(system.face_drag(), "face drag"),
        .flux_weight = upload<float>(system.flux_weight(), "face flux weight"),
        .face_diagonal = upload<float>(system.diagonal(), "momentum diagonal"),
        .held = upload<float>(commutator.held, "held pressure mask"),
        .free_diagonal = upload<float>(commutator.free_diagonal, "free pressure diagonal"),
        .gradient = float_buffer(grid.total_face_count, "block gradient"),
        .scaled = float_buffer(grid.total_face_count, "scaled gradient"),
        .sought = float_buffer(grid.site_count, "commutator right-hand side"),
        .first = float_buffer(grid.site_count, "commutator first solve"),
        .second = float_buffer(grid.site_count, "commutator second solve"),
        .work = float_buffer(total, "Arnoldi remainder"),
        .partials = float_buffer(block_count, "reduction partials"),
        // Each velocity component leaves its own blocks.
        .weighed = float_buffer(block_count + 3, "preconditioned reduction partials"),
        .projections = float_buffer(inverse_place + 1, "Arnoldi projections"),
        .levels = {},
        .momentum_levels = {},
        .momentum = make_solve(grid.total_face_count, 8, "momentum"),
        .pressure_first = make_solve(grid.site_count, 6, "pressure"),
        .pressure_second = make_solve(grid.site_count, 6, "pressure"),
        .pool = {},
    };
    const auto place = [&](const std::vector<detail::PressureLevel>& host,
                           std::vector<Level>& levels) {
      for (std::size_t index = 0; index < host.size(); ++index) {
        const auto& level = host[index];
        const auto count = checked_count(level.site_count(), "multigrid level");
        const auto& coarse = index + 1 < host.size() ? host[index + 1].dimensions
                                                     : std::array<std::uint32_t, 3>{1, 1, 1};
        levels.push_back({
            .data = {.dimensions = {level.dimensions[0], level.dimensions[1], level.dimensions[2],
                                    0},
                     .halved = {level.halved[0], level.halved[1], level.halved[2], 0},
                     .shift = {level.shift[0], level.shift[1], level.shift[2], 0},
                     .coarse_dimensions = {coarse[0], coarse[1], coarse[2], 0},
                     .site_count = count,
                     .weight = detail::pressure_smoothing_weight,
                     .padding0 = 0,
                     .padding1 = 0},
            .coarse_count = coarse[0] * coarse[1] * coarse[2],
            .inverse = level.inverse.empty()
                           ? nil
                           : upload<float>(level.inverse, "multigrid coarsest inverse"),
            .diagonal = upload<float>(level.diagonal, "multigrid level diagonal"),
            .lower = upload<float>(level.lower, "multigrid level lower weights"),
            .upper = upload<float>(level.upper, "multigrid level upper weights"),
            .sought = float_buffer(count, "multigrid level right-hand side"),
            .correction = float_buffer(count, "multigrid level correction"),
            .scratch = float_buffer(count, "multigrid level scratch"),
        });
      }
    };
    place(detail::make_pressure_levels(system, commutator.held), built.levels);
    const auto momentum_host = detail::make_momentum_levels(system);
    for (std::size_t component = 0; component < 3; ++component) {
      place(momentum_host[component], built.momentum_levels[component]);
    }
    prepared.emplace(std::move(built));
    return *prepared;
  }

  // Encodes target = alpha * source + beta * target.
  void encode_combine(id<MTLComputeCommandEncoder> encoder, const View& source, const View& target,
                      float alpha, float beta, std::uint32_t count) const {
    encode(encoder, vector_combine, count, [&](id<MTLComputeCommandEncoder> bound) {
      bind(bound, source, 0);
      bind(bound, target, 1);
      [bound setBytes:&alpha length:sizeof(alpha) atIndex:2];
      [bound setBytes:&beta length:sizeof(beta) atIndex:3];
      [bound setBytes:&count length:sizeof(count) atIndex:4];
    });
  }

  // Encodes output = input / diagonal where the diagonal is positive, else
  // zero.
  void encode_divide(id<MTLComputeCommandEncoder> encoder, const View& input,
                     id<MTLBuffer> diagonal, const View& output, std::uint32_t count) const {
    encode(encoder, pcg_precondition, count, [&](id<MTLComputeCommandEncoder> bound) {
      bind(bound, input, 0);
      [bound setBuffer:diagonal offset:0 atIndex:1];
      bind(bound, output, 2);
      [bound setBytes:&count length:sizeof(count) atIndex:3];
    });
  }

  void encode_momentum(id<MTLComputeCommandEncoder> encoder, const Prepared& system,
                       const View& input, const View& output) const {
    encode(encoder, momentum, system.grid.total_face_count,
           [&](id<MTLComputeCommandEncoder> bound) {
             bind(bound, input, 0);
             [bound setBuffer:system.active offset:0 atIndex:1];
             [bound setBuffer:system.exists offset:0 atIndex:2];
             [bound setBuffer:system.face_drag offset:0 atIndex:3];
             bind(bound, output, 4);
             [bound setBytes:&system.grid length:sizeof(system.grid) atIndex:5];
           });
  }

  void encode_gradient(id<MTLComputeCommandEncoder> encoder, const Prepared& system,
                       const View& pressure, const View& output) const {
    encode(encoder, gradient, system.grid.total_face_count,
           [&](id<MTLComputeCommandEncoder> bound) {
             bind(bound, pressure, 0);
             [bound setBuffer:system.fluid offset:0 atIndex:1];
             [bound setBuffer:system.active offset:0 atIndex:2];
             bind(bound, output, 3);
             [bound setBytes:&system.grid length:sizeof(system.grid) atIndex:4];
           });
  }

  void encode_divergence(id<MTLComputeCommandEncoder> encoder, const Prepared& system,
                         const View& velocity, const View& output) const {
    encode(encoder, divergence, system.grid.site_count, [&](id<MTLComputeCommandEncoder> bound) {
      bind(bound, velocity, 0);
      [bound setBuffer:system.fluid offset:0 atIndex:1];
      bind(bound, output, 2);
      [bound setBytes:&system.grid length:sizeof(system.grid) atIndex:3];
      [bound setBuffer:system.flux_weight offset:0 atIndex:4];
    });
  }

  // Encodes the block partials of a dot product.
  void encode_dot_partials(id<MTLComputeCommandEncoder> encoder, const View& left,
                           const View& right, std::uint32_t count, const View& partials) const {
    encode_blocks(encoder, dot_partial, count, [&](id<MTLComputeCommandEncoder> bound) {
      bind(bound, left, 0);
      bind(bound, right, 1);
      bind(bound, partials, 2);
      [bound setBytes:&count length:sizeof(count) atIndex:3];
    });
  }

  // Encodes the sum of the block partials of a dot product over `count`
  // values, left among `scalars` at `place`.
  void encode_reduce(id<MTLComputeCommandEncoder> encoder, const Prepared& system,
                     std::uint32_t count, id<MTLBuffer> scalars, std::uint32_t place) const {
    const auto blocks = block_count_of(count);
    encode_group(encoder, partial_reduce, [&](id<MTLComputeCommandEncoder> bound) {
      [bound setBuffer:system.partials offset:0 atIndex:0];
      [bound setBuffer:scalars offset:0 atIndex:1];
      [bound setBytes:&blocks length:sizeof(blocks) atIndex:2];
      [bound setBytes:&place length:sizeof(place) atIndex:3];
    });
  }

  // Encodes one multigrid cycle over the levels of an operator, from a
  // residual into what preconditions it, and leaves in `partials` the block
  // partials of the dot of the two. Returns how many blocks those are. The
  // finest level works in the two vectors themselves. A level's two sweeps
  // from zero are one kernel, its coarse correction is added within the
  // first sweep after it, and the finest level's last sweep reduces as it
  // goes, so a level is passed over four times a cycle.
  std::uint32_t encode_cycle(id<MTLComputeCommandEncoder> encoder, const std::vector<Level>& levels,
                             const View& residual, const View& preconditioned,
                             const View& partials) const {
    static_assert(detail::pressure_smoothing_sweeps == 2);
    const auto sought = [&](std::size_t index) {
      return index == 0 ? residual : View{levels[index].sought};
    };
    const auto correction = [&](std::size_t index) {
      return index == 0 ? preconditioned : View{levels[index].correction};
    };
    const auto finest_count = levels.front().data.site_count;
    // Which levels start from zero, and which wait for a coarse correction.
    std::vector<std::uint8_t> fresh(levels.size(), 0);
    std::vector<std::uint8_t> waiting(levels.size(), 0);
    detail::pressure_cycle(
        levels.size(), [&](std::size_t index) { fresh[index] = 1; },
        [&](std::size_t index, std::uint32_t) {
          const auto& level = levels[index];
          if (fresh[index] != 0) {
            fresh[index] = 0;
            encode(encoder, pressure_smooth_pair, level.data.site_count,
                   [&](id<MTLComputeCommandEncoder> bound) {
                     bind(bound, sought(index), 0);
                     bind(bound, correction(index), 1);
                     [bound setBuffer:level.diagonal offset:0 atIndex:2];
                     [bound setBuffer:level.lower offset:0 atIndex:3];
                     [bound setBuffer:level.upper offset:0 atIndex:4];
                     [bound setBytes:&level.data length:sizeof(level.data) atIndex:5];
                   });
            return;
          }
          if (waiting[index] == 0) {
            throw std::logic_error("a multigrid level was smoothed out of turn");
          }
          waiting[index] = 0;
          encode(encoder, pressure_prolong_smooth, level.data.site_count,
                 [&](id<MTLComputeCommandEncoder> bound) {
                   bind(bound, sought(index), 0);
                   bind(bound, correction(index), 1);
                   [bound setBuffer:levels[index + 1].correction offset:0 atIndex:2];
                   [bound setBuffer:level.scratch offset:0 atIndex:3];
                   [bound setBuffer:level.diagonal offset:0 atIndex:4];
                   [bound setBuffer:level.lower offset:0 atIndex:5];
                   [bound setBuffer:level.upper offset:0 atIndex:6];
                   [bound setBytes:&level.data length:sizeof(level.data) atIndex:7];
                 });
          const auto last = [&](id<MTLComputeCommandEncoder> bound) {
            bind(bound, sought(index), 0);
            [bound setBuffer:level.scratch offset:0 atIndex:1];
            bind(bound, correction(index), 2);
            [bound setBuffer:level.diagonal offset:0 atIndex:3];
            [bound setBuffer:level.lower offset:0 atIndex:4];
            [bound setBuffer:level.upper offset:0 atIndex:5];
            [bound setBytes:&level.data length:sizeof(level.data) atIndex:6];
          };
          if (index == 0) {
            encode_blocks(encoder, pressure_smooth_dot, level.data.site_count,
                          [&](id<MTLComputeCommandEncoder> bound) {
                            last(bound);
                            bind(bound, partials, 7);
                          });
          } else {
            encode(encoder, pressure_smooth, level.data.site_count, last);
          }
        },
        [&](std::size_t index) {
          const auto& level = levels[index];
          encode(encoder, pressure_restrict, level.coarse_count,
                 [&](id<MTLComputeCommandEncoder> bound) {
                   bind(bound, sought(index), 0);
                   bind(bound, correction(index), 1);
                   [bound setBuffer:level.diagonal offset:0 atIndex:2];
                   [bound setBuffer:level.lower offset:0 atIndex:3];
                   [bound setBuffer:level.upper offset:0 atIndex:4];
                   [bound setBuffer:levels[index + 1].sought offset:0 atIndex:5];
                   [bound setBytes:&level.data length:sizeof(level.data) atIndex:6];
                 });
        },
        [&](std::size_t index) { waiting[index] = 1; },
        [&](std::size_t index) {
          const auto& level = levels[index];
          encode(encoder, pressure_dense_solve, level.data.site_count,
                 [&](id<MTLComputeCommandEncoder> bound) {
                   bind(bound, sought(index), 0);
                   [bound setBuffer:level.inverse offset:0 atIndex:1];
                   bind(bound, correction(index), 2);
                   [bound setBytes:&level.data.site_count
                            length:sizeof(level.data.site_count)
                           atIndex:3];
                 });
        });
    if (levels.size() == 1) {
      encode_dot_partials(encoder, residual, preconditioned, finest_count, partials);
    }
    return block_count_of(finest_count);
  }

  // Encodes a whole conjugate-gradient solve: its start and as many
  // iterations as its budget. The step lengths and direction weights are
  // computed on the device, and an iteration after the solve has reached its
  // tolerance changes nothing, so the host need not wait between iterations.
  // `apply(direction, transformed)` encodes the operator and leaves the block
  // partials of the dot of the two in the system's partials.
  // `precondition(residual, preconditioned)` encodes what stands in for the
  // operator's inverse, leaves the block partials of the dot of those two in
  // the system's second partials, and returns how many blocks they are. Each
  // kernel that passes over a vector leaves the partials of the dot product
  // the solve needs next, so an iteration passes over its vectors three
  // times besides its preconditioner.
  template <typename Apply, typename Precondition>
  void encode_solve(id<MTLComputeCommandEncoder> encoder, const Prepared& system,
                    const View& right_hand_side, const View& solution, const Solve& solve,
                    float tolerance, Apply&& apply, Precondition&& precondition) const {
    const auto count = solve.count;
    const auto blocks = block_count_of(count);
    const auto turn = [&] {
      encode(encoder, pcg_turn, count, [&](id<MTLComputeCommandEncoder> bound) {
        [bound setBuffer:solve.preconditioned offset:0 atIndex:0];
        [bound setBuffer:solve.direction offset:0 atIndex:1];
        [bound setBuffer:solve.scalars offset:0 atIndex:2];
        [bound setBuffer:solve.counters offset:0 atIndex:3];
        [bound setBytes:&count length:sizeof(count) atIndex:4];
      });
    };
    encode_blocks(encoder, pcg_initialize, count, [&](id<MTLComputeCommandEncoder> bound) {
      bind(bound, right_hand_side, 0);
      bind(bound, solution, 1);
      [bound setBuffer:solve.residual offset:0 atIndex:2];
      [bound setBuffer:system.partials offset:0 atIndex:3];
      [bound setBytes:&count length:sizeof(count) atIndex:4];
    });
    const std::uint32_t first_weighed = precondition(solve.residual, solve.preconditioned);
    const auto tolerance_squared = tolerance * tolerance;
    encode_group(encoder, pcg_begin, [&](id<MTLComputeCommandEncoder> bound) {
      [bound setBuffer:solve.scalars offset:0 atIndex:0];
      [bound setBuffer:solve.counters offset:0 atIndex:1];
      [bound setBytes:&tolerance_squared length:sizeof(tolerance_squared) atIndex:2];
      [bound setBuffer:system.partials offset:0 atIndex:3];
      [bound setBuffer:system.weighed offset:0 atIndex:4];
      [bound setBytes:&blocks length:sizeof(blocks) atIndex:5];
      [bound setBytes:&first_weighed length:sizeof(first_weighed) atIndex:6];
    });
    turn();
    for (std::uint32_t iteration = 0; iteration < solve.budget; ++iteration) {
      apply(solve.direction, solve.transformed);
      encode_group(encoder, pcg_step_length, [&](id<MTLComputeCommandEncoder> bound) {
        [bound setBuffer:solve.scalars offset:0 atIndex:0];
        [bound setBuffer:solve.counters offset:0 atIndex:1];
        [bound setBuffer:system.partials offset:0 atIndex:2];
        [bound setBytes:&blocks length:sizeof(blocks) atIndex:3];
      });
      encode_blocks(encoder, pcg_step, count, [&](id<MTLComputeCommandEncoder> bound) {
        bind(bound, solution, 0);
        [bound setBuffer:solve.residual offset:0 atIndex:1];
        [bound setBuffer:solve.direction offset:0 atIndex:2];
        [bound setBuffer:solve.transformed offset:0 atIndex:3];
        [bound setBuffer:solve.scalars offset:0 atIndex:4];
        [bound setBytes:&count length:sizeof(count) atIndex:5];
        [bound setBuffer:system.partials offset:0 atIndex:6];
      });
      const std::uint32_t weighed = precondition(solve.residual, solve.preconditioned);
      encode_group(encoder, pcg_step_weight, [&](id<MTLComputeCommandEncoder> bound) {
        [bound setBuffer:solve.scalars offset:0 atIndex:0];
        [bound setBuffer:solve.counters offset:0 atIndex:1];
        [bound setBuffer:system.partials offset:0 atIndex:2];
        [bound setBuffer:system.weighed offset:0 atIndex:3];
        [bound setBytes:&blocks length:sizeof(blocks) atIndex:4];
        [bound setBytes:&weighed length:sizeof(weighed) atIndex:5];
      });
      turn();
    }
  }

  // Reads how a solve went once its command has run, and sets the
  // iterations its next run encodes: a little more than it took, or twice as
  // many if it did not reach its tolerance. A preconditioner may stop short;
  // the outer iteration allows for one that varies.
  std::uint32_t settle(Solve& solve, std::uint32_t limit, const char* label) const {
    const auto* counters = static_cast<const std::uint32_t*>(solve.counters.contents);
    const auto iterations = counters[shared_iterations];
    static constexpr std::array<const char*, 6> failures{
        "",
        "encountered non-positive curvature",
        "produced a non-finite step",
        "produced a non-finite residual",
        "encountered a preconditioner breakdown",
        "produced a non-finite direction",
    };
    const auto failure = counters[shared_failure];
    if (failure != 0) {
      throw std::runtime_error(std::string(label) + " conjugate gradient " +
                               failures[std::min<std::uint32_t>(failure, 5)]);
    }
    if (counters[shared_converged] != 0) {
      solve.budget = iterations + std::max<std::uint32_t>(2, iterations / 4);
    } else {
      solve.budget = solve.budget > limit / 2 ? limit : 2 * solve.budget;
    }
    solve.budget = std::clamp<std::uint32_t>(solve.budget, 2, limit);
    return iterations;
  }

  // Encodes the pressure operator of the commutator, L = -D M^-1 G over the
  // sites an open face holds, as the finest level's stencil, with the block
  // partials of the dot of what it is given with what it makes.
  void encode_pressure_operator(id<MTLComputeCommandEncoder> encoder, const Prepared& system,
                                id<MTLBuffer> input, id<MTLBuffer> output) const {
    const auto& level = system.levels.front();
    encode_blocks(encoder, pressure_operator_dot, level.data.site_count,
                  [&](id<MTLComputeCommandEncoder> bound) {
                    [bound setBuffer:input offset:0 atIndex:0];
                    [bound setBuffer:output offset:0 atIndex:1];
                    [bound setBuffer:level.diagonal offset:0 atIndex:2];
                    [bound setBuffer:level.lower offset:0 atIndex:3];
                    [bound setBuffer:level.upper offset:0 atIndex:4];
                    [bound setBytes:&level.data length:sizeof(level.data) atIndex:5];
                    [bound setBuffer:system.partials offset:0 atIndex:6];
                  });
  }

  // Encodes the block preconditioner from one block vector into another. The
  // pressure answers the least-squares commutator, and the velocity then
  // answers that pressure, which makes the preconditioner block triangular.
  void encode_precondition(id<MTLComputeCommandEncoder> encoder, const Prepared& system,
                           id<MTLBuffer> input, id<MTLBuffer> output, float tolerance) const {
    const auto faces = system.grid.total_face_count;
    const auto sites = system.grid.site_count;
    const NSUInteger pressure_offset = static_cast<NSUInteger>(faces) * sizeof(float);
    const View input_pressure{input, pressure_offset};
    const View output_pressure{output, pressure_offset};
    const auto solve_pressure = [&](id<MTLBuffer> right_hand_side, id<MTLBuffer> solution,
                                    const Solve& solve) {
      encode_solve(
          encoder, system, {right_hand_side}, {solution}, solve, tolerance,
          [&](id<MTLBuffer> x, id<MTLBuffer> y) {
            encode_pressure_operator(encoder, system, x, y);
          },
          [&](id<MTLBuffer> residual, id<MTLBuffer> preconditioned) {
            return encode_cycle(encoder, system.levels, {residual}, {preconditioned},
                                {system.weighed});
          });
    };
    encode_divide(encoder, input_pressure, system.held, {system.sought}, sites);
    solve_pressure(system.sought, system.first, system.pressure_first);
    encode_gradient(encoder, system, {system.first}, {system.gradient});
    encode_divide(encoder, {system.gradient}, system.face_diagonal, {system.scaled}, faces);
    encode_momentum(encoder, system, {system.scaled}, {system.gradient});
    encode_divide(encoder, {system.gradient}, system.face_diagonal, {system.scaled}, faces);
    encode_divergence(encoder, system, {system.scaled}, {system.second});
    encode_divide(encoder, {system.second}, system.held, {system.sought}, sites);
    solve_pressure(system.sought, system.second, system.pressure_second);
    encode_divide(encoder, input_pressure, system.free_diagonal, output_pressure, sites);
    encode_combine(encoder, {system.second}, output_pressure, -1.0F / system.continuity_scale,
                   -1.0F / system.continuity_scale, sites);
    encode_gradient(encoder, system, output_pressure, {system.gradient});
    encode(encoder, vector_subtract, faces, [&](id<MTLComputeCommandEncoder> bound) {
      [bound setBuffer:input offset:0 atIndex:0];
      [bound setBuffer:system.gradient offset:0 atIndex:1];
      [bound setBuffer:system.scaled offset:0 atIndex:2];
      [bound setBytes:&faces length:sizeof(faces) atIndex:3];
    });
    const auto& momentum_solve = system.momentum;
    encode_solve(
        encoder, system, {system.scaled}, {output}, momentum_solve, tolerance,
        [&](id<MTLBuffer> x, id<MTLBuffer> y) {
          encode_blocks(encoder, momentum_dot, faces, [&](id<MTLComputeCommandEncoder> bound) {
            [bound setBuffer:x offset:0 atIndex:0];
            [bound setBuffer:system.active offset:0 atIndex:1];
            [bound setBuffer:system.exists offset:0 atIndex:2];
            [bound setBuffer:system.face_drag offset:0 atIndex:3];
            [bound setBuffer:y offset:0 atIndex:4];
            [bound setBytes:&system.grid length:sizeof(system.grid) atIndex:5];
            [bound setBuffer:system.partials offset:0 atIndex:6];
          });
        },
        [&](id<MTLBuffer> residual, id<MTLBuffer> preconditioned) {
          // One cycle for each velocity component, over its own faces. Each
          // leaves its blocks after those of the component before.
          const std::array<std::uint32_t, 3> offsets{
              system.grid.face_offsets.x, system.grid.face_offsets.y, system.grid.face_offsets.z};
          std::uint32_t blocks = 0;
          for (std::size_t component = 0; component < 3; ++component) {
            const NSUInteger offset = static_cast<NSUInteger>(offsets[component]) * sizeof(float);
            blocks +=
                encode_cycle(encoder, system.momentum_levels[component], {residual, offset},
                             {preconditioned, offset}, {system.weighed, blocks * sizeof(float)});
          }
          return blocks;
        });
  }

  // Encodes output = K input for the block system: the momentum operator and
  // the pressure gradient over the faces, and the scaled divergence over the
  // sites.
  void encode_block_operator(id<MTLComputeCommandEncoder> encoder, const Prepared& system,
                             id<MTLBuffer> input, id<MTLBuffer> output) const {
    encode(encoder, block_operator, system.total, [&](id<MTLComputeCommandEncoder> bound) {
      [bound setBuffer:input offset:0 atIndex:0];
      [bound setBuffer:system.active offset:0 atIndex:1];
      [bound setBuffer:system.exists offset:0 atIndex:2];
      [bound setBuffer:system.face_drag offset:0 atIndex:3];
      [bound setBuffer:system.fluid offset:0 atIndex:4];
      [bound setBuffer:output offset:0 atIndex:5];
      [bound setBytes:&system.grid length:sizeof(system.grid) atIndex:6];
      [bound setBytes:&system.continuity_scale length:sizeof(system.continuity_scale) atIndex:7];
      [bound setBuffer:system.flux_weight offset:0 atIndex:8];
    });
  }

  // div(u u) at every face of a system that carries flow.
  std::vector<float> convect(const detail::ResolvedFlowSystem& system,
                             std::span<const float> velocity) const {
    auto& held = prepare(system);
    const auto faces = held.grid.total_face_count;
    std::memcpy(held.scaled.contents, velocity.data(), velocity.size_bytes());
    dispatch(convection, faces, "Metal resolved-flow convection failed",
             [&](id<MTLComputeCommandEncoder> encoder) {
               [encoder setBuffer:held.scaled offset:0 atIndex:0];
               [encoder setBuffer:held.active offset:0 atIndex:1];
               [encoder setBuffer:held.exists offset:0 atIndex:2];
               [encoder setBuffer:held.gradient offset:0 atIndex:3];
               [encoder setBytes:&held.grid length:sizeof(held.grid) atIndex:4];
             });
    const auto* values = static_cast<const float*>(held.gradient.contents);
    return {values, values + faces};
  }

  // Solves one resolved block system and returns its velocity on every face
  // and its pressure at every site. A block vector is one buffer, the faces
  // and then the sites. Each step of the outer iteration is one command: the
  // preconditioner with its three inner solves, the operator, and the
  // projections of what it makes on the vectors before, all chained on the
  // device. The refinement that calls this measures the solution's residual
  // and divergence, so the result carries only what the solve alone knows.
  detail::ResolvedSystemSolve solve_resolved_system(
      const detail::ResolvedFlowSystem& system,
      const detail::ResolvedSolveControls& parameters) const {
    auto& held = prepare(system);
    const auto faces = held.grid.total_face_count;
    const auto sites = held.grid.site_count;
    const auto total = held.total;
    auto* pool = &held.pool;
    struct Block {
      id<MTLBuffer> buffer;
    };
    using Vector = std::shared_ptr<Block>;
    detail::FlexibleKrylovOperations<Vector> ops;
    ops.make_zero = [&]() -> Vector {
      id<MTLBuffer> buffer = nil;
      if (pool->empty()) {
        buffer = float_buffer(total, "Krylov vector");
      } else {
        buffer = pool->back();
        pool->pop_back();
      }
      std::memset(buffer.contents, 0, static_cast<std::size_t>(total) * sizeof(float));
      // A vector returns to the pool when the solve lets go of it.
      return Vector(new Block{buffer}, [pool](Block* block) {
        pool->push_back(block->buffer);
        delete block;
      });
    };
    ops.copy = [&](const Vector& source, Vector& target) {
      combine(source->buffer, target->buffer, 1, 0, total);
    };
    ops.axpy = [&](Vector& target, double alpha, const Vector& source) {
      combine(source->buffer, target->buffer, static_cast<float>(alpha), 1, total);
    };
    ops.dot = [&](const Vector& a, const Vector& b) {
      return dot(a->buffer, b->buffer, total, held.partials);
    };
    ops.apply = [&](const Vector& input, Vector& output) {
      run_command("Metal resolved-flow operator failed", [&](id<MTLComputeCommandEncoder> encoder) {
        encode_block_operator(encoder, held, input->buffer, output->buffer);
      });
    };
    std::uint64_t inner_iterations = 0;
    const auto settle_all = [&] {
      inner_iterations +=
          settle(held.pressure_first, parameters.max_inner_iterations, "Metal pressure");
      inner_iterations +=
          settle(held.pressure_second, parameters.max_inner_iterations, "Metal pressure");
      inner_iterations += settle(held.momentum, parameters.max_inner_iterations, "Metal momentum");
    };
    ops.precondition = [&](const Vector& input, Vector& output) {
      run_command("Metal resolved-flow preconditioner failed",
                  [&](id<MTLComputeCommandEncoder> encoder) {
                    encode_precondition(encoder, held, input->buffer, output->buffer,
                                        parameters.inner_relative_tolerance);
                  });
      settle_all();
    };
    ops.arnoldi = [&](const std::vector<Vector>& basis, Vector& direction, Vector& next) {
      if (basis.size() > projection_stride) {
        throw std::logic_error("a Krylov basis outgrew the Metal projections");
      }
      const auto count = static_cast<std::uint32_t>(basis.size());
      run_command(
          "Metal resolved-flow Arnoldi step failed", [&](id<MTLComputeCommandEncoder> encoder) {
            encode_precondition(encoder, held, basis.back()->buffer, direction->buffer,
                                parameters.inner_relative_tolerance);
            encode_block_operator(encoder, held, direction->buffer, held.work);
            // Twice-modified Gram-Schmidt limits loss of orthogonality
            // in binary32. Taking out one projection and reducing the next
            // are one pass over the remainder; the last reduces its norm.
            const auto steps = 2 * count;
            const auto place_of = [&](std::uint32_t step) {
              return ((step / count) * projection_stride) + (step % count);
            };
            encode_dot_partials(encoder, {basis.front()->buffer}, {held.work}, total,
                                {held.partials});
            for (std::uint32_t step = 0; step < steps; ++step) {
              const auto place = place_of(step);
              encode_reduce(encoder, held, total, held.projections, place);
              const std::uint32_t self = step + 1 == steps ? 1 : 0;
              id<MTLBuffer> source = basis[step % count]->buffer;
              id<MTLBuffer> following = self != 0 ? held.work : basis[(step + 1) % count]->buffer;
              encode_blocks(encoder, vector_project_dot, total,
                            [&](id<MTLComputeCommandEncoder> bound) {
                              [bound setBuffer:source offset:0 atIndex:0];
                              [bound setBuffer:held.work offset:0 atIndex:1];
                              [bound setBuffer:following offset:0 atIndex:2];
                              [bound setBuffer:held.projections offset:0 atIndex:3];
                              [bound setBytes:&place length:sizeof(place) atIndex:4];
                              [bound setBytes:&total length:sizeof(total) atIndex:5];
                              [bound setBytes:&self length:sizeof(self) atIndex:6];
                              [bound setBuffer:held.partials offset:0 atIndex:7];
                            });
            }
            encode_reduce(encoder, held, total, held.projections, norm_place);
            encode(encoder, scalar_inverse_root, 1, [&](id<MTLComputeCommandEncoder> bound) {
              [bound setBuffer:held.projections offset:0 atIndex:0];
              [bound setBytes:&norm_place length:sizeof(norm_place) atIndex:1];
              [bound setBytes:&inverse_place length:sizeof(inverse_place) atIndex:2];
            });
            encode(encoder, vector_scale, total, [&](id<MTLComputeCommandEncoder> bound) {
              [bound setBuffer:held.work offset:0 atIndex:0];
              [bound setBuffer:next->buffer offset:0 atIndex:1];
              [bound setBuffer:held.projections offset:0 atIndex:2];
              [bound setBytes:&inverse_place length:sizeof(inverse_place) atIndex:3];
              [bound setBytes:&total length:sizeof(total) atIndex:4];
            });
          });
      settle_all();
      const auto* projections = static_cast<const float*>(held.projections.contents);
      std::vector<double> column(count + 1, 0.0);
      for (std::uint32_t index = 0; index < count; ++index) {
        column[index] = static_cast<double>(projections[index]) +
                        static_cast<double>(projections[projection_stride + index]);
      }
      column[count] = std::sqrt(std::max(0.0, static_cast<double>(projections[norm_place])));
      return column;
    };
    ops.residual = [&](const Vector& solution, const Vector& right, Vector& residual) {
      const auto block_count = (total + reduction_width - 1) / reduction_width;
      run_command("Metal resolved-flow residual failed", [&](id<MTLComputeCommandEncoder> encoder) {
        encode_block_operator(encoder, held, solution->buffer, held.work);
        encode(encoder, vector_subtract, total, [&](id<MTLComputeCommandEncoder> bound) {
          [bound setBuffer:right->buffer offset:0 atIndex:0];
          [bound setBuffer:held.work offset:0 atIndex:1];
          [bound setBuffer:residual->buffer offset:0 atIndex:2];
          [bound setBytes:&total length:sizeof(total) atIndex:3];
        });
        [encoder setComputePipelineState:dot_partial];
        [encoder setBuffer:residual->buffer offset:0 atIndex:0];
        [encoder setBuffer:residual->buffer offset:0 atIndex:1];
        [encoder setBuffer:held.partials offset:0 atIndex:2];
        [encoder setBytes:&total length:sizeof(total) atIndex:3];
        [encoder dispatchThreadgroups:MTLSizeMake(block_count, 1, 1)
                threadsPerThreadgroup:MTLSizeMake(reduction_width, 1, 1)];
      });
      // The norm that judges convergence is summed in binary64.
      const auto* partials = static_cast<const float*>(held.partials.contents);
      double sum = 0.0;
      for (std::uint32_t block = 0; block < block_count; ++block) {
        sum += partials[block];
      }
      return sum;
    };
    ops.advance = [&](Vector& solution, const std::vector<double>& weights,
                      const std::vector<Vector>& directions) {
      run_command("Metal resolved-flow update failed", [&](id<MTLComputeCommandEncoder> encoder) {
        for (std::size_t index = 0; index < weights.size(); ++index) {
          encode_combine(encoder, {directions[index]->buffer}, {solution->buffer},
                         static_cast<float>(weights[index]), 1, total);
        }
      });
    };
    auto rhs = ops.make_zero();
    auto* right_hand_side = static_cast<float*>(rhs->buffer.contents);
    std::memcpy(right_hand_side, system.force().data(), faces * sizeof(float));
    if (!system.continuity().empty()) {
      std::memcpy(right_hand_side + faces, system.continuity().data(), sites * sizeof(float));
    }
    const auto solution = detail::flexible_gmres(ops, rhs, parameters.relative_tolerance,
                                                 parameters.max_outer_iterations);
    const auto* values = static_cast<const float*>(solution.solution->buffer.contents);
    return {
        .velocity = {values, values + faces},
        .pressure = {values + faces, values + faces + sites},
        .outer_iterations = solution.iterations,
        .inner_iterations = inner_iterations,
        .relative_residual = static_cast<float>(solution.relative_residual),
        .momentum_relative_residual = 0.0F,
        .divergence_rms = 0.0,
    };
  }

  mutable std::optional<Prepared> prepared;
  id<MTLDevice> device;
  id<MTLCommandQueue> queue;
  id<MTLComputePipelineState> depth_operator;
  id<MTLComputePipelineState> depth_velocity;
  id<MTLComputePipelineState> depth_initialize;
  id<MTLComputePipelineState> depth_update;
  id<MTLComputePipelineState> depth_precondition;
  id<MTLComputePipelineState> depth_direction;
  id<MTLComputePipelineState> depth_dot;
  id<MTLComputePipelineState> depth_sum;
  id<MTLComputePipelineState> depth_fold;
  id<MTLComputePipelineState> depth_step_length;
  id<MTLComputePipelineState> depth_step_weight;
  id<MTLComputePipelineState> depth_solve;
  id<MTLComputePipelineState> momentum;
  id<MTLComputePipelineState> gradient;
  id<MTLComputePipelineState> divergence;
  id<MTLComputePipelineState> wall_shear;
  id<MTLComputePipelineState> convection;
  id<MTLComputePipelineState> pcg_initialize;
  id<MTLComputePipelineState> pcg_precondition;
  id<MTLComputePipelineState> vector_subtract;
  id<MTLComputePipelineState> pressure_smooth;
  id<MTLComputePipelineState> pressure_smooth_pair;
  id<MTLComputePipelineState> pressure_smooth_dot;
  id<MTLComputePipelineState> pressure_restrict;
  id<MTLComputePipelineState> pressure_prolong_smooth;
  id<MTLComputePipelineState> pressure_operator_dot;
  id<MTLComputePipelineState> pressure_dense_solve;
  id<MTLComputePipelineState> partial_reduce;
  id<MTLComputePipelineState> momentum_dot;
  id<MTLComputePipelineState> block_operator;
  id<MTLComputePipelineState> pcg_begin;
  id<MTLComputePipelineState> pcg_step_length;
  id<MTLComputePipelineState> pcg_step;
  id<MTLComputePipelineState> pcg_step_weight;
  id<MTLComputePipelineState> pcg_turn;
  id<MTLComputePipelineState> vector_project_dot;
  id<MTLComputePipelineState> scalar_inverse_root;
  id<MTLComputePipelineState> vector_scale;
  // Where the device's conjugate-gradient kernels keep a solve's scalars and
  // counters.
  static constexpr std::uint32_t shared_rho = 0;
  static constexpr std::uint32_t shared_curvature = 1;
  static constexpr std::uint32_t shared_residual_squared = 2;
  static constexpr std::uint32_t shared_next_rho = 3;
  static constexpr std::uint32_t shared_iterations = 0;
  static constexpr std::uint32_t shared_converged = 2;
  static constexpr std::uint32_t shared_failure = 3;
  id<MTLComputePipelineState> vector_combine;
  id<MTLComputePipelineState> dot_partial;
  static constexpr std::uint32_t reduction_width = shared::flow_reduction_width;
  // Iterations of the depth-averaged solve encoded into one command.
  static constexpr std::uint32_t depth_batch = 64;
  // Block partials one thread adds when a dot product is folded.
  static constexpr std::uint32_t depth_fold_width = 64;
  static constexpr std::uint32_t depth_group_sites = 1U << 16;
};

FlowSolver::FlowSolver(std::uint32_t device_index) : impl_(std::make_unique<Impl>(device_index)) {
}

FlowSolver::~FlowSolver() = default;

DepthAveragedFlowResult FlowSolver::solve_depth_averaged(
    const SignalGridSpec& spec, std::span<const float> mobility,
    const DepthAveragedFlowParameters& parameters) {
  return detail::solve_shallow_axis_flow(
      spec, mobility, parameters,
      [&](const detail::DepthAveragedFlowSystem& system, DepthAveragedFlowReport& report) {
        PcgReport solve;
        auto solved = impl_->solve_depth_system(system, parameters.relative_tolerance,
                                                parameters.max_iterations, solve);
        report.iterations += solve.iterations;
        report.relative_residual = std::max(report.relative_residual, solve.relative_residual);
        return solved;
      });
}

DepthAveragedPortFlowResult FlowSolver::solve_depth_averaged_ports(
    const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> mobility,
    const DepthAveragedPortFlowParameters& parameters) {
  parameters.validate();
  const detail::ShallowPortFlow flow(spec, ports, mobility, parameters.cells);
  DepthAveragedPortFlowReport report;
  const auto solution = flow.solve(
      parameters.viscosity,
      [&](const detail::DepthAveragedFlowSystem& system) {
        PcgReport solve;
        auto solved = impl_->solve_depth_system(system, parameters.relative_tolerance,
                                                parameters.max_iterations, solve);
        report.iterations += solve.iterations;
        report.relative_residual = std::max(report.relative_residual, solve.relative_residual);
        return solved;
      },
      parameters.keep_basis);
  report.solves = solution.solves;
  report.max_speed = solution.max_speed;
  return {
      .field =
          detail::make_velocity_field(spec, flow.reduction().original_layout(), solution.velocity),
      .pressure = solution.pressure,
      .report = report,
      .ports = solution.ports,
      .basis = solution.basis,
  };
}

ResolvedFlowResult FlowSolver::solve_resolved(const SignalGridSpec& spec,
                                              std::span<const float> drag,
                                              const ResolvedFlowParameters& parameters) {
  return detail::solve_resolved_axis_flow(
      spec, drag, parameters,
      [&](const detail::ResolvedFlowSystem& system, const detail::ResolvedSolveControls& controls) {
        return impl_->solve_resolved_system(system, controls);
      });
}

ResolvedPortFlowResult FlowSolver::solve_resolved_ports(
    const SignalGridSpec& spec, std::span<const FlowPort> ports, std::span<const float> drag,
    const ResolvedPortFlowParameters& parameters) {
  return detail::solve_resolved_port_flow(
      spec, ports, drag, parameters,
      [&](const detail::ResolvedFlowSystem& system, const detail::ResolvedSolveControls& controls) {
        return impl_->solve_resolved_system(system, controls);
      });
}

InertialFlowResult FlowSolver::advance_inertial(const SignalGridSpec& spec,
                                                std::span<const FlowPort> ports,
                                                std::span<const float> drag, const FlowState& state,
                                                const InertialFlowParameters& parameters) {
  return detail::advance_inertial_port_flow(
      spec, ports, drag, state, parameters,
      [&](const detail::ResolvedFlowSystem& system, const detail::ResolvedSolveControls& controls) {
        return impl_->solve_resolved_system(system, controls);
      },
      [&](const detail::ResolvedFlowSystem& system, std::span<const float> velocity) {
        return impl_->convect(system, velocity);
      });
}

std::vector<float> FlowSolver::wall_shear_stress(const SignalGridSpec& spec, float viscosity) {
  spec.validate();
  if (!std::isfinite(viscosity) || viscosity <= 0.0F) {
    throw std::invalid_argument("flow viscosity must be finite and positive");
  }
  if (!spec.velocity_field.has_value()) {
    throw std::invalid_argument("wall shear stress needs a velocity field");
  }
  const detail::FlowGridLayout layout(spec);
  const auto grid = make_grid_parameters(layout);
  const auto inputs = detail::wall_shear_inputs(spec, layout);
  std::vector<std::uint8_t> fluid(layout.site_count());
  for (std::size_t site = 0; site < fluid.size(); ++site) {
    fluid[site] = spec.solid_site(site) ? 0 : 1;
  }
  const auto periodic = [](const GridBoundary& boundary) {
    return boundary.kind == GridBoundaryKind::periodic ? 1U : 0U;
  };
  const device::WallShearData data{.periodic_x = periodic(spec.x_lower),
                                   .periodic_y = periodic(spec.y_lower),
                                   .periodic_z = periodic(spec.z_lower),
                                   .viscosity = viscosity};
  const auto velocity_buffer = impl_->upload<float>(inputs.velocity, "wall shear velocity");
  const auto reach_buffer = impl_->upload<float>(inputs.reach, "wall shear reach");
  const auto fluid_buffer = impl_->upload<std::uint8_t>(fluid, "wall shear fluid mask");
  const auto shear_buffer = impl_->float_buffer(grid.site_count, "wall shear");
  impl_->dispatch(impl_->wall_shear, grid.site_count, "Metal wall shear stress failed",
                  [&](id<MTLComputeCommandEncoder> encoder) {
                    [encoder setBuffer:velocity_buffer offset:0 atIndex:0];
                    [encoder setBuffer:fluid_buffer offset:0 atIndex:1];
                    [encoder setBuffer:shear_buffer offset:0 atIndex:2];
                    [encoder setBytes:&grid length:sizeof(grid) atIndex:3];
                    [encoder setBytes:&data length:sizeof(data) atIndex:4];
                    [encoder setBuffer:reach_buffer offset:0 atIndex:5];
                  });
  const auto* values = static_cast<const float*>(shear_buffer.contents);
  return {values, values + grid.site_count};
}

// Each flow kernel Metal computes, by its name across the engine. A kernel
// joins this table with its contract in a Contract module under
// lean/MicroSimulator/Flow/Kernels/.
detail::ProbeOutputs FlowSolver::probe(const detail::KernelProbe& probe) {
  probe.spec.validate();
  const detail::FlowGridLayout layout(probe.spec);
  const auto grid = make_grid_parameters(layout);
  const auto faces = grid.total_face_count;
  if (probe.kernel == "resolved_flow_momentum") {
    const auto input = impl_->upload<float>(probe.floats("input"), "probe input");
    const auto active = impl_->upload<std::uint8_t>(probe.mask("active"), "probe active mask");
    const auto exists = impl_->upload<std::uint8_t>(probe.mask("exists"), "probe face mask");
    const auto drag = impl_->upload<float>(probe.floats("face_drag"), "probe face drag");
    const auto output = impl_->float_buffer(faces, "probe output");
    impl_->dispatch(impl_->momentum, faces, "Metal resolved momentum probe failed",
                    [&](id<MTLComputeCommandEncoder> encoder) {
                      [encoder setBuffer:input offset:0 atIndex:0];
                      [encoder setBuffer:active offset:0 atIndex:1];
                      [encoder setBuffer:exists offset:0 atIndex:2];
                      [encoder setBuffer:drag offset:0 atIndex:3];
                      [encoder setBuffer:output offset:0 atIndex:4];
                      [encoder setBytes:&grid length:sizeof(grid) atIndex:5];
                    });
    const auto* values = static_cast<const float*>(output.contents);
    return {{"output", std::vector<double>(values, values + faces)}};
  }
  if (probe.kernel == "resolved_flow_gradient") {
    const auto pressure = impl_->upload<float>(probe.floats("pressure"), "probe pressure");
    const auto fluid = impl_->upload<std::uint8_t>(probe.mask("fluid"), "probe fluid mask");
    const auto active = impl_->upload<std::uint8_t>(probe.mask("active"), "probe active mask");
    const auto gradient = impl_->float_buffer(faces, "probe gradient");
    impl_->dispatch(impl_->gradient, faces, "Metal resolved gradient probe failed",
                    [&](id<MTLComputeCommandEncoder> encoder) {
                      [encoder setBuffer:pressure offset:0 atIndex:0];
                      [encoder setBuffer:fluid offset:0 atIndex:1];
                      [encoder setBuffer:active offset:0 atIndex:2];
                      [encoder setBuffer:gradient offset:0 atIndex:3];
                      [encoder setBytes:&grid length:sizeof(grid) atIndex:4];
                    });
    const auto* values = static_cast<const float*>(gradient.contents);
    return {{"gradient", std::vector<double>(values, values + faces)}};
  }
  if (probe.kernel == "resolved_flow_divergence") {
    const auto sites = grid.site_count;
    const auto velocity = impl_->upload<float>(probe.floats("velocity"), "probe velocity");
    const auto fluid = impl_->upload<std::uint8_t>(probe.mask("fluid"), "probe fluid mask");
    const auto weight = impl_->upload<float>(probe.floats("weight"), "probe face weight");
    const auto divergence = impl_->float_buffer(sites, "probe divergence");
    impl_->dispatch(impl_->divergence, sites, "Metal resolved divergence probe failed",
                    [&](id<MTLComputeCommandEncoder> encoder) {
                      [encoder setBuffer:velocity offset:0 atIndex:0];
                      [encoder setBuffer:fluid offset:0 atIndex:1];
                      [encoder setBuffer:divergence offset:0 atIndex:2];
                      [encoder setBytes:&grid length:sizeof(grid) atIndex:3];
                      [encoder setBuffer:weight offset:0 atIndex:4];
                    });
    const auto* values = static_cast<const float*>(divergence.contents);
    return {{"divergence", std::vector<double>(values, values + sites)}};
  }
  if (probe.kernel == "resolved_flow_convection") {
    const auto velocity = impl_->upload<float>(probe.floats("velocity"), "probe velocity");
    const auto active = impl_->upload<std::uint8_t>(probe.mask("active"), "probe active mask");
    const auto exists = impl_->upload<std::uint8_t>(probe.mask("exists"), "probe face mask");
    const auto output = impl_->float_buffer(faces, "probe output");
    impl_->dispatch(impl_->convection, faces, "Metal resolved convection probe failed",
                    [&](id<MTLComputeCommandEncoder> encoder) {
                      [encoder setBuffer:velocity offset:0 atIndex:0];
                      [encoder setBuffer:active offset:0 atIndex:1];
                      [encoder setBuffer:exists offset:0 atIndex:2];
                      [encoder setBuffer:output offset:0 atIndex:3];
                      [encoder setBytes:&grid length:sizeof(grid) atIndex:4];
                    });
    const auto* values = static_cast<const float*>(output.contents);
    return {{"output", std::vector<double>(values, values + faces)}};
  }
  if (probe.kernel == "resolved_flow_wall_shear") {
    const auto flag = [&](const char* name) { return probe.scalar(name) != 0.0F ? 1U : 0U; };
    const device::WallShearData data{.periodic_x = flag("periodic_x"),
                                     .periodic_y = flag("periodic_y"),
                                     .periodic_z = flag("periodic_z"),
                                     .viscosity = probe.scalar("viscosity")};
    const auto velocity = impl_->upload<float>(probe.floats("velocity"), "probe velocity");
    const auto fluid = impl_->upload<std::uint8_t>(probe.mask("fluid"), "probe fluid mask");
    const auto reach = impl_->upload<float>(probe.floats("reach"), "probe reach");
    const auto shear = impl_->float_buffer(grid.site_count, "probe shear");
    impl_->dispatch(impl_->wall_shear, grid.site_count, "Metal wall shear probe failed",
                    [&](id<MTLComputeCommandEncoder> encoder) {
                      [encoder setBuffer:velocity offset:0 atIndex:0];
                      [encoder setBuffer:fluid offset:0 atIndex:1];
                      [encoder setBuffer:shear offset:0 atIndex:2];
                      [encoder setBytes:&grid length:sizeof(grid) atIndex:3];
                      [encoder setBytes:&data length:sizeof(data) atIndex:4];
                      [encoder setBuffer:reach offset:0 atIndex:5];
                    });
    const auto* values = static_cast<const float*>(shear.contents);
    return {{"shear", std::vector<double>(values, values + grid.site_count)}};
  }
  if (probe.kernel == "resolved_flow_block_operator") {
    const auto total = faces + grid.site_count;
    const auto input = impl_->upload<float>(probe.floats("input"), "probe input");
    const auto active = impl_->upload<std::uint8_t>(probe.mask("active"), "probe active mask");
    const auto exists = impl_->upload<std::uint8_t>(probe.mask("exists"), "probe face mask");
    const auto drag = impl_->upload<float>(probe.floats("face_drag"), "probe face drag");
    const auto fluid = impl_->upload<std::uint8_t>(probe.mask("fluid"), "probe fluid mask");
    const auto weight = impl_->upload<float>(probe.floats("weight"), "probe face weight");
    const auto continuity_scale = probe.scalar("continuity_scale");
    const auto output = impl_->float_buffer(total, "probe output");
    impl_->dispatch(impl_->block_operator, total, "Metal resolved block operator probe failed",
                    [&](id<MTLComputeCommandEncoder> encoder) {
                      [encoder setBuffer:input offset:0 atIndex:0];
                      [encoder setBuffer:active offset:0 atIndex:1];
                      [encoder setBuffer:exists offset:0 atIndex:2];
                      [encoder setBuffer:drag offset:0 atIndex:3];
                      [encoder setBuffer:fluid offset:0 atIndex:4];
                      [encoder setBuffer:output offset:0 atIndex:5];
                      [encoder setBytes:&grid length:sizeof(grid) atIndex:6];
                      [encoder setBytes:&continuity_scale
                                 length:sizeof(continuity_scale)
                                atIndex:7];
                      [encoder setBuffer:weight offset:0 atIndex:8];
                    });
    const auto* values = static_cast<const float*>(output.contents);
    return {{"output", std::vector<double>(values, values + total)}};
  }
  if (probe.kernel == "resolved_flow_solve") {
    return detail::probe_resolved_solve(probe, [&](const detail::ResolvedFlowSystem& system,
                                                   const detail::ResolvedSolveControls& controls) {
      return impl_->solve_resolved_system(system, controls);
    });
  }
  if (probe.kernel == "pressure_operator_dot") {
    // The finest level of a pressure hierarchy over the grid, and the block
    // partials of the dot added as a solve's step length adds them.
    const auto sites = grid.site_count;
    const auto& dimensions = layout.dimensions();
    const device::PressureLevelData level{
        .dimensions = {dimensions[0], dimensions[1], dimensions[2], 0},
        .halved = {0, 0, 0, 0},
        .shift = {0, 0, 0, 0},
        .coarse_dimensions = {1, 1, 1, 0},
        .site_count = sites,
        .weight = detail::pressure_smoothing_weight,
        .padding0 = 0,
        .padding1 = 0};
    const auto input = impl_->upload<float>(probe.floats("input"), "probe input");
    const auto diagonal = impl_->upload<float>(probe.floats("diagonal"), "probe diagonal");
    const auto lower = impl_->upload<float>(probe.floats("lower"), "probe lower weights");
    const auto upper = impl_->upload<float>(probe.floats("upper"), "probe upper weights");
    const auto output = impl_->float_buffer(sites, "probe output");
    const std::uint32_t blocks = Impl::block_count_of(sites);
    const std::uint32_t place = 0;
    const auto partials = impl_->float_buffer(blocks, "probe partials");
    const auto scalars = impl_->float_buffer(1, "probe dot");
    @autoreleasepool {
      id<MTLCommandBuffer> command = [impl_->queue commandBuffer];
      id<MTLComputeCommandEncoder> encoder = [command computeCommandEncoder];
      if (command == nil || encoder == nil) {
        throw std::runtime_error("Metal pressure operator probe failed to create a command");
      }
      Impl::encode_blocks(encoder, impl_->pressure_operator_dot, sites,
                          [&](id<MTLComputeCommandEncoder> bound) {
                            [bound setBuffer:input offset:0 atIndex:0];
                            [bound setBuffer:output offset:0 atIndex:1];
                            [bound setBuffer:diagonal offset:0 atIndex:2];
                            [bound setBuffer:lower offset:0 atIndex:3];
                            [bound setBuffer:upper offset:0 atIndex:4];
                            [bound setBytes:&level length:sizeof(level) atIndex:5];
                            [bound setBuffer:partials offset:0 atIndex:6];
                          });
      Impl::encode_group(encoder, impl_->partial_reduce, [&](id<MTLComputeCommandEncoder> bound) {
        [bound setBuffer:partials offset:0 atIndex:0];
        [bound setBuffer:scalars offset:0 atIndex:1];
        [bound setBytes:&blocks length:sizeof(blocks) atIndex:2];
        [bound setBytes:&place length:sizeof(place) atIndex:3];
      });
      [encoder endEncoding];
      wait_for_command(command, "Metal pressure operator probe failed");
    }
    const auto* values = static_cast<const float*>(output.contents);
    const auto dot = static_cast<const float*>(scalars.contents)[0];
    return {{"output", std::vector<double>(values, values + sites)},
            {"dot", {static_cast<double>(dot)}}};
  }
  if (probe.kernel == "depth_flow_operator") {
    // The vector is handed as pairs of binary32 words, each value exact in the
    // leading word.
    const auto& values = probe.input("input");
    std::vector<MetalFloatPair> pairs;
    pairs.reserve(values.size());
    for (const auto value : values) {
      pairs.push_back(split(value));
      if (static_cast<double>(pairs.back().high) != value) {
        throw std::invalid_argument("a depth operator probe input is not exact in binary32");
      }
    }
    const auto count = static_cast<std::uint32_t>(pairs.size());
    const auto scales = depth_flow_scales(grid.spacing);
    const auto input = impl_->upload<MetalFloatPair>(pairs, "probe input");
    const auto neighbors =
        impl_->upload<std::uint32_t>(probe.indices("neighbors"), "probe neighbors");
    const auto conductance = impl_->upload<float>(probe.floats("conductance"), "probe conductance");
    const auto boundary =
        impl_->upload<float>(probe.floats("boundary_conductance"), "probe boundary conductance");
    const auto output = impl_->pair_buffer(count, "probe output");
    impl_->dispatch(impl_->depth_operator, count, "Metal depth-averaged operator probe failed",
                    [&](id<MTLComputeCommandEncoder> encoder) {
                      [encoder setBuffer:input offset:0 atIndex:0];
                      [encoder setBuffer:neighbors offset:0 atIndex:1];
                      [encoder setBuffer:conductance offset:0 atIndex:2];
                      [encoder setBuffer:output offset:0 atIndex:3];
                      [encoder setBytes:&count length:sizeof(count) atIndex:4];
                      [encoder setBytes:&scales length:sizeof(scales) atIndex:5];
                      [encoder setBuffer:boundary offset:0 atIndex:6];
                    });
    // A pair is read as the binary64 sum of its words.
    const auto* computed = static_cast<const MetalFloatPair*>(output.contents);
    std::vector<double> result(count);
    for (std::uint32_t index = 0; index < count; ++index) {
      result[index] =
          static_cast<double>(computed[index].high) + static_cast<double>(computed[index].low);
    }
    return {{"output", result}};
  }
  if (probe.kernel == "depth_flow_scatter") {
    const auto active = pairs_of(probe.input("active"), "a depth scatter probe input");
    const auto sites = probe.indices("sites");
    if (sites.size() != active.size()) {
      throw std::invalid_argument("a depth scatter probe names the wrong number of sites");
    }
    // The solve scatters into a new buffer, which Metal fills with zeros.
    const auto pressure = impl_->pair_buffer(grid.site_count, "probe pressure");
    scatter_depth_pressure(sites, active.data(), static_cast<MetalFloatPair*>(pressure.contents));
    return {{"pressure",
             sums_of(static_cast<const MetalFloatPair*>(pressure.contents), grid.site_count)}};
  }
  if (probe.kernel == "depth_flow_velocity") {
    const auto pressure_pairs = pairs_of(probe.input("pressure"), "a depth velocity probe input");
    const auto pressure = impl_->upload<MetalFloatPair>(pressure_pairs, "probe pressure");
    const auto mobility = impl_->upload<float>(probe.floats("mobility"), "probe mobility");
    const auto face_conductance =
        impl_->upload<float>(probe.floats("face_conductance"), "probe face conductance");
    const auto face_pressure =
        impl_->upload<float>(probe.floats("face_pressure"), "probe face pressure");
    const auto velocity = impl_->float_buffer(faces, "probe velocity");
    impl_->dispatch(impl_->depth_velocity, faces, "Metal depth-averaged velocity probe failed",
                    [&](id<MTLComputeCommandEncoder> encoder) {
                      [encoder setBuffer:pressure offset:0 atIndex:0];
                      [encoder setBuffer:mobility offset:0 atIndex:1];
                      [encoder setBuffer:velocity offset:0 atIndex:2];
                      [encoder setBytes:&grid length:sizeof(grid) atIndex:3];
                      [encoder setBuffer:face_conductance offset:0 atIndex:4];
                      [encoder setBuffer:face_pressure offset:0 atIndex:5];
                    });
    const auto* values = static_cast<const float*>(velocity.contents);
    return {{"velocity", std::vector<double>(values, values + faces)}};
  }
  throw detail::unknown_probe_kernel("Metal", probe.kernel);
}

}  // namespace microsimulator::metal

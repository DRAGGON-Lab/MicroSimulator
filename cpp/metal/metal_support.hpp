#pragma once

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <ranges>
#include <stdexcept>
#include <string>
#include <vector>

// Device, library, pipeline, buffer and command handling that every Metal
// source of the engine shares.
namespace microsimulator::metal {

[[noreturn]] inline void throw_metal_error(const std::string& operation, NSError* error) {
  const char* detail = error == nil ? "unknown Metal error" : error.localizedDescription.UTF8String;
  throw std::runtime_error(operation + ": " + detail);
}

inline id<MTLDevice> select_device(std::uint32_t device_index) {
  NSArray<id<MTLDevice>>* devices = MTLCopyAllDevices();
  if (devices.count == 0) {
    id<MTLDevice> default_device = MTLCreateSystemDefaultDevice();
    if (default_device == nil) {
      throw std::runtime_error("Metal is unavailable on this system");
    }
    if (device_index == 0) {
      return default_device;
    }
  }
  if (static_cast<NSUInteger>(device_index) >= devices.count) {
    throw std::out_of_range("Metal device index is unavailable");
  }
  return devices[device_index];
}

inline id<MTLCommandQueue> make_queue(id<MTLDevice> device) {
  id<MTLCommandQueue> queue = [device newCommandQueue];
  if (queue == nil) {
    throw std::runtime_error("failed to create a Metal command queue");
  }
  return queue;
}

// Safe math with precise functions. The solvers' status checks rely on
// isfinite and on comparisons with NaN, which fast math does not keep.
inline MTLCompileOptions* safe_math_options() {
  MTLCompileOptions* options = [MTLCompileOptions new];
  if (@available(macOS 15.0, *)) {
    options.mathMode = MTLMathModeSafe;
    options.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
  } else {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
    options.fastMathEnabled = NO;
#pragma clang diagnostic pop
  }
  return options;
}

// Compiles the Metal source named `name`, with the compiler's own options
// when `options` is nil.
inline id<MTLLibrary> compile_library(id<MTLDevice> device, const char* text, const char* name,
                                      MTLCompileOptions* options) {
  NSError* error = nil;
  id<MTLLibrary> library = [device newLibraryWithSource:[NSString stringWithUTF8String:text]
                                                options:options
                                                  error:&error];
  if (library == nil) {
    throw_metal_error(std::string("failed to compile Metal ") + name, error);
  }
  return library;
}

inline id<MTLComputePipelineState> make_pipeline(id<MTLDevice> device, id<MTLLibrary> library,
                                                 NSString* name) {
  id<MTLFunction> function = [library newFunctionWithName:name];
  if (function == nil) {
    throw std::runtime_error(std::string("Metal function is missing: ") + name.UTF8String);
  }
  NSError* error = nil;
  id<MTLComputePipelineState> pipeline =
      [device newComputePipelineStateWithFunction:function error:&error];
  if (pipeline == nil) {
    throw_metal_error(std::string("failed to create the Metal pipeline ") + name.UTF8String, error);
  }
  return pipeline;
}

// Runs `pipeline` over `count` threads, with what the encoder has bound, and
// makes its writes visible to the next dispatch.
inline void dispatch(id<MTLComputeCommandEncoder> encoder, id<MTLComputePipelineState> pipeline,
                     std::uint32_t count) {
  if (count == 0) {
    return;
  }
  const auto width = std::min<NSUInteger>(pipeline.maxTotalThreadsPerThreadgroup, 256);
  [encoder setComputePipelineState:pipeline];
  [encoder dispatchThreads:MTLSizeMake(count, 1, 1) threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
  [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
}

inline void wait_for_command(id<MTLCommandBuffer> command, const char* operation) {
  [command commit];
  [command waitUntilCompleted];
  if (command.status == MTLCommandBufferStatusError) {
    throw_metal_error(operation, command.error);
  }
}

inline id<MTLBuffer> allocate_buffer(id<MTLDevice> device, std::size_t bytes,
                                     const char* description) {
  id<MTLBuffer> buffer = [device newBufferWithLength:bytes options:MTLResourceStorageModeShared];
  if (buffer == nil) {
    throw std::runtime_error(std::string("failed to allocate Metal ") + description);
  }
  return buffer;
}

// A shared-storage buffer that grows to the largest size asked of it. It holds
// at least one element of any type, so an empty input still binds a buffer.
class Buffer {
 public:
  // Whether the buffer was replaced by a larger one, which drops its contents.
  bool reserve(id<MTLDevice> device, std::size_t bytes, const char* description) {
    bytes = std::max<std::size_t>(bytes, 16);
    if (buffer_ != nil && buffer_.length >= bytes) {
      return false;
    }
    buffer_ = allocate_buffer(device, std::bit_ceil(bytes), description);
    return true;
  }

  template <std::ranges::contiguous_range Values>
  void write(id<MTLDevice> device, const Values& values, const char* description) {
    const auto bytes = std::ranges::size(values) * sizeof(std::ranges::range_value_t<Values>);
    reserve(device, bytes, description);
    if (bytes != 0) {
      std::memcpy(buffer_.contents, std::ranges::data(values), bytes);
    }
  }

  void zero(id<MTLDevice> device, std::size_t bytes, const char* description) {
    reserve(device, bytes, description);
    std::memset(buffer_.contents, 0, bytes);
  }

  template <typename T>
  [[nodiscard]] T* data() const {
    return static_cast<T*>(buffer_.contents);
  }

  template <typename T>
  [[nodiscard]] std::vector<T> read(std::size_t count) const {
    return std::vector<T>(data<T>(), data<T>() + count);
  }

  operator id<MTLBuffer>() const noexcept {
    return buffer_;
  }

 private:
  id<MTLBuffer> buffer_ = nil;
};

}  // namespace microsimulator::metal

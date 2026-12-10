#pragma once

#include <cstdint>
#include <span>
#include <vector>

#include "microsimulator/flow.hpp"

// Single flow kernels of the CUDA backend, run on buffers the caller gives,
// as the conformance tests hold them to their specification. The header needs
// no CUDA toolkit, so a test that does not compile CUDA can call them.
namespace microsimulator::cuda {

// The kernel resolved_flow_momentum on the given buffers, one value a face of
// the grid of `spec`, on the CUDA device of the given index.
[[nodiscard]] std::vector<float> apply_resolved_momentum(std::uint32_t device_index,
                                                         const SignalGridSpec& spec,
                                                         std::span<const float> input,
                                                         std::span<const std::uint8_t> active,
                                                         std::span<const std::uint8_t> exists,
                                                         std::span<const float> face_drag);

}  // namespace microsimulator::cuda

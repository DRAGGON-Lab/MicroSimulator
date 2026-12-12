#pragma once

#include <cstdint>

#include "core/kernel_probe.hpp"

// The drift kernels of the CUDA backend run by name on inputs the caller
// gives, as the conformance tests hold them to their specification. The
// header needs no CUDA toolkit, so a test that does not compile CUDA can call
// it.
namespace microsimulator::cuda {

// A drift kernel run by its name on the inputs of `probe`, on the CUDA device
// of the given index.
[[nodiscard]] detail::ProbeOutputs probe_drift_kernel(std::uint32_t device_index,
                                                      const detail::KernelProbe& probe);

}  // namespace microsimulator::cuda

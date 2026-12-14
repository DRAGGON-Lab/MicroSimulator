#pragma once

#include <cuda_runtime_api.h>

#include <cstdint>

namespace microsimulator::cuda {

// Both growth paths use the same binary32 expression and rounding.
__device__ inline float grown_length(float length, float rate, float dt) {
  return length + rate * length * dt;
}

void launch_growth(float* lengths, const float* growth_rates, float dt, std::uint32_t count,
                   cudaStream_t stream);

}  // namespace microsimulator::cuda

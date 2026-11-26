#pragma once

#include <cuda_runtime_api.h>

#include <cstdint>

namespace microsimulator::cuda {

void launch_growth(float* lengths, const float* growth_rates, const float* radii, bool biomass,
                   float dt, std::uint32_t count, cudaStream_t stream);

void launch_nutrient_line(float* diagonal, float* rhs, float* upper, unsigned count,
                          float diffusion, unsigned bandwidth, cudaStream_t stream);

void launch_footprint(const std::uint32_t* offsets, const std::uint32_t* columns,
                      const float* weights, const float* values, float* out, std::uint32_t rows,
                      cudaStream_t stream);

}  // namespace microsimulator::cuda

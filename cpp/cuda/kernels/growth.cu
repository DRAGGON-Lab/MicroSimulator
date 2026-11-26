#include "growth.cuh"
#include "shared/nutrient_line.h"

namespace microsimulator::cuda {
namespace {

__global__ void advance_growth(float* lengths, const float* growth_rates, const float* radii,
                               bool biomass, float dt, std::uint32_t count) {
  const auto index = (blockIdx.x * blockDim.x) + threadIdx.x;
  if (index >= count) {
    return;
  }
  lengths[index] += biomass
                        ? expm1f(growth_rates[index] * dt) * (lengths[index] + 2.0F * radii[index])
                        : growth_rates[index] * lengths[index] * dt;
}

}  // namespace

void launch_growth(float* lengths, const float* growth_rates, const float* radii, bool biomass,
                   float dt, std::uint32_t count, cudaStream_t stream) {
  constexpr std::uint32_t threads_per_block = 256;
  const auto block_count = ((count - 1) / threads_per_block) + 1;
  advance_growth<<<block_count, threads_per_block, 0, stream>>>(lengths, growth_rates, radii,
                                                                biomass, dt, count);
}

__global__ void nutrient_line(float* diagonal, float* rhs, float* upper, unsigned count,
                              float diffusion, unsigned bandwidth) {
  if (bandwidth)
    nutrient_band_eliminate(diagonal, rhs, upper, count, bandwidth);
  else
    nutrient_line_eliminate(diagonal, rhs, upper, count, diffusion);
}
void launch_nutrient_line(float* diagonal, float* rhs, float* upper, unsigned count,
                          float diffusion, unsigned bandwidth, cudaStream_t stream) {
  nutrient_line<<<1, 1, 0, stream>>>(diagonal, rhs, upper, count, diffusion, bandwidth);
}

__global__ void footprint(const std::uint32_t* offsets, const std::uint32_t* columns,
                          const float* weights, const float* values, float* out,
                          std::uint32_t rows) {
  const auto row = blockIdx.x * blockDim.x + threadIdx.x;
  if (row >= rows) return;
  float sum = 0;
  for (auto edge = offsets[row]; edge < offsets[row + 1]; ++edge)
    sum += weights[edge] * values[columns[edge]];
  out[row] = sum;
}
void launch_footprint(const std::uint32_t* offsets, const std::uint32_t* columns,
                      const float* weights, const float* values, float* out, std::uint32_t rows,
                      cudaStream_t stream) {
  footprint<<<(rows - 1) / 256 + 1, 256, 0, stream>>>(offsets, columns, weights, values, out, rows);
}

}  // namespace microsimulator::cuda

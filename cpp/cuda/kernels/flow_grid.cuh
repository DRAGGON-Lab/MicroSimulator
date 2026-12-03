#pragma once

#include <cstdint>

#include "flow.cuh"

namespace microsimulator::cuda::device {

inline constexpr std::uint32_t threads_per_block = 256;

inline std::uint32_t block_count(std::uint32_t count, std::uint32_t width = threads_per_block) {
  return ((count - 1) / width) + 1;
}

struct Coordinate {
  std::uint32_t values[3];
};

struct FaceCoordinate {
  std::uint32_t component;
  Coordinate coordinate;
  Coordinate dimensions;
};

__device__ inline std::uint32_t site_index(const Coordinate& coordinate,
                                           const FlowGridParameters& grid) {
  return (coordinate.values[0] * grid.dimensions[1] + coordinate.values[1]) * grid.dimensions[2] +
         coordinate.values[2];
}

__device__ inline Coordinate site_coordinate(std::uint32_t index, const FlowGridParameters& grid) {
  Coordinate result{};
  result.values[2] = index % grid.dimensions[2];
  index /= grid.dimensions[2];
  result.values[1] = index % grid.dimensions[1];
  result.values[0] = index / grid.dimensions[1];
  return result;
}

__device__ inline FaceCoordinate face_coordinate(std::uint32_t index,
                                                 const FlowGridParameters& grid) {
  const auto component =
      index < grid.face_offsets[1] ? 0U : (index < grid.face_offsets[2] ? 1U : 2U);
  auto local = index - grid.face_offsets[component];
  FaceCoordinate result{.component = component};
  for (std::uint32_t axis = 0; axis < 3; ++axis) {
    result.dimensions.values[axis] = grid.dimensions[axis] + (axis == component ? 1U : 0U);
  }
  result.coordinate.values[2] = local % result.dimensions.values[2];
  local /= result.dimensions.values[2];
  result.coordinate.values[1] = local % result.dimensions.values[1];
  result.coordinate.values[0] = local / result.dimensions.values[1];
  return result;
}

__device__ inline std::uint32_t face_index(std::uint32_t component, const Coordinate& coordinate,
                                           const FlowGridParameters& grid) {
  if (component == 0) {
    return grid.face_offsets[0] +
           (coordinate.values[0] * grid.dimensions[1] + coordinate.values[1]) * grid.dimensions[2] +
           coordinate.values[2];
  }
  if (component == 1) {
    return grid.face_offsets[1] +
           (coordinate.values[0] * (grid.dimensions[1] + 1) + coordinate.values[1]) *
               grid.dimensions[2] +
           coordinate.values[2];
  }
  return grid.face_offsets[2] +
         (coordinate.values[0] * grid.dimensions[1] + coordinate.values[1]) *
             (grid.dimensions[2] + 1) +
         coordinate.values[2];
}

__device__ inline float harmonic_mean(float first, float second) {
  const auto sum = first + second;
  return sum > 0.0F ? 2.0F * first * second / sum : 0.0F;
}

}  // namespace microsimulator::cuda::device

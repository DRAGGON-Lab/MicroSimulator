__global__ void resolved_flow_momentum(
    const float* input, /* ... */) {
  const auto index = blockIdx.x * blockDim.x
                     + threadIdx.x;
  if (index < grid.total_face_count) {
    output[index] = momentum_value(
        input, active, exists,
        face_drag, index, grid);
  }
}

kernel void resolved_flow_momentum(
    device const float* input [[buffer(0)]],
    /* ... */
    uint index [[thread_position_in_grid]]) {
  if (index < grid.total_face_count) {
    output[index] = momentum_value(
        input, active, exists,
        face_drag, index, grid);
  }
}

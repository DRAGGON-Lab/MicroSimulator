kernel void resolved_flow_momentum(device const float* input [[buffer(0)]],
                                   device const uchar* active [[buffer(1)]],
                                   device const uchar* exists [[buffer(2)]],
                                   device const float* face_drag [[buffer(3)]],
                                   device float* output [[buffer(4)]],
                                   constant FlowGridParameters& grid [[buffer(5)]],
                                   uint index [[thread_position_in_grid]]) {
  if (index >= grid.total_face_count) {
    return;
  }
  if (active[index] == 0) {
    output[index] = 0.0f;
    return;
  }
  const FaceCoordinate face = face_coordinate(index, grid);
  float result = face_drag[index] * input[index];
  for (uint axis = 0; axis < 3; ++axis) {
    if (grid.dimensions[axis] == 1) {
      continue;
    }
    for (int offset = -1; offset <= 1; offset += 2) {
      const bool in_bounds = offset < 0 ? face.coordinate[axis] > 0
                                        : face.coordinate[axis] + 1 < face.dimensions[axis];
      float neighbor = 0.0f;
      uint neighbor_index = 0;
      if (in_bounds) {
        uint3 coordinate = face.coordinate;
        if (offset < 0) {
          coordinate[axis] -= 1;
        } else {
          coordinate[axis] += 1;
        }
        neighbor_index = face_index(face.component, coordinate, grid);
      }
      if (axis == face.component) {
        neighbor = in_bounds ? input[neighbor_index] : input[index];
      } else if (in_bounds && exists[neighbor_index] != 0) {
        neighbor = input[neighbor_index];
      } else {
        neighbor = -input[index];
      }
      result -= (neighbor - input[index]) * grid.inverse_spacing_squared[axis];
    }
  }
  output[index] = result;
}

kernel void resolved_flow_gradient(device const float* pressure [[buffer(0)]],
                                   device const uchar* fluid [[buffer(1)]],
                                   device const uchar* active [[buffer(2)]],
                                   device float* gradient [[buffer(3)]],
                                   constant FlowGridParameters& grid [[buffer(4)]],
                                   uint index [[thread_position_in_grid]]) {
  if (index >= grid.total_face_count) {
    return;
  }
  if (active[index] == 0) {
    gradient[index] = 0.0f;
    return;
  }
  const FaceCoordinate face = face_coordinate(index, grid);
  const uint component = face.component;
  const bool has_lower = face.coordinate[component] > 0;
  const bool has_upper = face.coordinate[component] < grid.dimensions[component];
  uint3 lower_coordinate = face.coordinate;
  if (has_lower) {
    lower_coordinate[component] -= 1;
  }
  const uint lower = has_lower ? site_index(lower_coordinate, grid) : 0;
  const uint upper = has_upper ? site_index(face.coordinate, grid) : 0;
  const float lower_value = has_lower && fluid[lower] != 0 ? pressure[lower] : 0.0f;
  const float upper_value = has_upper && fluid[upper] != 0 ? pressure[upper] : 0.0f;
  gradient[index] = (upper_value - lower_value) / grid.spacing[component];
}

kernel void resolved_flow_divergence(device const float* velocity [[buffer(0)]],
                                     device const uchar* fluid [[buffer(1)]],
                                     device float* divergence [[buffer(2)]],
                                     constant FlowGridParameters& grid [[buffer(3)]],
                                     uint index [[thread_position_in_grid]]) {
  if (index >= grid.site_count) {
    return;
  }
  if (fluid[index] == 0) {
    divergence[index] = 0.0f;
    return;
  }
  const uint3 coordinate = site_coordinate(index, grid);
  float result = 0.0f;
  for (uint component = 0; component < 3; ++component) {
    uint3 upper = coordinate;
    upper[component] += 1;
    result += (velocity[face_index(component, upper, grid)] -
               velocity[face_index(component, coordinate, grid)]) /
              grid.spacing[component];
  }
  divergence[index] = result;
}

// What the velocity of `component` carries of itself through the side that
// the control volume of its face at `at` shares with that of the next face
// along `axis`.
inline float momentum_flux(device const float* velocity, device const uchar* exists, uint component,
                           uint3 at, uint3 dimensions, uint axis,
                           constant FlowGridParameters& grid) {
  uint3 next = at;
  next[axis] += 1;
  const uint here = face_index(component, at, grid);
  const uint there = face_index(component, next, grid);
  float carrier = 0.0f;
  if (axis == component) {
    carrier = 0.5f * (velocity[here] + velocity[there]);
  } else {
    // A wall lies between two faces unless fluid touches both.
    if (exists[here] == 0 || exists[there] == 0) {
      return 0.0f;
    }
    // The side spans the faces of `axis` above the two sites beside the
    // face, or above the one site an exterior face has.
    float sum = 0.0f;
    float count = 0.0f;
    if (at[component] > 0) {
      uint3 site = at;
      site[component] -= 1;
      site[axis] += 1;
      sum += velocity[face_index(axis, site, grid)];
      count += 1.0f;
    }
    if (at[component] < grid.dimensions[component]) {
      uint3 site = at;
      site[axis] += 1;
      sum += velocity[face_index(axis, site, grid)];
      count += 1.0f;
    }
    carrier = sum / count;
  }
  const bool forward = carrier >= 0.0f;
  const float upwind = velocity[forward ? here : there];
  const float downwind = velocity[forward ? there : here];
  float far = upwind;
  uint3 beyond = forward ? at : next;
  const bool inside = forward ? at[axis] > 0 : next[axis] + 1 < dimensions[axis];
  if (inside) {
    if (forward) {
      beyond[axis] -= 1;
    } else {
      beyond[axis] += 1;
    }
    const uint index = face_index(component, beyond, grid);
    if (axis == component || exists[index] != 0) {
      far = velocity[index];
    }
  }
  const float ahead = downwind - upwind;
  const float behind = upwind - far;
  float increment = 0.0f;
  if (ahead != 0.0f && behind * ahead > 0.0f) {
    const float ratio = behind / ahead;
    increment = 0.5f * (2.0f * ratio / (1.0f + ratio)) * ahead;
  }
  return carrier * (upwind + increment);
}

// The divergence of the flux of momentum, div(u u), at every face that
// carries flow.
kernel void resolved_flow_convection(device const float* velocity [[buffer(0)]],
                                     device const uchar* active [[buffer(1)]],
                                     device const uchar* exists [[buffer(2)]],
                                     device float* output [[buffer(3)]],
                                     constant FlowGridParameters& grid [[buffer(4)]],
                                     uint index [[thread_position_in_grid]]) {
  if (index >= grid.total_face_count) {
    return;
  }
  if (active[index] == 0) {
    output[index] = 0.0f;
    return;
  }
  const FaceCoordinate face = face_coordinate(index, grid);
  float result = 0.0f;
  for (uint axis = 0; axis < 3; ++axis) {
    if (grid.dimensions[axis] == 1) {
      continue;
    }
    const float through_end = axis == face.component ? velocity[index] * velocity[index] : 0.0f;
    float upper = through_end;
    float lower = through_end;
    if (face.coordinate[axis] + 1 < face.dimensions[axis]) {
      upper = momentum_flux(velocity, exists, face.component, face.coordinate, face.dimensions,
                            axis, grid);
    }
    if (face.coordinate[axis] > 0) {
      uint3 below = face.coordinate;
      below[axis] -= 1;
      lower = momentum_flux(velocity, exists, face.component, below, face.dimensions, axis, grid);
    }
    result += (upper - lower) / grid.spacing[axis];
  }
  output[index] = result;
}

kernel void flow_pcg_initialize(
    device const float* right_hand_side [[buffer(0)]], device const float* diagonal [[buffer(1)]],
    device float* solution [[buffer(2)]], device float* residual [[buffer(3)]],
    device float* preconditioned [[buffer(4)]], device float* direction [[buffer(5)]],
    constant uint& count [[buffer(6)]], uint index [[thread_position_in_grid]]) {
  if (index >= count) {
    return;
  }
  const float value = right_hand_side[index];
  const float scaled = diagonal[index] > 0.0f ? value / diagonal[index] : 0.0f;
  solution[index] = 0.0f;
  residual[index] = value;
  preconditioned[index] = scaled;
  direction[index] = scaled;
}

kernel void flow_pcg_precondition(device const float* residual [[buffer(0)]],
                                  device const float* diagonal [[buffer(1)]],
                                  device float* preconditioned [[buffer(2)]],
                                  constant uint& count [[buffer(3)]],
                                  uint index [[thread_position_in_grid]]) {
  if (index < count) {
    preconditioned[index] = diagonal[index] > 0.0f ? residual[index] / diagonal[index] : 0.0f;
  }
}

inline uint pressure_site(uint3 at, uint4 dimensions) {
  return (at.x * dimensions.y + at.y) * dimensions.z + at.z;
}

inline uint3 pressure_coordinate(uint site, uint4 dimensions) {
  return uint3(site / (dimensions.y * dimensions.z), (site / dimensions.z) % dimensions.y,
               site % dimensions.z);
}

// sought - L correction at one site of a level, with L the level's
// seven-point pressure operator.
inline float pressure_residual(device const float* sought, device const float* correction,
                               device const float* diagonal, device const float* lower,
                               device const float* upper, uint3 at, uint site,
                               constant PressureLevelData& level) {
  float value = sought[site] - diagonal[site] * correction[site];
  for (uint axis = 0; axis < 3; ++axis) {
    const uint entry = axis * level.site_count + site;
    if (lower[entry] > 0.0f) {
      uint3 next = at;
      next[axis] -= 1;
      value += lower[entry] * correction[pressure_site(next, level.dimensions)];
    }
    if (upper[entry] > 0.0f) {
      uint3 next = at;
      next[axis] += 1;
      value += upper[entry] * correction[pressure_site(next, level.dimensions)];
    }
  }
  return value;
}

// output = L input over a level, with L the level's seven-point pressure
// operator.
kernel void pressure_operator(device const float* input [[buffer(0)]],
                              device float* output [[buffer(1)]],
                              device const float* diagonal [[buffer(2)]],
                              device const float* lower [[buffer(3)]],
                              device const float* upper [[buffer(4)]],
                              constant PressureLevelData& level [[buffer(5)]],
                              uint site [[thread_position_in_grid]]) {
  if (site >= level.site_count) {
    return;
  }
  if (!(diagonal[site] > 0.0f)) {
    output[site] = 0.0f;
    return;
  }
  const uint3 at = pressure_coordinate(site, level.dimensions);
  float value = diagonal[site] * input[site];
  for (uint axis = 0; axis < 3; ++axis) {
    const uint entry = axis * level.site_count + site;
    if (lower[entry] > 0.0f) {
      uint3 next = at;
      next[axis] -= 1;
      value -= lower[entry] * input[pressure_site(next, level.dimensions)];
    }
    if (upper[entry] > 0.0f) {
      uint3 next = at;
      next[axis] += 1;
      value -= upper[entry] * input[pressure_site(next, level.dimensions)];
    }
  }
  output[site] = value;
}

// Sets the coarsest level's correction to its inverse times its right-hand
// side: one thread for each row of the inverse.
kernel void pressure_dense_solve(device const float* sought [[buffer(0)]],
                                 device const float* inverse [[buffer(1)]],
                                 device float* correction [[buffer(2)]],
                                 constant uint& count [[buffer(3)]],
                                 uint row [[thread_position_in_grid]]) {
  if (row >= count) {
    return;
  }
  float sum = 0.0f;
  for (uint column = 0; column < count; ++column) {
    sum += inverse[row * count + column] * sought[column];
  }
  correction[row] = sum;
}

// The first sweep of damped Jacobi on a level from a correction of zero.
kernel void pressure_smooth_first(device const float* sought [[buffer(0)]],
                                  device float* next [[buffer(1)]],
                                  device const float* diagonal [[buffer(2)]],
                                  constant PressureLevelData& level [[buffer(3)]],
                                  uint site [[thread_position_in_grid]]) {
  if (site >= level.site_count) {
    return;
  }
  next[site] = diagonal[site] > 0.0f ? level.weight * sought[site] / diagonal[site] : 0.0f;
}

// One sweep of damped Jacobi on a level, from `correction` into `next`.
kernel void pressure_smooth(
    device const float* sought [[buffer(0)]], device const float* correction [[buffer(1)]],
    device float* next [[buffer(2)]], device const float* diagonal [[buffer(3)]],
    device const float* lower [[buffer(4)]], device const float* upper [[buffer(5)]],
    constant PressureLevelData& level [[buffer(6)]], uint site [[thread_position_in_grid]]) {
  if (site >= level.site_count) {
    return;
  }
  if (!(diagonal[site] > 0.0f)) {
    next[site] = 0.0f;
    return;
  }
  const uint3 at = pressure_coordinate(site, level.dimensions);
  next[site] = correction[site] +
               level.weight *
                   pressure_residual(sought, correction, diagonal, lower, upper, at, site, level) /
                   diagonal[site];
}

// Sets each site of the next level to the sum of this level's residual over
// the sites the coarse site joins.
kernel void pressure_restrict(
    device const float* sought [[buffer(0)]], device const float* correction [[buffer(1)]],
    device const float* diagonal [[buffer(2)]], device const float* lower [[buffer(3)]],
    device const float* upper [[buffer(4)]], device float* coarse [[buffer(5)]],
    constant PressureLevelData& level [[buffer(6)]], uint site [[thread_position_in_grid]]) {
  const uint4 dimensions = level.coarse_dimensions;
  if (site >= dimensions.x * dimensions.y * dimensions.z) {
    return;
  }
  const uint3 at = pressure_coordinate(site, dimensions);
  // A point's block along a halved axis is the two points whose shifted
  // indices halve to it. An index below zero wraps past the lattice and is
  // passed over with those beyond its end.
  const uint3 first = uint3((at.x << level.halved.x) - level.halved.x * level.shift.x,
                            (at.y << level.halved.y) - level.halved.y * level.shift.y,
                            (at.z << level.halved.z) - level.halved.z * level.shift.z);
  float sum = 0.0f;
  for (uint i = 0; i <= level.halved.x; ++i) {
    for (uint j = 0; j <= level.halved.y; ++j) {
      for (uint k = 0; k <= level.halved.z; ++k) {
        const uint3 child = uint3(first.x + i, first.y + j, first.z + k);
        if (child.x >= level.dimensions.x || child.y >= level.dimensions.y ||
            child.z >= level.dimensions.z) {
          continue;
        }
        const uint fine = pressure_site(child, level.dimensions);
        if (diagonal[fine] > 0.0f) {
          sum += pressure_residual(sought, correction, diagonal, lower, upper, child, fine, level);
        }
      }
    }
  }
  coarse[site] = sum;
}

// Adds to each site's correction that of the coarse site that joins it.
kernel void pressure_prolong(device const float* coarse [[buffer(0)]],
                             device const float* diagonal [[buffer(1)]],
                             device float* correction [[buffer(2)]],
                             constant PressureLevelData& level [[buffer(3)]],
                             uint site [[thread_position_in_grid]]) {
  if (site >= level.site_count || !(diagonal[site] > 0.0f)) {
    return;
  }
  const uint3 at = pressure_coordinate(site, level.dimensions);
  const uint3 parent = uint3((at.x + level.halved.x * level.shift.x) >> level.halved.x,
                             (at.y + level.halved.y * level.shift.y) >> level.halved.y,
                             (at.z + level.halved.z * level.shift.z) >> level.halved.z);
  correction[site] += coarse[pressure_site(parent, level.coarse_dimensions)];
}

kernel void flow_vector_subtract(device const float* left [[buffer(0)]],
                                 device const float* right [[buffer(1)]],
                                 device float* output [[buffer(2)]],
                                 constant uint& count [[buffer(3)]],
                                 uint index [[thread_position_in_grid]]) {
  if (index < count) {
    output[index] = left[index] - right[index];
  }
}

kernel void flow_dot_partial(device const float* left [[buffer(0)]],
                             device const float* right [[buffer(1)]],
                             device float* partials [[buffer(2)]],
                             constant uint& count [[buffer(3)]],
                             uint index [[thread_position_in_grid]],
                             uint local_index [[thread_index_in_threadgroup]],
                             uint group_index [[threadgroup_position_in_grid]]) {
  threadgroup float values[flow_reduction_width];
  values[local_index] = index < count ? left[index] * right[index] : 0.0f;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  for (uint stride = flow_reduction_width / 2u; stride > 0; stride >>= 1) {
    if (local_index < stride) {
      values[local_index] += values[local_index + stride];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
  }
  if (local_index == 0) {
    partials[group_index] = values[0];
  }
}

// Adds the block partials of a dot product in order, with a running
// compensation for what each addition rounds off, and keeps the sum among a
// solve's scalars, or adds it to what is there.
kernel void flow_partial_sum(device const float* partials [[buffer(0)]],
                             device float* scalars [[buffer(1)]],
                             constant uint& block_count [[buffer(2)]],
                             constant uint& place [[buffer(3)]], constant uint& add [[buffer(4)]],
                             uint worker [[thread_position_in_grid]]) {
  if (worker != 0u) {
    return;
  }
  float sum = 0.0f;
  float lost = 0.0f;
  for (uint block = 0; block < block_count; ++block) {
    const float term = partials[block] - lost;
    const float next = sum + term;
    lost = (next - sum) - term;
    sum = next;
  }
  scalars[place] = add != 0u ? scalars[place] + sum : sum;
}

// Folds the block partials of a dot product: one thread adds one fixed-width
// group of them in order.
kernel void flow_partial_fold(device const float* partials [[buffer(0)]],
                              device float* folded [[buffer(1)]],
                              constant uint& block_count [[buffer(2)]],
                              constant uint& group_width [[buffer(3)]],
                              uint group [[thread_position_in_grid]]) {
  const uint first = group * group_width;
  if (first >= block_count) {
    return;
  }
  const uint last = min(block_count, first + group_width);
  float sum = 0.0f;
  float lost = 0.0f;
  for (uint block = first; block < last; ++block) {
    const float term = partials[block] - lost;
    const float next = sum + term;
    lost = (next - sum) - term;
    sum = next;
  }
  folded[group] = sum;
}

// Where a conjugate-gradient solve that iterates on the device keeps its
// scalars and counters.
constant uint flow_rho = 0u;
constant uint flow_curvature = 1u;
constant uint flow_residual_squared = 2u;
constant uint flow_next_rho = 3u;
constant uint flow_alpha = 4u;
constant uint flow_beta = 5u;
constant uint flow_threshold = 6u;

constant uint flow_iterations = 0u;
constant uint flow_stopped = 1u;
constant uint flow_converged = 2u;
constant uint flow_failure = 3u;

// Begins a solve whose r . r and r . z stand among its scalars: the residual
// it is to reach, and a solve of a zero right-hand side stopped before it
// starts.
kernel void flow_pcg_begin(device float* scalars [[buffer(0)]], device uint* counters [[buffer(1)]],
                           constant float& tolerance_squared [[buffer(2)]],
                           uint worker [[thread_position_in_grid]]) {
  if (worker != 0u) {
    return;
  }
  const float start = scalars[flow_residual_squared];
  scalars[flow_threshold] = tolerance_squared * start;
  scalars[flow_alpha] = 0.0f;
  scalars[flow_beta] = 0.0f;
  counters[flow_iterations] = 0u;
  counters[flow_failure] = 0u;
  counters[flow_converged] = start == 0.0f ? 1u : 0u;
  counters[flow_stopped] = (start == 0.0f || !isfinite(start)) ? 1u : 0u;
  if (!isfinite(start)) {
    counters[flow_failure] = 3u;
  }
}

// Begins an iteration: the step length from the curvature the operator left.
// A solve that has stopped takes a step of no length, which changes nothing.
kernel void flow_pcg_step_length(device float* scalars [[buffer(0)]],
                                 device uint* counters [[buffer(1)]],
                                 uint worker [[thread_position_in_grid]]) {
  if (worker != 0u) {
    return;
  }
  scalars[flow_alpha] = 0.0f;
  if (counters[flow_stopped] != 0u) {
    return;
  }
  counters[flow_iterations] += 1u;
  const float curvature = scalars[flow_curvature];
  if (!isfinite(curvature) || !(curvature > 0.0f)) {
    counters[flow_failure] = 1u;
    counters[flow_stopped] = 1u;
    return;
  }
  const float alpha = scalars[flow_rho] / curvature;
  if (!isfinite(alpha)) {
    counters[flow_failure] = 2u;
    counters[flow_stopped] = 1u;
    return;
  }
  scalars[flow_alpha] = alpha;
}

// x += alpha p and r -= alpha A p, with the step length the solve holds.
kernel void flow_pcg_step(device float* solution [[buffer(0)]],
                          device float* residual [[buffer(1)]],
                          device const float* direction [[buffer(2)]],
                          device const float* transformed [[buffer(3)]],
                          device const float* scalars [[buffer(4)]],
                          constant uint& count [[buffer(5)]],
                          uint index [[thread_position_in_grid]]) {
  const float alpha = scalars[flow_alpha];
  if (index >= count || alpha == 0.0f) {
    return;
  }
  solution[index] += alpha * direction[index];
  residual[index] -= alpha * transformed[index];
}

// Ends an iteration: the solve stops if its residual has reached what it was
// to reach, and otherwise takes the weight of its next direction.
kernel void flow_pcg_step_weight(device float* scalars [[buffer(0)]],
                                 device uint* counters [[buffer(1)]],
                                 uint worker [[thread_position_in_grid]]) {
  if (worker != 0u || counters[flow_stopped] != 0u) {
    return;
  }
  const float residual = scalars[flow_residual_squared];
  if (!isfinite(residual)) {
    counters[flow_failure] = 3u;
    counters[flow_stopped] = 1u;
    return;
  }
  if (residual <= scalars[flow_threshold]) {
    counters[flow_converged] = 1u;
    counters[flow_stopped] = 1u;
    return;
  }
  const float rho = scalars[flow_rho];
  const float next = scalars[flow_next_rho];
  if (!isfinite(next) || rho == 0.0f) {
    counters[flow_failure] = 4u;
    counters[flow_stopped] = 1u;
    return;
  }
  const float beta = next / rho;
  if (!isfinite(beta)) {
    counters[flow_failure] = 5u;
    counters[flow_stopped] = 1u;
    return;
  }
  scalars[flow_beta] = beta;
  scalars[flow_rho] = next;
}

// p = z + beta p with the weight the solve holds, unless it has stopped.
kernel void flow_pcg_turn(device const float* preconditioned [[buffer(0)]],
                          device float* direction [[buffer(1)]],
                          device const float* scalars [[buffer(2)]],
                          device const uint* counters [[buffer(3)]],
                          constant uint& count [[buffer(4)]],
                          uint index [[thread_position_in_grid]]) {
  if (index >= count || counters[flow_stopped] != 0u) {
    return;
  }
  direction[index] = preconditioned[index] + scalars[flow_beta] * direction[index];
}

// target -= scalars[place] * source.
kernel void flow_vector_project(device const float* source [[buffer(0)]],
                                device float* target [[buffer(1)]],
                                device const float* scalars [[buffer(2)]],
                                constant uint& place [[buffer(3)]],
                                constant uint& count [[buffer(4)]],
                                uint index [[thread_position_in_grid]]) {
  if (index < count) {
    target[index] -= scalars[place] * source[index];
  }
}

// scalars[to] = 1 / sqrt(scalars[from]), or zero where that square is too
// small to divide by.
kernel void flow_scalar_inverse_root(device float* scalars [[buffer(0)]],
                                     constant uint& from [[buffer(1)]],
                                     constant uint& to [[buffer(2)]],
                                     uint worker [[thread_position_in_grid]]) {
  if (worker != 0u) {
    return;
  }
  const float square = scalars[from];
  scalars[to] = square > 1.0e-28f ? 1.0f / sqrt(square) : 0.0f;
}

// target = scalars[place] * source.
kernel void flow_vector_scale(device const float* source [[buffer(0)]],
                              device float* target [[buffer(1)]],
                              device const float* scalars [[buffer(2)]],
                              constant uint& place [[buffer(3)]],
                              constant uint& count [[buffer(4)]],
                              uint index [[thread_position_in_grid]]) {
  if (index < count) {
    target[index] = scalars[place] * source[index];
  }
}

kernel void flow_vector_combine(device const float* source [[buffer(0)]],
                                device float* target [[buffer(1)]],
                                constant float& alpha [[buffer(2)]],
                                constant float& beta [[buffer(3)]],
                                constant uint& count [[buffer(4)]],
                                uint i [[thread_position_in_grid]]) {
  if (i < count) target[i] = alpha * source[i] + beta * target[i];
}

inline float3 site_center_velocity(device const float* velocity, uint3 at,
                                   constant FlowGridParameters& grid) {
  float3 value = float3(0.0f);
  for (uint component = 0; component < 3; ++component) {
    uint3 upper = at;
    upper[component] += 1;
    value[component] = 0.5f * (velocity[face_index(component, at, grid)] +
                               velocity[face_index(component, upper, grid)]);
  }
  return value;
}

// The largest shear stress a wall exerts on the fluid of each site. A wall is
// a solid neighbor or an exterior face that carries no flow and is not
// periodic, and it stands half a spacing from the site's center.
kernel void resolved_flow_wall_shear(device const float* velocity [[buffer(0)]],
                                     device const uchar* fluid [[buffer(1)]],
                                     device float* shear [[buffer(2)]],
                                     constant FlowGridParameters& grid [[buffer(3)]],
                                     constant WallShearData& data [[buffer(4)]],
                                     uint index [[thread_position_in_grid]]) {
  if (index >= grid.site_count) {
    return;
  }
  if (fluid[index] == 0) {
    shear[index] = 0.0f;
    return;
  }
  const uint3 at = site_coordinate(index, grid);
  const float3 here = site_center_velocity(velocity, at, grid);
  const uint3 periodic = uint3(data.periodic_x, data.periodic_y, data.periodic_z);
  float largest = 0.0f;
  for (uint normal = 0; normal < 3; ++normal) {
    if (grid.dimensions[normal] == 1) {
      continue;
    }
    for (int offset = -1; offset <= 1; offset += 2) {
      const bool inside = offset < 0 ? at[normal] > 0 : at[normal] + 1 < grid.dimensions[normal];
      bool wall = false;
      if (inside) {
        uint3 neighbor = at;
        neighbor[normal] = offset < 0 ? at[normal] - 1 : at[normal] + 1;
        wall = fluid[site_index(neighbor, grid)] == 0;
      } else if (periodic[normal] == 0) {
        uint3 face = at;
        if (offset > 0) {
          face[normal] += 1;
        }
        wall = velocity[face_index(normal, face, grid)] == 0.0f;
      }
      if (!wall) {
        continue;
      }
      float square = 0.0f;
      for (uint tangent = 0; tangent < 3; ++tangent) {
        if (tangent != normal) {
          square += here[tangent] * here[tangent];
        }
      }
      largest = max(largest, 2.0f * data.viscosity * sqrt(square) / grid.spacing[normal]);
    }
  }
  shear[index] = largest;
}

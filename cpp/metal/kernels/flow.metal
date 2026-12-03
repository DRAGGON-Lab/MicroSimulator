// The sum of a threadgroup's values, left at its first: one value a thread,
// added in a fixed tree.
inline void reduce_group(threadgroup float* values, uint local_index) {
  threadgroup_barrier(mem_flags::mem_threadgroup);
  for (uint stride = flow_reduction_width / 2u; stride > 0; stride >>= 1) {
    if (local_index < stride) {
      values[local_index] += values[local_index + stride];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
  }
}

// What the momentum operator makes of `input` at one face.
inline float momentum_value(device const float* input, device const uchar* active,
                            device const uchar* exists, device const float* face_drag, uint index,
                            constant FlowGridParameters& grid) {
  if (active[index] == 0) {
    return 0.0f;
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
  return result;
}

// The gradient of `pressure` at one face.
inline float gradient_value(device const float* pressure, device const uchar* fluid,
                            device const uchar* active, uint index,
                            constant FlowGridParameters& grid) {
  if (active[index] == 0) {
    return 0.0f;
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
  return (upper_value - lower_value) / grid.spacing[component];
}

// The divergence at one site of what the faces carry: each face's velocity
// times its weight.
inline float divergence_value(device const float* velocity, device const float* weight,
                              device const uchar* fluid, uint index,
                              constant FlowGridParameters& grid) {
  if (fluid[index] == 0) {
    return 0.0f;
  }
  const uint3 coordinate = site_coordinate(index, grid);
  float result = 0.0f;
  for (uint component = 0; component < 3; ++component) {
    uint3 upper = coordinate;
    upper[component] += 1;
    const uint above = face_index(component, upper, grid);
    const uint below = face_index(component, coordinate, grid);
    result += (weight[above] * velocity[above] - weight[below] * velocity[below]) /
              grid.spacing[component];
  }
  return result;
}

kernel void resolved_flow_momentum(device const float* input [[buffer(0)]],
                                   device const uchar* active [[buffer(1)]],
                                   device const uchar* exists [[buffer(2)]],
                                   device const float* face_drag [[buffer(3)]],
                                   device float* output [[buffer(4)]],
                                   constant FlowGridParameters& grid [[buffer(5)]],
                                   uint index [[thread_position_in_grid]]) {
  if (index < grid.total_face_count) {
    output[index] = momentum_value(input, active, exists, face_drag, index, grid);
  }
}

// The momentum operator, and with it the block partials of the dot of what
// it is given with what it makes: one threadgroup a block.
kernel void resolved_flow_momentum_dot(
    device const float* input [[buffer(0)]], device const uchar* active [[buffer(1)]],
    device const uchar* exists [[buffer(2)]], device const float* face_drag [[buffer(3)]],
    device float* output [[buffer(4)]], constant FlowGridParameters& grid [[buffer(5)]],
    device float* partials [[buffer(6)]], uint index [[thread_position_in_grid]],
    uint local_index [[thread_index_in_threadgroup]],
    uint group_index [[threadgroup_position_in_grid]]) {
  threadgroup float values[flow_reduction_width];
  float product = 0.0f;
  if (index < grid.total_face_count) {
    const float value = momentum_value(input, active, exists, face_drag, index, grid);
    output[index] = value;
    product = value * input[index];
  }
  values[local_index] = product;
  reduce_group(values, local_index);
  if (local_index == 0) {
    partials[group_index] = values[0];
  }
}

kernel void resolved_flow_gradient(device const float* pressure [[buffer(0)]],
                                   device const uchar* fluid [[buffer(1)]],
                                   device const uchar* active [[buffer(2)]],
                                   device float* gradient [[buffer(3)]],
                                   constant FlowGridParameters& grid [[buffer(4)]],
                                   uint index [[thread_position_in_grid]]) {
  if (index < grid.total_face_count) {
    gradient[index] = gradient_value(pressure, fluid, active, index, grid);
  }
}

kernel void resolved_flow_divergence(device const float* velocity [[buffer(0)]],
                                     device const uchar* fluid [[buffer(1)]],
                                     device float* divergence [[buffer(2)]],
                                     constant FlowGridParameters& grid [[buffer(3)]],
                                     device const float* weight [[buffer(4)]],
                                     uint index [[thread_position_in_grid]]) {
  if (index < grid.site_count) {
    divergence[index] = divergence_value(velocity, weight, fluid, index, grid);
  }
}

// The block operator on a vector that holds the faces and then the sites:
// the momentum operator and the pressure gradient at a face, and the scaled
// divergence at a site.
kernel void resolved_flow_block_operator(
    device const float* input [[buffer(0)]], device const uchar* active [[buffer(1)]],
    device const uchar* exists [[buffer(2)]], device const float* face_drag [[buffer(3)]],
    device const uchar* fluid [[buffer(4)]], device float* output [[buffer(5)]],
    constant FlowGridParameters& grid [[buffer(6)]], constant float& continuity_scale [[buffer(7)]],
    device const float* weight [[buffer(8)]], uint index [[thread_position_in_grid]]) {
  const uint faces = grid.total_face_count;
  if (index < faces) {
    output[index] = momentum_value(input, active, exists, face_drag, index, grid) +
                    gradient_value(input + faces, fluid, active, index, grid);
  } else if (index < faces + grid.site_count) {
    output[index] = continuity_scale * divergence_value(input, weight, fluid, index - faces, grid);
  }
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

// Starts a solve from a solution of zero, where the residual is the
// right-hand side, and leaves the block partials of that residual's dot with
// itself.
kernel void flow_pcg_initialize(device const float* right_hand_side [[buffer(0)]],
                                device float* solution [[buffer(1)]],
                                device float* residual [[buffer(2)]],
                                device float* partials [[buffer(3)]],
                                constant uint& count [[buffer(4)]],
                                uint index [[thread_position_in_grid]],
                                uint local_index [[thread_index_in_threadgroup]],
                                uint group_index [[threadgroup_position_in_grid]]) {
  threadgroup float values[flow_reduction_width];
  float product = 0.0f;
  if (index < count) {
    const float value = right_hand_side[index];
    solution[index] = 0.0f;
    residual[index] = value;
    product = value * value;
  }
  values[local_index] = product;
  reduce_group(values, local_index);
  if (local_index == 0) {
    partials[group_index] = values[0];
  }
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

// What a level's seven-point operator L makes of `input` at one site.
inline float pressure_apply_value(device const float* input, device const float* diagonal,
                                  device const float* lower, device const float* upper, uint site,
                                  constant PressureLevelData& level) {
  if (!(diagonal[site] > 0.0f)) {
    return 0.0f;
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
  return value;
}

// output = L input over a level, and with it the block partials of the dot
// of the two: one threadgroup a block.
kernel void pressure_operator_dot(
    device const float* input [[buffer(0)]], device float* output [[buffer(1)]],
    device const float* diagonal [[buffer(2)]], device const float* lower [[buffer(3)]],
    device const float* upper [[buffer(4)]], constant PressureLevelData& level [[buffer(5)]],
    device float* partials [[buffer(6)]], uint site [[thread_position_in_grid]],
    uint local_index [[thread_index_in_threadgroup]],
    uint group_index [[threadgroup_position_in_grid]]) {
  threadgroup float values[flow_reduction_width];
  float product = 0.0f;
  if (site < level.site_count) {
    const float value = pressure_apply_value(input, diagonal, lower, upper, site, level);
    output[site] = value;
    product = value * input[site];
  }
  values[local_index] = product;
  reduce_group(values, local_index);
  if (local_index == 0) {
    partials[group_index] = values[0];
  }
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

// One sweep of damped Jacobi at a site from a correction of zero.
inline float pressure_first_sweep(device const float* sought, device const float* diagonal,
                                  uint site, float weight) {
  return diagonal[site] > 0.0f ? weight * sought[site] / diagonal[site] : 0.0f;
}

// Two sweeps of damped Jacobi on a level from a correction of zero, into
// `next`. The first sweep's value at a site is its right-hand side over its
// diagonal, so the second reads it from those two where it needs it.
kernel void pressure_smooth_pair(device const float* sought [[buffer(0)]],
                                 device float* next [[buffer(1)]],
                                 device const float* diagonal [[buffer(2)]],
                                 device const float* lower [[buffer(3)]],
                                 device const float* upper [[buffer(4)]],
                                 constant PressureLevelData& level [[buffer(5)]],
                                 uint site [[thread_position_in_grid]]) {
  if (site >= level.site_count) {
    return;
  }
  if (!(diagonal[site] > 0.0f)) {
    next[site] = 0.0f;
    return;
  }
  const uint3 at = pressure_coordinate(site, level.dimensions);
  const float first = pressure_first_sweep(sought, diagonal, site, level.weight);
  float value = sought[site] - diagonal[site] * first;
  for (uint axis = 0; axis < 3; ++axis) {
    const uint entry = axis * level.site_count + site;
    if (lower[entry] > 0.0f) {
      uint3 beside = at;
      beside[axis] -= 1;
      value += lower[entry] * pressure_first_sweep(sought, diagonal,
                                                   pressure_site(beside, level.dimensions),
                                                   level.weight);
    }
    if (upper[entry] > 0.0f) {
      uint3 beside = at;
      beside[axis] += 1;
      value += upper[entry] * pressure_first_sweep(sought, diagonal,
                                                   pressure_site(beside, level.dimensions),
                                                   level.weight);
    }
  }
  next[site] = first + level.weight * value / diagonal[site];
}

// One sweep of damped Jacobi at a site of a level, from `correction`.
inline float pressure_sweep(device const float* sought, device const float* correction,
                            device const float* diagonal, device const float* lower,
                            device const float* upper, uint site,
                            constant PressureLevelData& level) {
  if (!(diagonal[site] > 0.0f)) {
    return 0.0f;
  }
  const uint3 at = pressure_coordinate(site, level.dimensions);
  return correction[site] +
         level.weight *
             pressure_residual(sought, correction, diagonal, lower, upper, at, site, level) /
             diagonal[site];
}

// One sweep of damped Jacobi on a level, from `correction` into `next`.
kernel void pressure_smooth(
    device const float* sought [[buffer(0)]], device const float* correction [[buffer(1)]],
    device float* next [[buffer(2)]], device const float* diagonal [[buffer(3)]],
    device const float* lower [[buffer(4)]], device const float* upper [[buffer(5)]],
    constant PressureLevelData& level [[buffer(6)]], uint site [[thread_position_in_grid]]) {
  if (site < level.site_count) {
    next[site] = pressure_sweep(sought, correction, diagonal, lower, upper, site, level);
  }
}

// One sweep of damped Jacobi on a level, and with it the block partials of
// the dot of the right-hand side with what the sweep leaves: one threadgroup
// a block.
kernel void pressure_smooth_dot(
    device const float* sought [[buffer(0)]], device const float* correction [[buffer(1)]],
    device float* next [[buffer(2)]], device const float* diagonal [[buffer(3)]],
    device const float* lower [[buffer(4)]], device const float* upper [[buffer(5)]],
    constant PressureLevelData& level [[buffer(6)]], device float* partials [[buffer(7)]],
    uint site [[thread_position_in_grid]], uint local_index [[thread_index_in_threadgroup]],
    uint group_index [[threadgroup_position_in_grid]]) {
  threadgroup float values[flow_reduction_width];
  float product = 0.0f;
  if (site < level.site_count) {
    const float value = pressure_sweep(sought, correction, diagonal, lower, upper, site, level);
    next[site] = value;
    product = value * sought[site];
  }
  values[local_index] = product;
  reduce_group(values, local_index);
  if (local_index == 0) {
    partials[group_index] = values[0];
  }
}

// A site's correction with that of the coarse site that joins it added.
inline float pressure_prolonged(device const float* correction, device const float* coarse,
                                uint3 at, constant PressureLevelData& level) {
  const uint3 parent = uint3((at.x + level.halved.x * level.shift.x) >> level.halved.x,
                             (at.y + level.halved.y * level.shift.y) >> level.halved.y,
                             (at.z + level.halved.z * level.shift.z) >> level.halved.z);
  return correction[pressure_site(at, level.dimensions)] +
         coarse[pressure_site(parent, level.coarse_dimensions)];
}

// Adds to a level's correction that of the next level, and takes one sweep
// of damped Jacobi from the sum into `next`. A weight joins only sites of
// the operator, so the sum is read wherever a weight leads.
kernel void pressure_prolong_smooth(
    device const float* sought [[buffer(0)]], device const float* correction [[buffer(1)]],
    device const float* coarse [[buffer(2)]], device float* next [[buffer(3)]],
    device const float* diagonal [[buffer(4)]], device const float* lower [[buffer(5)]],
    device const float* upper [[buffer(6)]], constant PressureLevelData& level [[buffer(7)]],
    uint site [[thread_position_in_grid]]) {
  if (site >= level.site_count) {
    return;
  }
  if (!(diagonal[site] > 0.0f)) {
    next[site] = 0.0f;
    return;
  }
  const uint3 at = pressure_coordinate(site, level.dimensions);
  const float own = pressure_prolonged(correction, coarse, at, level);
  float value = sought[site] - diagonal[site] * own;
  for (uint axis = 0; axis < 3; ++axis) {
    const uint entry = axis * level.site_count + site;
    if (lower[entry] > 0.0f) {
      uint3 beside = at;
      beside[axis] -= 1;
      value += lower[entry] * pressure_prolonged(correction, coarse, beside, level);
    }
    if (upper[entry] > 0.0f) {
      uint3 beside = at;
      beside[axis] += 1;
      value += upper[entry] * pressure_prolonged(correction, coarse, beside, level);
    }
  }
  next[site] = own + level.weight * value / diagonal[site];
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
  reduce_group(values, local_index);
  if (local_index == 0) {
    partials[group_index] = values[0];
  }
}

// One thread's share of the block partials of a dot product: a run of them
// added in order, with a running compensation for what each addition rounds
// off.
inline float partial_share(device const float* partials, uint block_count, uint local_index) {
  const uint width = (block_count + flow_reduction_width - 1u) / flow_reduction_width;
  const uint first = min(block_count, local_index * width);
  const uint last = min(block_count, first + width);
  float sum = 0.0f;
  float lost = 0.0f;
  for (uint block = first; block < last; ++block) {
    const float term = partials[block] - lost;
    const float next = sum + term;
    lost = (next - sum) - term;
    sum = next;
  }
  return sum;
}

// Adds the block partials of a dot product, one threadgroup for them all,
// and keeps the sum among a solve's scalars.
kernel void flow_partial_reduce(device const float* partials [[buffer(0)]],
                                device float* scalars [[buffer(1)]],
                                constant uint& block_count [[buffer(2)]],
                                constant uint& place [[buffer(3)]],
                                uint local_index [[thread_index_in_threadgroup]]) {
  threadgroup float values[flow_reduction_width];
  values[local_index] = partial_share(partials, block_count, local_index);
  reduce_group(values, local_index);
  if (local_index == 0) {
    scalars[place] = values[0];
  }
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

// Begins a solve from the block partials of r . r and of r . z: the residual
// it is to reach, a first direction of z, and a solve of a zero right-hand
// side stopped before it starts. One threadgroup.
kernel void flow_pcg_begin(device float* scalars [[buffer(0)]], device uint* counters [[buffer(1)]],
                           constant float& tolerance_squared [[buffer(2)]],
                           device const float* residual_partials [[buffer(3)]],
                           device const float* weighed_partials [[buffer(4)]],
                           constant uint& residual_blocks [[buffer(5)]],
                           constant uint& weighed_blocks [[buffer(6)]],
                           uint local_index [[thread_index_in_threadgroup]]) {
  threadgroup float values[flow_reduction_width];
  values[local_index] = partial_share(residual_partials, residual_blocks, local_index);
  reduce_group(values, local_index);
  float start = 0.0f;
  if (local_index == 0) {
    start = values[0];
  }
  threadgroup_barrier(mem_flags::mem_threadgroup);
  values[local_index] = partial_share(weighed_partials, weighed_blocks, local_index);
  reduce_group(values, local_index);
  if (local_index != 0) {
    return;
  }
  scalars[flow_residual_squared] = start;
  scalars[flow_rho] = values[0];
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

// Begins an iteration: the curvature from the block partials the operator
// left, and the step length from it. A solve that has stopped takes a step
// of no length, which changes nothing. One threadgroup.
kernel void flow_pcg_step_length(device float* scalars [[buffer(0)]],
                                 device uint* counters [[buffer(1)]],
                                 device const float* partials [[buffer(2)]],
                                 constant uint& block_count [[buffer(3)]],
                                 uint local_index [[thread_index_in_threadgroup]]) {
  threadgroup float values[flow_reduction_width];
  values[local_index] = partial_share(partials, block_count, local_index);
  reduce_group(values, local_index);
  if (local_index != 0) {
    return;
  }
  scalars[flow_alpha] = 0.0f;
  if (counters[flow_stopped] != 0u) {
    return;
  }
  counters[flow_iterations] += 1u;
  const float curvature = values[0];
  scalars[flow_curvature] = curvature;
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

// x += alpha p and r -= alpha A p, with the step length the solve holds, and
// with them the block partials of the residual's dot with itself: one
// threadgroup a block.
kernel void flow_pcg_step(device float* solution [[buffer(0)]],
                          device float* residual [[buffer(1)]],
                          device const float* direction [[buffer(2)]],
                          device const float* transformed [[buffer(3)]],
                          device const float* scalars [[buffer(4)]],
                          constant uint& count [[buffer(5)]], device float* partials [[buffer(6)]],
                          uint index [[thread_position_in_grid]],
                          uint local_index [[thread_index_in_threadgroup]],
                          uint group_index [[threadgroup_position_in_grid]]) {
  threadgroup float values[flow_reduction_width];
  const float alpha = scalars[flow_alpha];
  float product = 0.0f;
  if (index < count) {
    float value = residual[index];
    if (alpha != 0.0f) {
      solution[index] += alpha * direction[index];
      value -= alpha * transformed[index];
      residual[index] = value;
    }
    product = value * value;
  }
  values[local_index] = product;
  reduce_group(values, local_index);
  if (local_index == 0) {
    partials[group_index] = values[0];
  }
}

// Ends an iteration from the block partials of r . r and of r . z: the solve
// stops if its residual has reached what it was to reach, and otherwise
// takes the weight of its next direction. One threadgroup.
kernel void flow_pcg_step_weight(device float* scalars [[buffer(0)]],
                                 device uint* counters [[buffer(1)]],
                                 device const float* residual_partials [[buffer(2)]],
                                 device const float* weighed_partials [[buffer(3)]],
                                 constant uint& residual_blocks [[buffer(4)]],
                                 constant uint& weighed_blocks [[buffer(5)]],
                                 uint local_index [[thread_index_in_threadgroup]]) {
  threadgroup float values[flow_reduction_width];
  values[local_index] = partial_share(residual_partials, residual_blocks, local_index);
  reduce_group(values, local_index);
  float residual = 0.0f;
  if (local_index == 0) {
    residual = values[0];
  }
  threadgroup_barrier(mem_flags::mem_threadgroup);
  values[local_index] = partial_share(weighed_partials, weighed_blocks, local_index);
  reduce_group(values, local_index);
  if (local_index != 0 || counters[flow_stopped] != 0u) {
    return;
  }
  const float next = values[0];
  scalars[flow_residual_squared] = residual;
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

// p = z + beta p with the weight the solve holds, unless it has stopped. A
// weight of zero, as a solve begins with, takes z alone.
kernel void flow_pcg_turn(device const float* preconditioned [[buffer(0)]],
                          device float* direction [[buffer(1)]],
                          device const float* scalars [[buffer(2)]],
                          device const uint* counters [[buffer(3)]],
                          constant uint& count [[buffer(4)]],
                          uint index [[thread_position_in_grid]]) {
  if (index >= count || counters[flow_stopped] != 0u) {
    return;
  }
  const float beta = scalars[flow_beta];
  direction[index] =
      beta == 0.0f ? preconditioned[index] : preconditioned[index] + beta * direction[index];
}

// target -= scalars[place] * source, and with it the block partials of the
// dot of what that leaves with `next`, or with itself where `self` is set:
// one threadgroup a block.
kernel void flow_vector_project_dot(
    device const float* source [[buffer(0)]], device float* target [[buffer(1)]],
    device const float* next [[buffer(2)]], device const float* scalars [[buffer(3)]],
    constant uint& place [[buffer(4)]], constant uint& count [[buffer(5)]],
    constant uint& self [[buffer(6)]], device float* partials [[buffer(7)]],
    uint index [[thread_position_in_grid]], uint local_index [[thread_index_in_threadgroup]],
    uint group_index [[threadgroup_position_in_grid]]) {
  threadgroup float values[flow_reduction_width];
  float product = 0.0f;
  if (index < count) {
    const float value = target[index] - scalars[place] * source[index];
    target[index] = value;
    product = value * (self != 0u ? value : next[index]);
  }
  values[local_index] = product;
  reduce_group(values, local_index);
  if (local_index == 0) {
    partials[group_index] = values[0];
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
// periodic, and it stands half a spacing from the site's center. Where
// `reach` is positive it is the distance of a solid wall from the site's
// center, over which the whole velocity falls to zero.
kernel void resolved_flow_wall_shear(device const float* velocity [[buffer(0)]],
                                     device const uchar* fluid [[buffer(1)]],
                                     device float* shear [[buffer(2)]],
                                     constant FlowGridParameters& grid [[buffer(3)]],
                                     constant WallShearData& data [[buffer(4)]],
                                     device const float* reach [[buffer(5)]],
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
      if (inside && reach[index] > 0.0f) {
        largest = max(largest, data.viscosity * sqrt(dot(here, here)) / reach[index]);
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

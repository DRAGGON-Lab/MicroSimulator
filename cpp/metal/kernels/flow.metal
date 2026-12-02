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

kernel void flow_pcg_update(device float* solution [[buffer(0)]],
                            device float* residual [[buffer(1)]],
                            device const float* direction [[buffer(2)]],
                            device const float* transformed [[buffer(3)]],
                            constant float& alpha [[buffer(4)]], constant uint& count [[buffer(5)]],
                            uint index [[thread_position_in_grid]]) {
  if (index < count) {
    solution[index] += alpha * direction[index];
    residual[index] -= alpha * transformed[index];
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

kernel void flow_pcg_direction(device const float* preconditioned [[buffer(0)]],
                               device float* direction [[buffer(1)]],
                               constant float& beta [[buffer(2)]],
                               constant uint& count [[buffer(3)]],
                               uint index [[thread_position_in_grid]]) {
  if (index < count) {
    direction[index] = preconditioned[index] + beta * direction[index];
  }
}

kernel void flow_vector_negate(device const float* input [[buffer(0)]],
                               device float* output [[buffer(1)]],
                               constant uint& count [[buffer(2)]],
                               uint index [[thread_position_in_grid]]) {
  if (index < count) {
    output[index] = -input[index];
  }
}

kernel void flow_vector_zero(device float* output [[buffer(0)]], constant uint& count [[buffer(1)]],
                             uint index [[thread_position_in_grid]]) {
  if (index < count) {
    output[index] = 0.0f;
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
  float sum = 0.0f;
  for (uint i = 0; i <= level.halved.x; ++i) {
    for (uint j = 0; j <= level.halved.y; ++j) {
      for (uint k = 0; k <= level.halved.z; ++k) {
        const uint3 child = uint3((at.x << level.halved.x) + i, (at.y << level.halved.y) + j,
                                  (at.z << level.halved.z) + k);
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
  const uint3 parent =
      uint3(at.x >> level.halved.x, at.y >> level.halved.y, at.z >> level.halved.z);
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

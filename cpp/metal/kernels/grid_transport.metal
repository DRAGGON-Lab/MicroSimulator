// Grid geometry and transport helpers shared by the signal and coupled-rate
// kernels. A Metal library is compiled from source at runtime, with no include
// path, so this fragment is concatenated ahead of each kernel source at build
// time rather than included by it.

uint site_index(GridShape shape, uint x, uint y, uint z) {
  return x * shape.y * shape.z + y * shape.z + z;
}

float grid_level(device const float* levels, GridShape shape, uint signal, uint x, uint y, uint z) {
  return levels[signal * shape.sites + site_index(shape, x, y, z)];
}

// The exterior stencil value beyond a boundary site: what the reservoir there
// holds or, unless `whole`, its change over a step, which is none.
float exterior_value(constant uint* boundary_kinds, device const float* fixed_values, bool whole,
                     uint face, uint plane, uint signal, uint signal_count, float current) {
  if (boundary_kinds[face] == 0u) {
    return current;
  }
  if (!whole) {
    return 0.0f;
  }
  uint offset = boundary_kinds[6u + face];
  if (offset == 0u) {
    return fixed_values[face * signal_count + signal];
  }
  return fixed_values[offset + plane * signal_count + signal];
}

// What the van Leer scheme adds to the upwind site's concentration at a face:
// half the limited slope, 0.5 * psi(r) * ahead with r = behind / ahead and
// psi(r) = (r + |r|) / (1 + |r|), where `behind` is the upwind site's level
// less that of the site beyond it, and `ahead` the downwind site's less the
// upwind site's. It is zero at an extremum, where the two disagree in sign.
float van_leer_increment(float behind, float ahead) {
  return behind * ahead > 0.0f ? behind * ahead / (behind + ahead) : 0.0f;
}

// The difference of two levels once `change` is added to `levels`, from
// differences, so that its rounding does not grow with the levels.
float changed_difference(device const float* levels, device const float* change, uint of,
                         uint from) {
  return (levels[of] - levels[from]) + (change[of] - change[from]);
}

// The limited corrections to the advective fluxes through a site's two faces
// on one axis, as the upper face's less the lower face's, once `change` is
// added to `levels`. A face takes a correction only when its upwind site, its
// downwind site and the site two upwind are all fluid sites of the grid joined
// by open faces; otherwise it keeps the upwind flux. `index` is the site's
// level and `site` its place in the grid.
float van_leer_correction(device const float* levels, device const float* change,
                          device const uchar* obstacles, GridShape shape, uint index, uint site,
                          uint3 coordinate, uint axis, bool closed_lower, bool closed_upper,
                          float lower_velocity, float upper_velocity) {
  uint count = uint3(shape.x, shape.y, shape.z)[axis];
  uint stride = uint3(shape.y * shape.z, shape.z, 1u)[axis];
  uint along = coordinate[axis];
  bool lower_site = !closed_lower && along > 0u;
  bool upper_site = !closed_upper && along + 1u < count;
  float below = lower_site ? changed_difference(levels, change, index, index - stride) : 0.0f;
  float above = upper_site ? changed_difference(levels, change, index + stride, index) : 0.0f;
  float lower_correction = 0.0f;
  float upper_correction = 0.0f;
  if (lower_site) {
    if (lower_velocity >= 0.0f) {
      if (along >= 2u && obstacles[site - 2u * stride] == 0u) {
        float beyond = changed_difference(levels, change, index - stride, index - 2u * stride);
        lower_correction = lower_velocity * van_leer_increment(beyond, below);
      }
    } else if (upper_site) {
      lower_correction = lower_velocity * van_leer_increment(-above, -below);
    }
  }
  if (upper_site) {
    if (upper_velocity >= 0.0f) {
      if (lower_site) {
        upper_correction = upper_velocity * van_leer_increment(below, above);
      }
    } else if (along + 2u < count && obstacles[site + 2u * stride] == 0u) {
      float beyond = changed_difference(levels, change, index + 2u * stride, index + stride);
      upper_correction = upper_velocity * van_leer_increment(-beyond, -above);
    }
  }
  return upper_correction - lower_correction;
}

// Whether each of a site's six faces is closed to transport, and the velocity
// it carries. A face is closed by a no-flux boundary or by a solid neighbour.
struct GridFaceState {
  bool3 closed_lower;
  bool3 closed_upper;
  float lower[3];
  float upper[3];
};

GridFaceState grid_face_state(GridShape shape, constant uint* boundary_kinds,
                              device const uchar* obstacles, device const float* x_faces,
                              device const float* y_faces, device const float* z_faces,
                              uint has_velocity_field, uint x, uint y, uint z) {
  GridFaceState faces;
  faces.closed_lower.x =
      x == 0u ? boundary_kinds[0] == 0u : obstacles[site_index(shape, x - 1u, y, z)] != 0u;
  faces.closed_upper.x = x + 1u == shape.x ? boundary_kinds[1] == 0u
                                           : obstacles[site_index(shape, x + 1u, y, z)] != 0u;
  faces.closed_lower.y =
      y == 0u ? boundary_kinds[2] == 0u : obstacles[site_index(shape, x, y - 1u, z)] != 0u;
  faces.closed_upper.y = y + 1u == shape.y ? boundary_kinds[3] == 0u
                                           : obstacles[site_index(shape, x, y + 1u, z)] != 0u;
  faces.closed_lower.z =
      z == 0u ? boundary_kinds[4] == 0u : obstacles[site_index(shape, x, y, z - 1u)] != 0u;
  faces.closed_upper.z = z + 1u == shape.z ? boundary_kinds[5] == 0u
                                           : obstacles[site_index(shape, x, y, z + 1u)] != 0u;
  if (has_velocity_field != 0u) {
    faces.lower[0] = x_faces[x * shape.y * shape.z + y * shape.z + z];
    faces.upper[0] = x_faces[(x + 1u) * shape.y * shape.z + y * shape.z + z];
    faces.lower[1] = y_faces[x * (shape.y + 1u) * shape.z + y * shape.z + z];
    faces.upper[1] = y_faces[x * (shape.y + 1u) * shape.z + (y + 1u) * shape.z + z];
    faces.lower[2] = z_faces[x * shape.y * (shape.z + 1u) + y * (shape.z + 1u) + z];
    faces.upper[2] = z_faces[x * shape.y * (shape.z + 1u) + y * (shape.z + 1u) + z + 1u];
  } else {
    for (uint axis = 0; axis < 3u; ++axis) {
      faces.lower[axis] = 0.0f;
      faces.upper[axis] = 0.0f;
    }
  }
  return faces;
}

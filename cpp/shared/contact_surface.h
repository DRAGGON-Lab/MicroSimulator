// Native slip stages. Only the vector constructors and address spaces differ.
#if defined(__METAL_VERSION__)
#define MS_STAGE inline
#define MS_BIND constant
#define MS_VEC float3
#define MS_LOCAL thread
#elif defined(__CUDACC__)
#define MS_STAGE __device__ inline
#define MS_BIND const
#define MS_VEC float3
#define MS_LOCAL
#else
#define MS_STAGE inline
#define MS_BIND const
#define MS_VEC Vec3f
#define MS_LOCAL
#endif

MS_STAGE MS_VEC step_xyz(float4 x) {
  MS_VEC v = {x.x, x.y, x.z};
  return v;
}

MS_STAGE void step_slip_begin(uint index, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (index != 0 || step_gated(b)) return;
  if (p.slip_iteration == 0) b.status[MS_STEP_PRIMARY] = b.status[MS_STEP_ROWS];
  b.status[MS_STEP_SLIP_CHANGED] = 0;
}

// Condense walls carrying an initial load. A contact closing from a
// positive gap stays in the global unilateral solve.
MS_STAGE bool step_local_wall(ContactRowData row, ContactStepParams p) {
  return row.kind == MS_ROW_NORMAL && row.second_slot == MS_STEP_NO_SECOND &&
         p.surface_friction > 0 && row.first_angular.w < 0;
}

// Use the solved reaction, including contributions from the other constraints.
// Two parallel rods can have more than one loaded point under the same key.
MS_STAGE void step_slip_count(uint r, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (step_gated(b) || r >= b.status[MS_STEP_PRIMARY]) return;
  ContactRowData row = b.rows[r];
  b.slip_counts[r] = 0;
  if (row.kind != MS_ROW_NORMAL && row.kind != MS_ROW_ROOF) return;
  float n = b.multipliers[r];
  // Rigid wall rows with a local response are eliminated together with
  // their two tangent rows. Recover their normal reaction at the solved
  // motion. A change of active set requires a new solve.
  if (step_local_wall(row, p)) {
    float gap = row.first_angular.w;
    if (p.slip_iteration)
      gap +=
          p.dt * contact_side_rate(row.first_linear, row.first_angular, b.response[row.first_slot]);
    n = gap < 0 ? -gap / row.second_angular.w : 0;
    b.multipliers[r] = n;
  }
  float resistance = 0;
  if (n > 0 && row.second_slot == MS_STEP_NO_SECOND) {
    float full = b.base_centers[row.first_slot].w + 2.0f * b.base_axes[row.first_slot].w;
    resistance = 0.5f * (row.kind == MS_ROW_ROOF ? p.roof_friction : p.surface_friction) * full * n;
  } else if (n > 0 && p.pair_resistance > 0) {
    uint loaded = 0;
    uint4 key = b.keys[r];
    for (uint i = b.keyed_offsets[key.x]; i < b.keyed_offsets[key.x + 1u]; ++i) {
      uint other = b.keyed_rows[i];
      if (other < b.status[MS_STEP_PRIMARY] && step_same_key(key, b.keys[other]) &&
          b.multipliers[other] > 0)
        ++loaded;
    }
    if (loaded > 0) resistance = p.pair_resistance / float(loaded);
  }
  float previous = p.slip_iteration == 0 ? 0.0f : b.slip_points[r].w;
  float delta = resistance - previous;
  if (delta < 0) delta = -delta;
  // At small loads the fluid still resists the cell. Measure convergence
  // relative to total drag, and always resolve a change in contact set.
  float fluid = row.second_slot == MS_STEP_NO_SECOND ? b.fluid_drag[row.first_slot].x : 0;
  if ((previous > 0) != (resistance > 0) ||
      delta > 0.0005f * (resistance + previous + 2.0f * fluid))
    step_raise(b, MS_STEP_SLIP_CHANGED, 1.0f);
  b.slip_points[r].w = resistance;
  b.slip_counts[r] = resistance > 0 && row.second_slot != MS_STEP_NO_SECOND ? 2u : 0u;
}

MS_STAGE void step_tangent_side(float4 center, float4 axis, float coordinate, MS_VEC point,
                                MS_VEC d, MS_LOCAL float4& linear, MS_LOCAL float4& angular) {
  MS_VEC moment = cross(point - step_xyz(center), d);
  linear.x = d.x;
  linear.y = d.y;
  linear.z = d.z;
  linear.w = -coordinate * dot(step_xyz(axis), d);
  angular.x = moment.x;
  angular.y = moment.y;
  angular.z = moment.z;
}

MS_STAGE MS_VEC step_tangent(MS_VEC n) {
  MS_VEC seed = {1, 0, 0};
  if (n.x * n.x > 0.5f) {
    seed.x = 0;
    seed.y = 1;
  }
  MS_VEC tangent = cross(n, seed);
  return tangent / length(tangent);
}

#if defined(__METAL_VERSION__)
#define MS_ROOT sqrt
#elif defined(__CUDACC__)
#define MS_ROOT sqrtf
#else
#define MS_ROOT std::sqrt
#endif

// Incremental QR keeps the small fluid resistance in the directions where
// a large wall traction does no work. Never form the normal equations.
MS_STAGE void drag_add(MS_LOCAL WallDrag& w, MS_LOCAL float* row) {
  if (!w.fixed) {
    for (uint i = 0; i < 6; ++i) {
      if (row[i] == 0) continue;
      float a = w.r[i][i], d = row[i];
      float h = MS_ROOT(a * a + d * d);
      float cosine = a / h, sine = d / h;
      w.r[i][i] = h;
      for (uint j = i + 1; j < 7; ++j) {
        float v = w.r[i][j];
        w.r[i][j] = cosine * v + sine * row[j];
        row[j] = cosine * row[j] - sine * v;
      }
    }
  }
  w.axial += row[6] * row[6];
}

MS_STAGE void drag_fluid(MS_LOCAL WallDrag& w, float4 axis, float4 drift, uint start, float along,
                         float across) {
  float a[3] = {axis.x, axis.y, axis.z};
  float v[3] = {drift.x, drift.y, drift.z};
  float speed = a[0] * v[0] + a[1] * v[1] + a[2] * v[2];
  for (uint i = 0; i < 3; ++i) {
    w.drive[start + i] = across * v[i] + (along - across) * speed * a[i];
    float row[7] = {};
    for (uint j = 0; j < 3; ++j) row[start + j] = (MS_ROOT(along) - MS_ROOT(across)) * a[i] * a[j];
    row[start + i] += MS_ROOT(across);
    drag_add(w, row);
  }
}

MS_STAGE void step_wall_drag(uint cell, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (cell >= p.cell_count || step_gated(b)) return;
  WallDrag w = {};
  w.fixed = b.fixed_cells[cell];
  for (uint i = b.keyed_offsets[cell]; i < b.keyed_offsets[cell + 1]; ++i) {
    uint r = b.keyed_rows[i];
    if (r >= b.status[MS_STEP_PRIMARY]) continue;
    ContactRowData row = b.rows[r];
    if (row.second_slot != MS_STEP_NO_SECOND ||
        (row.kind != MS_ROW_NORMAL && row.kind != MS_ROW_ROOF))
      continue;
    float4 point = b.slip_points[r];
    bool local_wall = step_local_wall(row, p);
    if (local_wall) {
      b.rows[r].upper = 0;
      b.multipliers[r] = 0;
    }
    if (!(point.w > 0)) continue;
    float4 axis = b.base_axes[cell];
    if (!w.active && !w.fixed) {
      float4 fluid = b.fluid_drag[cell];
      drag_fluid(w, axis, b.bodies[cell].drift_linear, 0, fluid.x, fluid.y);
      drag_fluid(w, axis, b.bodies[cell].drift_angular, 3, fluid.z, fluid.w);
    }
    w.active = 1;
    if (local_wall) {
      float4 f = row.first_linear, t = row.first_angular;
      float factor[7] = {f.x, f.y, f.z, t.x, t.y, t.z, f.w};
      float normal = -t.w / row.second_angular.w;
      for (uint k = 0; k < 6; ++k) w.drive[k] += normal * factor[k];
      w.bias += normal * f.w;
      for (uint k = 0; k < 7; ++k) factor[k] *= MS_ROOT(p.dt / row.second_angular.w);
      drag_add(w, factor);
    }
    MS_VEC n = step_xyz(row.first_linear);
    MS_VEC tangent = step_tangent(n);
    for (uint j = 0; j < 2; ++j) {
      MS_VEC d = j == 0 ? tangent : cross(n, tangent);
      float4 f = {}, t = {};
      step_tangent_side(b.base_centers[cell], axis, row.first_coordinate, step_xyz(point), d, f, t);
      float factor[7] = {f.x, f.y, f.z, t.x, t.y, t.z, f.w};
      for (uint k = 0; k < 7; ++k) factor[k] *= MS_ROOT(point.w);
      drag_add(w, factor);
    }
  }
  b.bodies[cell].wall = w;
}
#undef MS_ROOT

// Construct a deterministic orthonormal frame. Each row uses one physical
// point on both bodies, so common rigid motion does no work.
MS_STAGE void step_slip_build(uint r, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (step_gated(b) || r >= b.status[MS_STEP_PRIMARY] || !b.slip_counts[r]) return;
  ContactRowData normal = b.rows[r];
  MS_VEC n = step_xyz(normal.first_linear);
  MS_VEC tangent = step_tangent(n);
  float4 point = b.slip_points[r];
  uint start = b.status[MS_STEP_PRIMARY] + b.slip_ends[r] - 2u;
  for (uint j = 0; j < 2; ++j) {
    MS_VEC d = j == 0 ? tangent : cross(n, tangent);
    ContactRowData row = {};
    row.kind = MS_ROW_TANGENT;
    row.block = r;
    row.lower = -INFINITY;
    row.upper = INFINITY;
    row.first_slot = normal.first_slot;
    row.second_slot = normal.second_slot;
    uint a = row.first_slot;
    step_tangent_side(b.base_centers[a], b.base_axes[a], normal.first_coordinate, step_xyz(point),
                      d, row.first_linear, row.first_angular);
    if (row.second_slot != MS_STEP_NO_SECOND) {
      uint c = row.second_slot;
      step_tangent_side(b.base_centers[c], b.base_axes[c], normal.second_coordinate,
                        step_xyz(point), d * -1.0f, row.second_linear, row.second_angular);
    }
    row.second_angular.w = p.dt / point.w;
    uint at = start + j;
    b.rows[at] = row;
    uint4 key = b.keys[r];
    key.y += 4u + 2u * j;
    b.keys[at] = key;
    b.multipliers[at] = 0;
  }
}

MS_STAGE void step_slip_commit(uint index, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  (void)p;
  if (index == 0 && !step_gated(b))
    b.status[MS_STEP_ROWS] = b.status[MS_STEP_PRIMARY] + b.status[MS_STEP_TANGENTS];
}

#if !defined(__METAL_VERSION__)
#include "shared/contact_events.h"
#endif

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

// Use the solved reaction, including contributions from the other constraints.
// Two parallel rods can have more than one loaded point under the same key.
MS_STAGE void step_slip_count(uint r, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (step_gated(b) || r >= b.status[MS_STEP_PRIMARY]) return;
  ContactRowData row = b.rows[r];
  b.slip_counts[r] = 0;
  if (row.kind != MS_ROW_NORMAL && row.kind != MS_ROW_ROOF) return;
  float n = b.multipliers[r];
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
  if (delta > 0.0005f * (resistance + previous)) step_raise(b, MS_STEP_SLIP_CHANGED, 1.0f);
  b.slip_points[r].w = resistance;
  b.slip_counts[r] = resistance > 0 ? 2u : 0u;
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

// Construct a deterministic orthonormal frame. Each row uses one physical
// point on both bodies, so common rigid motion does no work.
MS_STAGE void step_slip_build(uint r, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (step_gated(b) || r >= b.status[MS_STEP_PRIMARY] || !b.slip_counts[r]) return;
  ContactRowData normal = b.rows[r];
  MS_VEC n = step_xyz(normal.first_linear);
  MS_VEC seed = {1, 0, 0};
  if (n.x * n.x > 0.5f) {
    seed.x = 0;
    seed.y = 1;
  }
  MS_VEC tangent = cross(n, seed);
  tangent = tangent / length(tangent);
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

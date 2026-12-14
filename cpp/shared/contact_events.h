// Included after contact_surface.h on each backend. The accepted table is
// read-only until the solver accepts both the motion and its event time.
#if defined(__METAL_VERSION__)
#define MS_LOG log
#define MS_EXP exp
#elif defined(__CUDACC__)
#define MS_LOG logf
#define MS_EXP expf
#else
#define MS_LOG std::log
#define MS_EXP std::exp
#endif

MS_STAGE ulong group_mix(ulong x) {
  x += 0x9e3779b97f4a7c15UL;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9UL;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebUL;
  return x ^ (x >> 31);
}

// Counter-based draws. The midpoint of a 23-bit bin is strictly in (0,1)
// even after conversion to a single-precision float.
MS_STAGE float group_threshold(MS_BIND ContactStepBindings& b, ContactStepParams p, ContactGroup g,
                               bool binding) {
  ulong key = group_mix(group_mix(p.link_seed) ^ b.ids[g.slot]);
  key = group_mix(group_mix(key ^ g.stream) ^ ulong((g.pole > 0 ? 2u : 0u) + (binding ? 1u : 0u)));
  ulong draw = group_mix(key ^ (binding ? g.bindings : g.releases));
  return -MS_LOG((float(uint(draw >> 41)) + 0.5f) * (1.0f / 8388608.0f));
}

MS_STAGE MS_VEC group_tip(float4 center, float4 axis, float pole) {
  return step_xyz(center) + step_xyz(axis) * (0.5f * pole * center.w);
}

// Use the same pole displacement in the solve, rupture and recruitment.
// Subtract the nearby anchor before adding the arm. Its low part retains
// extensions smaller than one ulp of the world coordinate.
MS_STAGE MS_VEC group_displacement(float4 center, float4 axis, ContactGroup g) {
  MS_VEC arm = step_xyz(axis) * (0.5f * g.pole * center.w);
  return ((step_xyz(center) - step_xyz(g.point)) + arm) - step_xyz(g.point_residual);
}

MS_STAGE float group_extension(float4 center, float4 axis, ContactGroup g) {
  return length(group_displacement(center, axis, g));
}

MS_STAGE void step_group_prepare(uint i, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (i >= p.group_count) return;
  ContactGroup g = b.groups[i];
  // A prescribed jump (e.g. division) can rupture a spring instantaneously.
  if (g.count) {
    if (group_extension(b.base_centers[g.slot], b.base_axes[g.slot], g) * p.stiffness >=
        p.link_strength) {
      g.point.w = float(g.count) * p.link_strength;
      g.count = 0;
      g.clocks.z = g.clocks.w = 0;
      ++g.releases;
    }
  }
  b.trial_groups[i] = g;
  b.group_counts[i] = g.count > 0 ? 1u : 0u;
}

MS_STAGE void step_group_pack(uint i, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (i >= p.group_count || !b.group_counts[i]) return;
  ContactGroup g = b.trial_groups[i];
  ContactLinkData link = {};
  link.group = i;
  MS_VEC displacement = group_displacement(b.base_centers[g.slot], b.base_axes[g.slot], g);
  link.offset.x = -displacement.x;
  link.offset.y = -displacement.y;
  link.offset.z = -displacement.z;
  link.slot = g.slot;
  link.pole = g.pole;
  link.compliance = 1.0f / (float(g.count) * p.stiffness);
  link.lower = -float(g.count) * p.link_strength;
  b.links[b.group_ends[i] - 1u] = link;
}

// Interior faces are independent supports, even when another face is
// nearer. Use the same clearances and order as external_container_faces.
// Solid obstacles keep their finite nearest-surface distance.
MS_STAGE float group_gap(MS_VEC tip, ExternalConstraint wall, uint face, float radius,
                         ContactStepParams p) {
  if (wall.allowed_region != region_outside) {
    MS_VEC delta = tip - step_xyz(wall.geometry);
    if (wall.kind == constraint_box) {
      float offset = face < 2u ? delta.x : (face < 4u ? delta.y : delta.z);
      float extent =
          face < 2u ? wall.parameters.x : (face < 4u ? wall.parameters.y : wall.parameters.z);
      return extent + (face % 2u == 0u ? offset : -offset) - radius - p.reach;
    }
    if (wall.kind == constraint_cylinder) {
      if (face == 0u) {
        delta.z = 0;
        return wall.geometry.w - length(delta) - radius - p.reach;
      }
      return wall.parameters.x + (face == 1u ? delta.z : -delta.z) - radius - p.reach;
    }
  }
  float d = external_surface(tip, wall, p.constraint_degeneracy).signed_distance;
  return (wall.kind == constraint_plane || wall.allowed_region == region_outside ? d : -d) -
         radius - p.reach;
}

// Interpolate the portion of a trial within reach. The earliest event
// across all groups limits the next trial, using one atomic maximum.
// Re-solving restores the original clocks and recomputes force and reach.
MS_STAGE void step_group_trial(uint i, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (i >= p.group_count || step_gated(b) || b.status[MS_STEP_OVERLAPPING]) return;
  ContactGroup g = b.trial_groups[i];
  MS_VEC start = group_tip(b.base_centers[g.slot], b.base_axes[g.slot], g.pole);
  MS_VEC end = group_tip(b.trial_centers[g.slot], b.trial_axes[g.slot], g.pole);
  float4 c = g.clocks;
  // A localized retry can land just below the threshold from rounding.
  // Resolve both sides of the endpoint with the same relative tolerance.
  const float event_tolerance = 1.0e-5f;
  float crossing = 2;
  bool rupture = false;
  bool release = false;
  bool recruit = false;
  if (g.count) {
    uint first = b.status[MS_STEP_LINK_ROWS] + 3u * (b.group_ends[i] - 1u);
    MS_VEC f = {b.multipliers[first], b.multipliers[first + 1], b.multipliers[first + 2]};
    g.point.w = length(f);
    float initial = group_extension(b.base_centers[g.slot], b.base_axes[g.slot], g) * p.stiffness;
    float final_force = g.point.w / float(g.count);
    // A warm start can be within the gap tolerance of the projected force
    // while extension has already crossed the strength. Use the actual
    // endpoint too, and localize this constitutive discontinuity.
    float unbounded =
        group_extension(b.trial_centers[g.slot], b.trial_axes[g.slot], g) * p.stiffness;
    if (unbounded >= p.link_strength || final_force >= 0.999999f * p.link_strength) {
      rupture = true;
      crossing = unbounded - p.link_strength > 0.00001f * p.link_strength
                     ? (p.link_strength - initial) / (unbounded - initial)
                     : 1;
    }
    if (p.unbinding_rate > 0) {
      if (c.w == 0) c.w = group_threshold(b, p, g, false);
      float exponent = p.force_scale > 0 ? 0.5f * (initial + final_force) / p.force_scale : 0;
      float amount = p.dt * float(g.count) * p.unbinding_rate * MS_EXP(exponent);
      // If the stored hazard would round up to the threshold, commit
      // the event at this endpoint. A later retry would have zero duration.
      if (amount > 0 && (c.z + amount >= c.w || c.w - c.z <= amount * (1.0f + event_tolerance))) {
        float fraction = (c.w - c.z) / amount;
        if (fraction < crossing) {
          crossing = fraction;
          release = true;
        }
      }
      c.z += amount;
    }
  }
  if (g.wall != MS_STEP_NO_SECOND && g.count < p.sites && p.binding_rate > 0) {
    ExternalConstraint wall = b.constraints[g.wall];
    float radius = b.base_axes[g.slot].w;
    float a = group_gap(start, wall, g.face, radius, p);
    float d = group_gap(end, wall, g.face, radius, p);
    if (a <= 0 || d <= 0) {
      float enter = a > 0 ? a / (a - d) : 0;
      float leave = d > 0 ? a / (a - d) : 1;
      if (c.y == 0) c.y = group_threshold(b, p, g, true);
      float amount = p.dt * float(p.sites - g.count) * p.binding_rate;
      float increment = (leave - enter) * amount;
      if (increment > 0 &&
          (c.x + increment >= c.y || c.y - c.x <= increment * (1.0f + event_tolerance))) {
        float fraction = enter + (c.y - c.x) / amount;
        if (fraction < crossing) crossing = fraction;
        recruit = true;
      }
      c.x += increment;
    }
  }
  // Avoid repeatedly shortening a step for rounding at the endpoint.
  if (crossing < 1.0f - event_tolerance) {
    step_raise(b, MS_STEP_EVENT, 1.0f / crossing);
    return;
  }
  if (rupture || release) {
    if (rupture) g.point.w = float(g.count) * p.link_strength;
    g.count = rupture ? 0u : g.count - 1u;
    ++g.releases;
    c.z = c.w = 0;
  }
  if (recruit) {
    // The added spring has zero extension at the instant of binding.
    float4 center = b.trial_centers[g.slot];
    float4 axis = b.trial_axes[g.slot];
    MS_VEC low;
    if (!g.count) {
      // Capture the rounding of this very tip, even on reattachment
      // after the old contact has traveled far from the new one.
      g.point.x = end.x;
      g.point.y = end.y;
      g.point.z = end.z;
      g.point_residual = {};
      low = group_displacement(center, axis, g);
    } else {
      MS_VEC old = step_xyz(g.point);
      MS_VEC shift = step_xyz(g.point_residual) +
                     group_displacement(center, axis, g) * (1.0f / float(g.count + 1u));
      MS_VEC anchor = old + shift;
      low = (old - anchor) + shift;
      g.point.x = anchor.x;
      g.point.y = anchor.y;
      g.point.z = anchor.z;
    }
    g.point_residual.x = low.x;
    g.point_residual.y = low.y;
    g.point_residual.z = low.z;
    ++g.count;
    ++g.bindings;
    c.x = c.y = 0;
  }
  g.clocks = c;
  b.trial_groups[i] = g;
}

MS_STAGE void step_group_accept(uint i, MS_BIND ContactStepBindings& b, ContactStepParams p) {
  if (i < p.group_count) b.groups[i] = b.trial_groups[i];
}
#undef MS_LOG
#undef MS_EXP
#undef MS_STAGE
#undef MS_BIND
#undef MS_VEC
#undef MS_LOCAL

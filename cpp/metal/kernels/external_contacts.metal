// Contacts between rod cells and external constraints, one (cell,
// constraint) pair at a time.
//
// A pair index is cell * constraint_count + constraint, over the constraints
// in ascending id order. Detection runs in three passes:
//
//   1. external_pair_count (per pair): how many contacts the pair makes.
//   2. scan_blocks and scan_add (per pair): the inclusive prefix sum of
//      the counts, which gives each pair its range of records.
//   3. external_pair_fill (per pair): the pair writes its contacts in order.
//
// A cell is the capsule of radius r about the segment between its two
// endpoints. A constraint of kind plane holds cells on the side its inward
// normal points to; a sphere, box, or cylinder holds them inside or outside
// itself. Every endpoint within the activation margin of the surface makes a
// row. A cell outside a finite body also touches it between its endpoints,
// where its centerline comes nearer to the body than either of them. With
// `every_face`, a cell inside a box or cylinder makes one row for every face
// an endpoint is near, so a cell in a corner is held by each wall that meets
// there.

// The constraint kinds and regions, as ExternalConstraintKind and
// ConstraintRegion number them.
constant uint constraint_plane = 0u;
constant uint constraint_sphere = 1u;
constant uint constraint_box = 2u;
constant uint constraint_cylinder = 3u;
constant uint region_outside = 0u;
// RodContactLocation::interior; the endpoints are 0 (negative) and 1
// (positive).
constant uint location_interior = 2u;

struct ExternalSurfacePoint {
  float signed_distance;
  float3 outward;
};

inline ExternalSurfacePoint external_surface_point(float signed_distance, float3 outward) {
  ExternalSurfacePoint result;
  result.signed_distance = signed_distance;
  result.outward = outward;
  return result;
}

// The signed distance from `point` to the constraint's surface, positive
// outside the body (or on the inward side of a plane), and the outward
// normal of the surface there.
inline ExternalSurfacePoint external_surface(float3 point, ExternalConstraint constraint,
                                             float epsilon) {
  const float3 origin = float3(constraint.geometry.x, constraint.geometry.y, constraint.geometry.z);
  if (constraint.kind == constraint_plane) {
    const float3 inward =
        float3(constraint.parameters.x, constraint.parameters.y, constraint.parameters.z);
    return external_surface_point(dot((point - origin), inward), inward);
  }
  if (constraint.kind == constraint_sphere) {
    const float3 delta = (point - origin);
    const float distance = length(delta);
    const float3 outward =
        distance > epsilon ? (delta * (1.0f / distance)) : float3(1.0f, 0.0f, 0.0f);
    return external_surface_point(distance - constraint.geometry.w, outward);
  }
  if (constraint.kind == constraint_box) {
    const float half_extents[3] = {constraint.parameters.x, constraint.parameters.y,
                                   constraint.parameters.z};
    const float3 delta = (point - origin);
    const float offsets[3] = {delta.x, delta.y, delta.z};
    const float3 outside = float3(delta.x - clamp(delta.x, -half_extents[0], half_extents[0]),
                                  delta.y - clamp(delta.y, -half_extents[1], half_extents[1]),
                                  delta.z - clamp(delta.z, -half_extents[2], half_extents[2]));
    const float outside_distance = length(outside);
    if (outside_distance > epsilon) {
      return external_surface_point(outside_distance, (outside * (1.0f / outside_distance)));
    }
    uint nearest = 0u;
    float clearance = half_extents[0] - fabs(offsets[0]);
    for (uint axis = 1u; axis < 3u; ++axis) {
      const float candidate = half_extents[axis] - fabs(offsets[axis]);
      if (candidate < clearance) {
        clearance = candidate;
        nearest = axis;
      }
    }
    const float sign = fabs(offsets[nearest]) <= epsilon || offsets[nearest] >= 0.0f ? 1.0f : -1.0f;
    return external_surface_point(-clearance,
                                  float3(nearest == 0u ? sign : 0.0f, nearest == 1u ? sign : 0.0f,
                                         nearest == 2u ? sign : 0.0f));
  }
  const float3 delta = float3(point.x - origin.x, point.y - origin.y, 0.0f);
  const float radial_distance = length(delta);
  const float3 radial =
      radial_distance > epsilon ? (delta * (1.0f / radial_distance)) : float3(1.0f, 0.0f, 0.0f);
  const float z_offset = point.z - origin.z;
  const float3 axial = float3(0.0f, 0.0f, z_offset >= 0.0f ? 1.0f : -1.0f);
  const float radial_excess = radial_distance - constraint.geometry.w;
  const float axial_excess = fabs(z_offset) - constraint.parameters.x;
  if (radial_excess > 0.0f && axial_excess > 0.0f) {
    const float distance = sqrt(radial_excess * radial_excess + axial_excess * axial_excess);
    return external_surface_point(
        distance, (((radial * radial_excess) + (axial * axial_excess)) * (1.0f / distance)));
  }
  if (radial_excess > 0.0f) {
    return external_surface_point(radial_excess, radial);
  }
  if (axial_excess > 0.0f) {
    return external_surface_point(axial_excess, axial);
  }
  if (-radial_excess <= -axial_excess) {
    return external_surface_point(radial_excess, radial);
  }
  return external_surface_point(axial_excess, axial);
}

// One contact: the centerline point it acts at, the contact normal pointing
// out of the constraint into the cell, its separation, and its location.
struct ExternalCandidate {
  float3 centerline_point;
  float3 normal;
  float separation;
  uint location;
  // The share of a full contact's force that it pushes with.
  float weight;
};

// The contacts of one pair.
struct ExternalEvaluation {
  ExternalCandidate contacts[external_pair_capacity];
  uint count;
};

inline void external_add(thread ExternalEvaluation& evaluation, uint location,
                         float3 centerline_point, float3 normal, float separation, float weight) {
  const uint index = evaluation.count++;
  evaluation.contacts[index].centerline_point = centerline_point;
  evaluation.contacts[index].normal = normal;
  evaluation.contacts[index].separation = separation;
  evaluation.contacts[index].location = location;
  evaluation.contacts[index].weight = weight;
}

// The way to `point` from the nearest point of a finite body, for the body with
// its surface moved in by `inset`. It is taken relative to the body's center, so
// that it is exactly zero for a point inside.
inline float3 external_way_out(float3 point, ExternalConstraint constraint, float inset) {
  const float3 origin = float3(constraint.geometry.x, constraint.geometry.y, constraint.geometry.z);
  const float3 delta = (point - origin);
  if (constraint.kind == constraint_box) {
    const float x = constraint.parameters.x - inset;
    const float y = constraint.parameters.y - inset;
    const float z = constraint.parameters.z - inset;
    return (delta - float3(clamp(delta.x, -x, x), clamp(delta.y, -y, y), clamp(delta.z, -z, z)));
  }
  const bool sphere = constraint.kind == constraint_sphere;
  const float3 radial = float3(delta.x, delta.y, sphere ? delta.z : 0.0f);
  const float reach = constraint.geometry.w - inset;
  const float distance = length(radial);
  const float3 held = distance > reach ? (radial * (reach / distance)) : radial;
  const float half_height = constraint.parameters.x - inset;
  return (delta -
          float3(held.x, held.y, sphere ? held.z : clamp(delta.z, -half_height, half_height)));
}

// The contacts of a cell with a finite body it lives outside of.
//
// The body pushes as a slightly smaller one with a skin of thickness `skin`,
// which rounds its edges, so that the way out of it turns without a jump as a
// cell passes an edge. The skin is a twentieth of the cell's radius, thin enough
// that the seam between two blocks of one wall stays flat to a thousandth of it. Each endpoint
// touches the body, and so does the point between them where the centerline comes nearest to it.
// That contact gains its weight as the point comes nearer than both endpoints, over the thickness
// of the skin. Of points equally near, a slight preference for the
// middle of the cell picks one, so that the point moves without a jump too.
// The push fades out where the centerline enters the smaller body.
inline void external_obstacle_contacts(thread ExternalEvaluation& evaluation, float3 middle,
                                       float3 direction, float half_length, float radius,
                                       ExternalConstraint constraint, float margin, float epsilon) {
  float least_extent = constraint.geometry.w;
  if (constraint.kind == constraint_box) {
    least_extent =
        min(min(constraint.parameters.x, constraint.parameters.y), constraint.parameters.z);
  } else if (constraint.kind == constraint_cylinder) {
    least_extent = min(least_extent, constraint.parameters.x);
  }
  const float skin = min(0.05f * radius, least_extent);
  if (length(external_way_out(middle, constraint, skin)) - half_length >= skin + radius + margin) {
    return;
  }
  float lower = -half_length;
  float upper = half_length;
  for (uint iteration = 0u; iteration < segment_minimization_iterations; ++iteration) {
    const float place = 0.5f * (lower + upper);
    const float3 point = (middle + (direction * place));
    const float3 away = external_way_out(point, constraint, skin);
    if (dot(away, direction) + external_middle_preference * place > 0.0f) {
      upper = place;
    } else {
      lower = place;
    }
  }
  const float places[3] = {-half_length, half_length, 0.5f * (lower + upper)};
  float nearest_endpoint = INFINITY;
  for (uint location = 0u; location < 3u; ++location) {
    const float3 point = (middle + (direction * places[location]));
    const float3 away = external_way_out(point, constraint, skin);
    const float distance = length(away);
    float weight = min(distance / skin, 1.0f);
    if (location == location_interior) {
      weight *= clamp((nearest_endpoint - distance) / skin, 0.0f, 1.0f);
    } else {
      nearest_endpoint = min(nearest_endpoint, distance);
    }
    const float separation = distance - skin - radius;
    if (separation >= margin || (location == location_interior && !(weight > 0.0f))) {
      continue;
    }
    // Where the centerline has entered the smaller body the contact has no
    // weight, and any unit vector serves.
    const float3 normal =
        distance > epsilon ? (away * (-1.0f / distance)) : float3(-1.0f, 0.0f, 0.0f);
    external_add(evaluation, location, point, normal, separation, weight);
  }
}

// Every face of a box or cylinder container that an endpoint is near, one
// row each.
inline void external_container_faces(thread ExternalEvaluation& evaluation, float3 negative,
                                     float3 positive, float radius, ExternalConstraint constraint,
                                     float margin, float epsilon) {
  const float3 endpoints[2] = {negative, positive};
  const float3 origin = float3(constraint.geometry.x, constraint.geometry.y, constraint.geometry.z);
  for (uint endpoint = 0u; endpoint < 2u; ++endpoint) {
    const float3 delta = (endpoints[endpoint] - origin);
    if (constraint.kind == constraint_box) {
      const float half_extents[3] = {constraint.parameters.x, constraint.parameters.y,
                                     constraint.parameters.z};
      const float offsets[3] = {delta.x, delta.y, delta.z};
      for (uint axis = 0u; axis < 3u; ++axis) {
        for (uint side = 0u; side < 2u; ++side) {
          const float sign = side == 0u ? -1.0f : 1.0f;
          const float separation = half_extents[axis] - sign * offsets[axis] - radius;
          if (separation >= margin) {
            continue;
          }
          external_add(
              evaluation, endpoint, endpoints[endpoint],
              float3(axis == 0u ? sign : 0.0f, axis == 1u ? sign : 0.0f, axis == 2u ? sign : 0.0f),
              separation, 1.0f);
        }
      }
      continue;
    }
    const float3 radial_delta = float3(delta.x, delta.y, 0.0f);
    const float radial_distance = length(radial_delta);
    const float3 radial = radial_distance > epsilon ? (radial_delta * (1.0f / radial_distance))
                                                    : float3(1.0f, 0.0f, 0.0f);
    const float barrel = constraint.geometry.w - radial_distance - radius;
    if (barrel < margin) {
      external_add(evaluation, endpoint, endpoints[endpoint], radial, barrel, 1.0f);
    }
    for (uint side = 0u; side < 2u; ++side) {
      const float sign = side == 0u ? -1.0f : 1.0f;
      const float separation = constraint.parameters.x - sign * delta.z - radius;
      if (separation < margin) {
        external_add(evaluation, endpoint, endpoints[endpoint], float3(0.0f, 0.0f, sign),
                     separation, 1.0f);
      }
    }
  }
}

// The contacts between a cell, its center holding its length in w and its
// axis its radius in w, and a constraint.
inline ExternalEvaluation external_evaluate(float4 center, float4 axis,
                                            ExternalConstraint constraint,
                                            ExternalContactData data) {
  ExternalEvaluation evaluation;
  evaluation.count = 0u;
  const float margin = data.activation_margin;
  const float epsilon = data.degeneracy_epsilon;
  const float radius = axis.w;
  const float3 middle = float3(center.x, center.y, center.z);
  const float3 direction = float3(axis.x, axis.y, axis.z);
  const float half_length = center.w * 0.5f;
  const float3 endpoints[2] = {
      (middle - (direction * half_length)),
      (middle + (direction * half_length)),
  };
  const bool outside =
      constraint.kind == constraint_plane || constraint.allowed_region == region_outside;
  if (data.every_face != 0u && !outside &&
      (constraint.kind == constraint_box || constraint.kind == constraint_cylinder)) {
    external_container_faces(evaluation, endpoints[0], endpoints[1], radius, constraint, margin,
                             epsilon);
    return evaluation;
  }
  if (constraint.kind != constraint_plane && outside) {
    external_obstacle_contacts(evaluation, middle, direction, half_length, radius, constraint,
                               margin, epsilon);
    return evaluation;
  }
  for (uint endpoint = 0u; endpoint < 2u; ++endpoint) {
    const ExternalSurfacePoint surface = external_surface(endpoints[endpoint], constraint, epsilon);
    const float separation =
        (outside ? surface.signed_distance : -surface.signed_distance) - radius;
    if (separation < margin) {
      external_add(evaluation, endpoint, endpoints[endpoint],
                   outside ? (surface.outward * -1.0f) : surface.outward, separation, 1.0f);
    }
  }
  return evaluation;
}

// Pass 1. The number of contacts pair `pair` makes.
inline uint external_pair_count(uint pair, ExternalContactData data, device const float4* centers,
                                device const float4* axes,
                                device const ExternalConstraint* constraints) {
  const uint cell = pair / data.constraint_count;
  const uint constraint = pair % data.constraint_count;
  return external_evaluate(centers[cell], axes[cell], constraints[constraint], data).count;
}

// Pass 3. Writes the contacts of pair `pair` from the start of its range.
// `ends` is the inclusive prefix sum of the counts.
inline void external_pair_fill(uint pair, ExternalContactData data, device const float4* centers,
                               device const float4* axes,
                               device const ExternalConstraint* constraints,
                               device const uint* ends, device ExternalContactRecord* records) {
  const uint cell = pair / data.constraint_count;
  const uint constraint = pair % data.constraint_count;
  const float4 axis = axes[cell];
  const ExternalEvaluation evaluation =
      external_evaluate(centers[cell], axis, constraints[constraint], data);
  uint output = pair == 0u ? 0u : ends[pair - 1u];
  for (uint index = 0u; index < evaluation.count; ++index) {
    const ExternalCandidate contact = evaluation.contacts[index];
    const float3 point = (contact.centerline_point + (contact.normal * axis.w));
    device ExternalContactRecord* record = records + output;
    record->point.x = point.x;
    record->point.y = point.y;
    record->point.z = point.z;
    record->point.w = contact.separation;
    record->normal.x = contact.normal.x;
    record->normal.y = contact.normal.y;
    record->normal.z = contact.normal.z;
    record->normal.w = contact.weight;
    record->cell = cell;
    record->constraint = constraint;
    record->location = contact.location;
    record->padding = 0u;
    ++output;
  }
}

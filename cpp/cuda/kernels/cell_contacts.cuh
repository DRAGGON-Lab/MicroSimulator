#pragma once

#include "cuda/device_types.cuh"
#include "cuda/kernels/vector_math.cuh"

namespace microsimulator::cuda::device {

using namespace microsimulator::shared;

// Contacts between pairs of rod cells.
//
// A cell is the capsule of radius r about the segment of its length centered
// on its position along its axis. Detection runs in two phases, each a count,
// an inclusive prefix sum of the counts, and a fill:
//
//   Broad phase, over cells. Each cell's axis-aligned box, padded by its
//   radius and half the activation margin, goes into a hashed uniform grid
//   whose boxes are at least as wide as the widest cell box. A cell's
//   candidates are the cells of higher id in the 27 grid boxes about its own
//   whose boxes overlap its box, in ascending id order.
//
//   Narrow phase, over candidates. A pair makes a contact at each of its one
//   or two contact points whose separation is below the activation margin.
//
// Candidates follow cell slots and then partner ids, and contacts follow
// candidates, so a run gives the same output every time.

// A cell as the narrow phase reads it.
struct ContactCapsule {
  float3 center;
  float3 axis;
  float length;
  float radius;
};

__device__ inline ContactCapsule contact_capsule(const float4* centers, const float4* axes,
                                                 uint slot) {
  float4 center = centers[slot];
  float4 axis = axes[slot];
  ContactCapsule result;
  result.center = make_float3(center.x, center.y, center.z);
  result.axis = make_float3(axis.x, axis.y, axis.z);
  result.length = center.w;
  result.radius = axis.w;
  return result;
}

struct ContactPointPair {
  float3 first;
  float3 second;
};

__device__ inline ContactPointPair contact_point_pair(float3 first, float3 second) {
  ContactPointPair result;
  result.first = first;
  result.second = second;
  return result;
}

// The closest points of the two centerline segments.
__device__ inline ContactPointPair capsule_closest_points(ContactCapsule first,
                                                          ContactCapsule second, float epsilon) {
  float first_half = first.length * 0.5f;
  float second_half = second.length * 0.5f;
  float3 first_start = (first.center - (first.axis * first_half));
  float3 first_end = (first.center + (first.axis * first_half));
  float3 second_start = (second.center - (second.axis * second_half));
  float3 second_end = (second.center + (second.axis * second_half));
  float3 first_delta = (first_end - first_start);
  float3 second_delta = (second_end - second_start);
  float3 between_starts = (first_start - second_start);
  float first_length_squared = dot(first_delta, first_delta);
  float second_length_squared = dot(second_delta, second_delta);
  float second_projection = dot(second_delta, between_starts);
  float epsilon_squared = epsilon * epsilon;

  float first_parameter = 0.0f;
  float second_parameter = 0.0f;
  if (first_length_squared <= epsilon_squared && second_length_squared <= epsilon_squared) {
    return contact_point_pair(first_start, second_start);
  }
  if (first_length_squared <= epsilon_squared) {
    second_parameter = fminf(fmaxf(second_projection / second_length_squared, 0.0f), 1.0f);
  } else {
    float first_projection = dot(first_delta, between_starts);
    if (second_length_squared <= epsilon_squared) {
      first_parameter = fminf(fmaxf(-first_projection / first_length_squared, 0.0f), 1.0f);
    } else {
      float cross_projection = dot(first_delta, second_delta);
      float denominator =
          (first_length_squared * second_length_squared) - (cross_projection * cross_projection);
      float parallel_tolerance = float_epsilon * first_length_squared * second_length_squared;
      if (denominator > parallel_tolerance) {
        first_parameter = fminf(fmaxf(((cross_projection * second_projection) -
                                       (first_projection * second_length_squared)) /
                                          denominator,
                                      0.0f),
                                1.0f);
      }
      second_parameter =
          (cross_projection * first_parameter + second_projection) / second_length_squared;
      if (second_parameter < 0.0f) {
        second_parameter = 0.0f;
        first_parameter = fminf(fmaxf(-first_projection / first_length_squared, 0.0f), 1.0f);
      } else if (second_parameter > 1.0f) {
        second_parameter = 1.0f;
        first_parameter =
            fminf(fmaxf((cross_projection - first_projection) / first_length_squared, 0.0f), 1.0f);
      }
    }
  }
  return contact_point_pair((first_start + (first_delta * first_parameter)),
                            (second_start + (second_delta * second_parameter)));
}

// The one or two contact points of a pair and the share of a contact's
// stiffness that each has.
//
// Cells side by side touch at both ends of the length they share, and cells
// that cross touch where their centerlines are closest. One passes into the
// other without a jump. As the axes turn apart, up to the sine
// `parallel_sine_threshold`, both points move to the closest ones and their
// shares fall from one each to one between them. The shares fall the same way
// as the shared length does from the width of a contact to none.
struct ContactPointPairs {
  ContactPointPair pairs[2];
  float share;
  uint count;
  // The least distance between the centerlines.
  float least_distance;
};

__device__ inline ContactPointPairs capsule_contact_points(ContactCapsule first,
                                                           ContactCapsule second,
                                                           float parallel_sine_threshold,
                                                           float epsilon) {
  ContactPointPairs result;
  float axis_dot = fminf(fmaxf(dot(first.axis, second.axis), -1.0f), 1.0f);
  float sine_squared = 1.0f - (axis_dot * axis_dot);
  float turned =
      fminf(fmaxf(sine_squared, 0.0f) / (parallel_sine_threshold * parallel_sine_threshold), 1.0f);
  ContactPointPair closest = capsule_closest_points(first, second, epsilon);
  result.least_distance = length((closest.second - closest.first));
  float first_half = first.length * 0.5f;
  float second_half = second.length * 0.5f;
  float center_coordinate = dot((second.center - first.center), first.axis);
  float projected_second_half = second_half * fabsf(axis_dot);
  float begin_candidate = center_coordinate - projected_second_half;
  float end_candidate = center_coordinate + projected_second_half;
  float overlap_begin = fminf(fmaxf(begin_candidate, -first_half), first_half);
  float overlap_end = fminf(fmaxf(end_candidate, -first_half), first_half);
  float beside =
      (1.0f - turned) * fminf((overlap_end - overlap_begin) / (first.radius + second.radius), 1.0f);
  result.count = beside > 0.0f ? 2u : 1u;
  result.share = beside > 0.0f ? 0.5f * (1.0f + beside) : 1.0f;
  for (uint ordinal = 0u; ordinal < 2u; ++ordinal) {
    float first_parameter = ordinal == 0u ? overlap_begin : overlap_end;
    float3 point_on_first = (first.center + (first.axis * first_parameter));
    float second_parameter =
        fminf(fmaxf(dot((point_on_first - second.center), second.axis), -second_half), second_half);
    float3 point_on_second = (second.center + (second.axis * second_parameter));
    result.pairs[ordinal] =
        contact_point_pair(point_on_first + ((closest.first - point_on_first) * turned),
                           point_on_second + ((closest.second - point_on_second) * turned));
  }
  return result;
}

__device__ inline float3 contact_normalized(float3 value) {
  return (value * (1.0f / length(value)));
}

// The unit normal from the first cell to the second at a contact point pair.
// Points that coincide have none, and a contact there has no weight, so any
// unit vector serves.
__device__ inline float3 capsule_contact_normal(ContactPointPair points, float epsilon) {
  float3 point_delta = (points.second - points.first);
  if (length(point_delta) > epsilon) {
    return contact_normalized(point_delta);
  }
  return make_float3(0.0f, 0.0f, 1.0f);
}

// The contacts of one candidate pair whose separation is below the margin.
struct CellPairEvaluation {
  CellContactRecord records[2];
  uint count;
};

__device__ inline CellPairEvaluation cell_pair_evaluate(CellContactData data, const float4* centers,
                                                        const float4* axes, uint2 candidate) {
  ContactCapsule first = contact_capsule(centers, axes, candidate.x);
  ContactCapsule second = contact_capsule(centers, axes, candidate.y);
  ContactPointPairs points =
      capsule_contact_points(first, second, data.parallel_sine_threshold, data.degeneracy_epsilon);
  CellPairEvaluation result;
  result.count = 0u;
  for (uint ordinal = 0u; ordinal < points.count; ++ordinal) {
    ContactPointPair pair = points.pairs[ordinal];
    float distance = length((pair.second - pair.first));
    float separation = distance - (first.radius + second.radius);
    if (!(separation < data.activation_margin)) {
      continue;
    }
    float3 normal = capsule_contact_normal(pair, data.degeneracy_epsilon);
    float3 point = (pair.first + (normal * first.radius));
    // Centerlines that meet have no normal, so the push fades out over the last
    // half radius before they do.
    float reach = 0.5f * fminf(first.radius, second.radius);
    float weight = points.share * fminf(distance / reach, 1.0f);
    CellContactRecord record;
    record.point = make_float4(point.x, point.y, point.z, separation);
    record.normal = make_float4(normal.x, normal.y, normal.z, weight);
    record.first = candidate.x;
    record.second = candidate.y;
    record.ordinal = ordinal;
    record.gap = points.least_distance - (first.radius + second.radius);
    result.records[result.count] = record;
    result.count += 1u;
  }
  return result;
}

// ---------------------------------------------------------------------------
// Broad phase.

// A cell's box: its center with the box's half extent added to each side. A
// relative pad covers the rounding of the box in float, so the box holds the
// exact capsule grown by half the margin.
__device__ inline void cell_bounds(uint cell, CellContactData data, const float4* centers,
                                   const float4* axes, float4* lower, float4* upper) {
  float4 center = centers[cell];
  float4 axis = axes[cell];
  float half_length = center.w * 0.5f;
  float padding = axis.w + data.activation_margin * 0.5f;
  float extent_x = fabsf(axis.x) * half_length + padding;
  float extent_y = fabsf(axis.y) * half_length + padding;
  float extent_z = fabsf(axis.z) * half_length + padding;
  extent_x += 1.0e-6f * (fabsf(center.x) + extent_x);
  extent_y += 1.0e-6f * (fabsf(center.y) + extent_y);
  extent_z += 1.0e-6f * (fabsf(center.z) + extent_z);
  lower[cell] = make_float4(center.x - extent_x, center.y - extent_y, center.z - extent_z, 0.0f);
  upper[cell] = make_float4(center.x + extent_x, center.y + extent_y, center.z + extent_z, 0.0f);
}

// The width of a grid box along one axis, from the widest cell box. The
// margin keeps rounding from placing overlapping boxes two grid boxes apart.
__device__ inline float cell_grid_width(float widest) {
  float width = widest * 1.001f;
  return width > 1.0e-30f ? width : 1.0e-30f;
}

__device__ inline int cell_grid_coordinate(float lower, float upper, float width) {
  float position = floorf((0.5f * (lower + upper)) / width);
  float limit = 1073741824.0f;
  position = position < -limit ? -limit : (position > limit ? limit : position);
  return int(position);
}

__device__ inline uint cell_bucket(int x, int y, int z, uint bucket_count) {
  return ((uint(x) * 73856093u) ^ (uint(y) * 19349663u) ^ (uint(z) * 83492791u)) &
         (bucket_count - 1u);
}

// Files a cell under its bucket. Members of a bucket land in any order; the
// candidates do not depend on it.
__device__ inline void cell_grid_fill(uint cell, const uint4* coordinates, const uint* bucket_ends,
                                      unsigned int* bucket_cursors, uint* members) {
  uint bucket = coordinates[cell].w;
  uint start = bucket == 0u ? 0u : bucket_ends[bucket - 1u];
  members[start + atomicAdd(&bucket_cursors[bucket], 1u)] = cell;
}

// Boxes that touch count as overlapping.
__device__ inline bool cell_boxes_overlap(float4 left_lower, float4 left_upper, float4 right_lower,
                                          float4 right_upper) {
  return left_upper.x >= right_lower.x && right_upper.x >= left_lower.x &&
         left_upper.y >= right_lower.y && right_upper.y >= left_lower.y &&
         left_upper.z >= right_lower.z && right_upper.z >= left_lower.z;
}

// Visits the candidates of `cell`, and with `write` stores them in `output`
// from `start`. A member is taken only from the
// bucket of its own grid box, so a bucket that two neighboring grid boxes
// share yields each member once.
__device__ inline uint cell_candidates_visit(uint cell, CellContactData data, const ulong* ids,
                                             const float4* lower, const float4* upper,
                                             const uint4* coordinates, const uint* bucket_ends,
                                             const uint* members, uint2* output, uint start,
                                             bool write) {
  uint4 own = coordinates[cell];
  ulong id = ids[cell];
  float4 own_lower = lower[cell];
  float4 own_upper = upper[cell];
  uint found = 0u;
  for (int dx = -1; dx <= 1; ++dx) {
    for (int dy = -1; dy <= 1; ++dy) {
      for (int dz = -1; dz <= 1; ++dz) {
        uint x = uint(int(own.x) + dx);
        uint y = uint(int(own.y) + dy);
        uint z = uint(int(own.z) + dz);
        uint bucket = cell_bucket(int(x), int(y), int(z), data.bucket_count);
        uint begin = bucket == 0u ? 0u : bucket_ends[bucket - 1u];
        uint end = bucket_ends[bucket];
        for (uint entry = begin; entry < end; ++entry) {
          uint other = members[entry];
          uint4 at = coordinates[other];
          if (at.x != x || at.y != y || at.z != z || !(ids[other] > id) ||
              !cell_boxes_overlap(own_lower, own_upper, lower[other], upper[other])) {
            continue;
          }
          if (write) {
            output[start + found] = make_uint2(cell, other);
          }
          found += 1u;
        }
      }
    }
  }
  return found;
}

// Pass 1 of the broad phase. The number of candidates of `cell`; `candidates`
// is not written.
__device__ inline uint cell_candidate_count(uint cell, CellContactData data, const ulong* ids,
                                            const float4* lower, const float4* upper,
                                            const uint4* coordinates, const uint* bucket_ends,
                                            const uint* members, uint2* candidates) {
  return cell_candidates_visit(cell, data, ids, lower, upper, coordinates, bucket_ends, members,
                               candidates, 0u, false);
}

// Pass 3 of the broad phase. Writes the candidates of `cell` in ascending
// partner id. `ends` is the inclusive prefix sum of the counts; a cell whose
// range passes the capacity writes nothing.
__device__ inline void cell_candidate_fill(uint cell, CellContactData data, const ulong* ids,
                                           const float4* lower, const float4* upper,
                                           const uint4* coordinates, const uint* bucket_ends,
                                           const uint* members, const uint* ends,
                                           uint2* candidates) {
  uint start = cell == 0u ? 0u : ends[cell - 1u];
  uint finish = ends[cell];
  if (finish > data.candidate_capacity) {
    return;
  }
  cell_candidates_visit(cell, data, ids, lower, upper, coordinates, bucket_ends, members,
                        candidates, start, true);
  for (uint entry = start + 1u; entry < finish; ++entry) {
    uint2 value = candidates[entry];
    ulong key = ids[value.y];
    uint position = entry;
    while (position > start && ids[candidates[position - 1u].y] > key) {
      candidates[position] = candidates[position - 1u];
      position -= 1u;
    }
    candidates[position] = value;
  }
}

// Pass 1 of the narrow phase. The number of contacts of candidate
// `candidate`, of `total`.
__device__ inline uint cell_pair_count(uint candidate, uint total, CellContactData data,
                                       const float4* centers, const float4* axes,
                                       const uint2* candidates) {
  if (candidate >= total) {
    return 0u;
  }
  return cell_pair_evaluate(data, centers, axes, candidates[candidate]).count;
}

// Pass 3 of the narrow phase. Writes the contacts of candidate `candidate`
// from the start of its range; `ends` is the inclusive prefix sum of the
// counts. A candidate whose range passes the capacity writes nothing.
__device__ inline void cell_pair_fill(uint candidate, uint total, CellContactData data,
                                      const float4* centers, const float4* axes,
                                      const uint2* candidates, const uint* ends,
                                      CellContactRecord* records) {
  if (candidate >= total || ends[candidate] > data.contact_capacity) {
    return;
  }
  CellPairEvaluation evaluation = cell_pair_evaluate(data, centers, axes, candidates[candidate]);
  uint start = candidate == 0u ? 0u : ends[candidate - 1u];
  for (uint index = 0u; index < evaluation.count; ++index) {
    records[start + index] = evaluation.records[index];
  }
}

}  // namespace microsimulator::cuda::device

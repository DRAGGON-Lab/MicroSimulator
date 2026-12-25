#pragma once

#include <algorithm>
#include <atomic>
#include <bit>
#include <cmath>
#include <cstdint>

#include "core/device_types.hpp"
#include "core/shared_constants.hpp"
#include "cpu/cpu_vector.hpp"
#include "cpu/kernels/external_contacts.hpp"

namespace microsimulator::device {

using uchar = std::uint8_t;
using namespace shared;

// Flow drift of rod cells in a face-staggered velocity field, one cell at a
// time.
//
// A cell feels the mean of the fluid's velocity around its center, weighted by
// a tent: greatest at the center and falling along each axis in a straight
// line to zero `flow_reach` radii away. A free cell moves with that mean and
// turns by a finite-aspect Jeffery closure: the fluid's spin plus the part of
// its strain along the rod, weighted by (a^2 - 1) / (a^2 + 1) for aspect
// ratio a. The spin and strain are those of the differences between the means
// one radius to either side. This treats the rod as an equivalent spheroid; it
// is not cell-resolved hydrodynamics. A fixed cell does not drift.
//
// The velocity between sites is interpolated from the site-centered means of
// the face velocities, and it is the integral of the tent over the
// interpolation that weighs each site. Solid sites have no part in a mean.
//
// A cell's center holds its length in w, and its axis its radius in w.

// The unit vector along `value`, or the zero vector when it has no
// direction.
inline Vec3f drift_normalized(Vec3f value) {
  const float magnitude = length(value);
  if (!(magnitude > 0.0f) || !(magnitude == magnitude) || magnitude * 0.0f != 0.0f) {
    return Vec3f{0.0f, 0.0f, 0.0f};
  }
  return (value * (1.0f / magnitude));
}

// The flow that cells feel: the lattice and its velocity on the faces, and the
// walls whose depth says how far a cell has lost touch with the fluid.
struct DriftField {
  FlowDriftData data;
  const uchar* solid;
  const float* x_faces;
  const float* y_faces;
  const float* z_faces;
  const ExternalConstraint* constraints;
  uint constraint_count;
  float degeneracy_epsilon;
};

// One axis of a cell's surroundings, in spacings from the first site: its
// center, how far a tent reaches, how far to either side the cell compares the
// flow, and the sites that any of its tents touches.
struct DriftAxis {
  float center;
  float reach;
  float beside;
  uint count;
  uint first;
  uint last;
};

inline DriftAxis drift_axis(float position, float radius, float origin, float spacing, uint count) {
  DriftAxis axis;
  axis.center = (position - origin) / spacing;
  axis.reach = flow_reach * radius / spacing;
  axis.beside = radius / spacing;
  axis.count = count;
  const float farthest = axis.reach + axis.beside;
  const float end = float(count - 1u);
  axis.first = uint(std::clamp(std::floor(axis.center - farthest), 0.0f, end));
  axis.last = uint(std::clamp(std::ceil(axis.center + farthest), 0.0f, end));
  return axis;
}

// A place along one axis, drawn in to the lattice, which ends half a spacing
// past its outermost sites.
inline float drift_seat(float position, float origin, float spacing, uint count) {
  const float low = origin - 0.5f * spacing;
  const float high = origin + (float(count) - 0.5f) * spacing;
  return std::clamp(position, low, high);
}

// The integral, over the part of [from, to] on one side of a tent's center, of
// the tent times the line `value + slope * u`, by Simpson's rule, which is
// exact for it. Places are relative to the center.
inline float drift_half_moment(float from, float to, float reach, float value, float slope) {
  if (!(to > from)) {
    return 0.0f;
  }
  const float middle = 0.5f * (from + to);
  const float at_from = (1.0f - std::fabs(from) / reach) * (value + slope * from);
  const float at_middle = (1.0f - std::fabs(middle) / reach) * (value + slope * middle);
  const float at_to = (1.0f - std::fabs(to) / reach) * (value + slope * to);
  return (to - from) * (at_from + 4.0f * at_middle + at_to) / 6.0f;
}

inline float drift_moment(float from, float to, float reach, float value, float slope) {
  return drift_half_moment(std::max(from, -reach), std::min(to, 0.0f), reach, value, slope) +
         drift_half_moment(std::max(from, 0.0f), std::min(to, reach), reach, value, slope);
}

// What the site `index` weighs in a tent about `center`: the integral of the
// tent times the site's share of the interpolation, which falls to zero at the
// sites beside it and stays whole from the outermost site to the lattice's
// edge.
inline float drift_weight(uint index, uint count, float center, float reach) {
  const float site = float(index) - center;
  const float below = index == 0u ? drift_moment(site - 0.5f, site, reach, 1.0f, 0.0f)
                                  : drift_moment(site - 1.0f, site, reach, 1.0f - site, 1.0f);
  const float above = index + 1u == count
                          ? drift_moment(site, site + 0.5f, reach, 1.0f, 0.0f)
                          : drift_moment(site, site + 1.0f, reach, 1.0f + site, -1.0f);
  return below + above;
}

// What a site weighs along one axis in the tent about a cell's center, and in
// those one radius below and above it.
struct DriftWeights {
  float here;
  float below;
  float above;
};

inline DriftWeights drift_weights(uint index, DriftAxis axis) {
  DriftWeights weights;
  if (axis.count == 1u) {
    // The flow is the same everywhere along an axis one site deep.
    weights.here = 1.0f;
    weights.below = 1.0f;
    weights.above = 1.0f;
    return weights;
  }
  weights.here = drift_weight(index, axis.count, axis.center, axis.reach);
  weights.below = drift_weight(index, axis.count, axis.center - axis.beside, axis.reach);
  weights.above = drift_weight(index, axis.count, axis.center + axis.beside, axis.reach);
  return weights;
}

// How much a cell of the given radius is in touch with the fluid: wholly where
// its center is outside the walls, and not at all one radius deep in them.
inline float drift_touch(Vec3f point, float radius, DriftField field) {
  if (field.data.shape.w == 0u) {
    return 1.0f;
  }
  float depth = 0.0f;
  for (uint index = 0u; index < field.constraint_count; ++index) {
    const ExternalConstraint constraint = field.constraints[index];
    if (constraint.kind != constraint_box && constraint.kind != constraint_cylinder) {
      continue;
    }
    const float distance =
        external_surface(point, constraint, field.degeneracy_epsilon).signed_distance;
    depth = std::max(depth, constraint.allowed_region == region_outside ? -distance : distance);
  }
  return std::max(0.0f, 1.0f - depth / radius);
}

// The velocity at a site, the mean of that on its two faces along each axis.
inline Vec3f drift_site_velocity(uint x, uint y, uint z, DriftField field) {
  const uint ny = field.data.shape.y;
  const uint nz = field.data.shape.z;
  const uint site = (x * ny + y) * nz + z;
  const uint y_face = (x * (ny + 1u) + y) * nz + z;
  const uint z_face = (x * ny + y) * (nz + 1u) + z;
  return (Vec3f{field.x_faces[site] + field.x_faces[site + ny * nz],
                field.y_faces[y_face] + field.y_faces[y_face + nz],
                field.z_faces[z_face] + field.z_faces[z_face + 1u]} *
          0.5f);
}

// A difference between two means, without what rounding alone may leave of one.
// Means that are equal then turn no cell, and a colony in a plane stays in it.
inline float drift_resolved(float difference, float speed) {
  return std::fabs(difference) > flow_rounding * speed ? difference : 0.0f;
}

// The fluid's velocity as a cell feels it, and its derivative along each axis.
struct DriftSurroundings {
  Vec3f velocity;
  Vec3f gradient[3];
};

// The sites along z whose weights are held at once.
inline constexpr uint drift_block = 8u;

inline DriftSurroundings drift_surroundings(Vec3f center, float radius, DriftField field) {
  const FlowDriftData data = field.data;
  const uint nx = data.shape.x;
  const uint ny = data.shape.y;
  const uint nz = data.shape.z;
  // A cell whose center has left the lattice is taken to be at its edge.
  const Vec3f point = Vec3f{drift_seat(center.x, data.origin.x, data.spacing.x, nx),
                            drift_seat(center.y, data.origin.y, data.spacing.y, ny),
                            drift_seat(center.z, data.origin.z, data.spacing.z, nz)};
  const DriftAxis along_x = drift_axis(point.x, radius, data.origin.x, data.spacing.x, nx);
  const DriftAxis along_y = drift_axis(point.y, radius, data.origin.y, data.spacing.y, ny);
  const DriftAxis along_z = drift_axis(point.z, radius, data.origin.z, data.spacing.z, nz);
  // The tent about the center, then those below and above it along each axis.
  Vec3f sums[7];
  float totals[7];
  for (uint tent = 0u; tent < 7u; ++tent) {
    sums[tent] = Vec3f{0.0f, 0.0f, 0.0f};
    totals[tent] = 0.0f;
  }
  // The mean speed about the center, by the sizes of its components.
  float speed = 0.0f;
  for (uint start = along_z.first; start <= along_z.last; start += drift_block) {
    const uint held = std::min(drift_block, along_z.last - start + 1u);
    DriftWeights z_weights[drift_block];
    for (uint index = 0u; index < held; ++index) {
      z_weights[index] = drift_weights(start + index, along_z);
    }
    for (uint x = along_x.first; x <= along_x.last; ++x) {
      const DriftWeights wx = drift_weights(x, along_x);
      for (uint y = along_y.first; y <= along_y.last; ++y) {
        const DriftWeights wy = drift_weights(y, along_y);
        for (uint index = 0u; index < held; ++index) {
          const uint z = start + index;
          const uint site = (x * ny + y) * nz + z;
          if (data.shape.w != 0u && field.solid[site] != 0u) {
            continue;
          }
          const Vec3f velocity = drift_site_velocity(x, y, z, field);
          const DriftWeights wz = z_weights[index];
          const float weights[7] = {
              wx.here * wy.here * wz.here,  wx.below * wy.here * wz.here,
              wx.above * wy.here * wz.here, wx.here * wy.below * wz.here,
              wx.here * wy.above * wz.here, wx.here * wy.here * wz.below,
              wx.here * wy.here * wz.above,
          };
          speed +=
              weights[0] * (std::fabs(velocity.x) + std::fabs(velocity.y) + std::fabs(velocity.z));
          for (uint tent = 0u; tent < 7u; ++tent) {
            sums[tent] = (sums[tent] + (velocity * weights[tent]));
            totals[tent] += weights[tent];
          }
        }
      }
    }
  }
  const float touch = drift_touch(point, radius, field);
  DriftSurroundings result;
  result.velocity = Vec3f{0.0f, 0.0f, 0.0f};
  if (totals[0] > 0.0f) {
    result.velocity = (sums[0] * (touch / totals[0]));
    speed = speed / totals[0];
  }
  for (uint axis = 0u; axis < 3u; ++axis) {
    const uint below = 1u + 2u * axis;
    const uint above = below + 1u;
    result.gradient[axis] = Vec3f{0.0f, 0.0f, 0.0f};
    // A tent that no fluid site is in has no mean to compare.
    if (totals[below] > 0.0f && totals[above] > 0.0f) {
      const Vec3f difference =
          ((sums[above] * (1.0f / totals[above])) - (sums[below] * (1.0f / totals[below])));
      result.gradient[axis] =
          (Vec3f{drift_resolved(difference.x, speed), drift_resolved(difference.y, speed),
                 drift_resolved(difference.z, speed)} *
           (touch / (2.0f * radius)));
    }
  }
  return result;
}

// The rate at which a rod along `axis` turns: the fluid's spin plus `lambda`
// times its strain along the rod.
inline Vec3f drift_turning(DriftSurroundings felt, Vec3f axis, float lambda) {
  const Vec3f along =
      (((felt.gradient[0] * axis.x) + (felt.gradient[1] * axis.y)) + (felt.gradient[2] * axis.z));
  const Vec3f across =
      Vec3f{dot(felt.gradient[0], axis), dot(felt.gradient[1], axis), dot(felt.gradient[2], axis)};
  const Vec3f strain = ((along + across) * 0.5f);
  const Vec3f spin = ((along - across) * 0.5f);
  return (spin + ((strain - (axis * dot(axis, strain))) * lambda));
}

// The Jeffery shape factor of a rod of length L and radius r, whose
// equivalent spheroid has aspect ratio (L + 2r) / 2r.
inline float drift_shape_factor(float length, float radius) {
  const float aspect = (length + 2.0f * radius) / (2.0f * radius);
  return (aspect * aspect - 1.0f) / (aspect * aspect + 1.0f);
}

// The velocity then angular velocity of `cell` at the midpoint of its free
// motion over `field.data.dt`, six floats per cell in `rates`. Returns a status.
inline uint flow_drift_rates_cell(uint cell, DriftField field, const float4* centers,
                                  const float4* axes, const uchar* fixed_cells, float* rates) {
  float* out = rates + 6u * cell;
  for (uint index = 0u; index < 6u; ++index) {
    out[index] = 0.0f;
  }
  if (fixed_cells[cell] != 0u) {
    return drift_ok;
  }
  const float4 center = centers[cell];
  const float4 rod = axes[cell];
  const Vec3f position = Vec3f{center.x, center.y, center.z};
  const Vec3f direction = Vec3f{rod.x, rod.y, rod.z};
  const float lambda = drift_shape_factor(center.w, rod.w);
  const DriftSurroundings start = drift_surroundings(position, rod.w, field);
  const float half_dt = field.data.dt * 0.5f;
  const Vec3f midpoint = (position + (start.velocity * half_dt));
  const Vec3f mid_direction =
      drift_normalized((direction + (drift_turning(start, direction, lambda) * half_dt)));
  if (dot(mid_direction, mid_direction) == 0.0f) {
    return drift_degenerate_direction;
  }
  const DriftSurroundings middle = drift_surroundings(midpoint, rod.w, field);
  // A direction turning at rate d is a rotation at angular velocity p x d.
  const Vec3f angular = cross(direction, drift_turning(middle, mid_direction, lambda));
  out[0] = middle.velocity.x;
  out[1] = middle.velocity.y;
  out[2] = middle.velocity.z;
  out[3] = angular.x;
  out[4] = angular.y;
  out[5] = angular.z;
  return drift_ok;
}

}  // namespace microsimulator::device

#pragma once

#include "cuda/device_types.cuh"
#include "cuda/kernels/vector_math.cuh"

namespace microsimulator::cuda::device {

using namespace microsimulator::shared;

// The projected Barzilai-Borwein solve of a contact system, one cell or one
// row at a time.
//
// A step from multipliers m with gaps g and step length s takes the projected
// multipliers m' = max(m - s g, 0). Each cell responds to m', each row takes
// its gap g' under that response, and each row contributes the terms
// (|m' - m|^2, (m' - m).(g' - g), |g' - g|^2, residual). The terms are summed
// in a fixed order, so a solve repeats exactly, and the sums set the next
// step length.
//
// An incidence entry is a row index shifted left by one, with the low bit set
// when the cell is the row's second cell. A cell's entries are in row order.

// The factor by which an axial load slows elongation.
__device__ inline float contact_growth_factor(uint law, float sensitivity, float free_load,
                                              float stall_load, float load) {
  if (law == growth_load_law_exponential) {
    return expf(-sensitivity * (load > 0.0f ? load : 0.0f));
  }
  if (law == growth_load_law_linear) {
    return fminf(fmaxf(1.0f - (load - free_load) / (stall_load - free_load), 0.0f), 1.0f);
  }
  return 1.0f;
}

// The multiplier of a row one projected step of length `length` on.
__device__ inline float contact_projected(float multiplier, float gap, float length) {
  float value = fmaf(-length, gap, multiplier);
  return value > 0.0f ? value : 0.0f;
}

// The multiplier of `row` the response is taken at: the multiplier itself, or
// with `project` the multiplier one projected step on.
__device__ inline float contact_multiplier_at(const float* multipliers, const float* gaps,
                                              float length, uint project, uint row) {
  return project != 0u ? contact_projected(multipliers[row], gaps[row], length) : multipliers[row];
}

// The response of `body` to the multipliers: its velocity and elongation rate
// in `linear_length`, its angular velocity and axial load in `rotation`.
__device__ inline ContactResponse contact_respond_body(
    uint body, const ContactRowData* rows, const ContactBodyData* bodies, const float* multipliers,
    const float* gaps, float length, uint project, const uint* incidence_offsets,
    const uint* incidence_entries, ContactSolveData solve) {
  float force_x = 0.0f;
  float force_y = 0.0f;
  float force_z = 0.0f;
  float torque_x = 0.0f;
  float torque_y = 0.0f;
  float torque_z = 0.0f;
  float load = 0.0f;
  for (uint offset = incidence_offsets[body]; offset < incidence_offsets[body + 1u]; ++offset) {
    uint entry = incidence_entries[offset];
    uint row = entry >> 1;
    float multiplier = contact_multiplier_at(multipliers, gaps, length, project, row);
    if (multiplier == 0.0f) {
      continue;
    }
    bool second = (entry & 1u) != 0u;
    float4 linear = second ? rows[row].second_linear : rows[row].first_linear;
    float4 angular = second ? rows[row].second_angular : rows[row].first_angular;
    force_x = fmaf(multiplier, linear.x, force_x);
    force_y = fmaf(multiplier, linear.y, force_y);
    force_z = fmaf(multiplier, linear.z, force_z);
    torque_x = fmaf(multiplier, angular.x, torque_x);
    torque_y = fmaf(multiplier, angular.y, torque_y);
    torque_z = fmaf(multiplier, angular.z, torque_z);
    load = fmaf(multiplier, linear.w, load);
  }
  ContactBodyData data = bodies[body];
  float translational = data.axis_mobility.w;
  float transverse = data.rates.x;
  float axial = data.rates.y;
  float nominal = data.rates.z;
  float4 axis = data.axis_mobility;
  float along =
      (axial - transverse) * fmaf(axis.x, torque_x, fmaf(axis.y, torque_y, (axis.z * torque_z)));
  float rate = nominal > 0.0f
                   ? nominal * contact_growth_factor(solve.law, solve.sensitivity, solve.free_load,
                                                     solve.stall_load, load)
                   : nominal;
  ContactResponse result;
  // A force moves a rod more easily along its axis than across it.
  float push = data.rates.w * fmaf(axis.x, force_x, fmaf(axis.y, force_y, axis.z * force_z));
  result.linear_length =
      make_float4(fmaf(force_x, translational, fmaf(axis.x, push, data.drift_linear.x)),
                  fmaf(force_y, translational, fmaf(axis.y, push, data.drift_linear.y)),
                  fmaf(force_z, translational, fmaf(axis.z, push, data.drift_linear.z)), rate);
  result.rotation =
      make_float4(fmaf(torque_x, transverse, fmaf(axis.x, along, data.drift_angular.x)),
                  fmaf(torque_y, transverse, fmaf(axis.y, along, data.drift_angular.y)),
                  fmaf(torque_z, transverse, fmaf(axis.z, along, data.drift_angular.z)), load);
  return result;
}

// The rate at which one side of a row closes under a cell's response.
__device__ inline float contact_side_rate(float4 linear, float4 angular, ContactResponse response) {
  float rate = linear.x * response.linear_length.x;
  rate = fmaf(linear.y, response.linear_length.y, rate);
  rate = fmaf(linear.z, response.linear_length.z, rate);
  rate = fmaf(angular.x, response.rotation.x, rate);
  rate = fmaf(angular.y, response.rotation.y, rate);
  rate = fmaf(angular.z, response.rotation.z, rate);
  return fmaf(-linear.w, response.linear_length.w, rate);
}

// The gap of `row` at `multiplier` under the response the cells hold.
__device__ inline float contact_row_gap(uint row, const ContactRowData* rows,
                                        const ContactResponse* response, float multiplier,
                                        ContactSolveData solve) {
  ContactRowData data = rows[row];
  float rate = contact_side_rate(data.first_linear, data.first_angular, response[data.first_slot]);
  if (data.second_slot != 0xffffffffu) {
    rate += contact_side_rate(data.second_linear, data.second_angular, response[data.second_slot]);
  }
  return fmaf(data.second_angular.w, multiplier, fmaf(solve.dt, rate, data.first_angular.w));
}

// How far a row is from its complementarity condition: a positive multiplier
// needs a zero gap and a zero multiplier a non-negative one. Infinite when
// either is not finite.
__device__ inline float contact_row_residual(float multiplier, float gap) {
  if (!isfinite(gap) || !isfinite(multiplier)) {
    return INFINITY;
  }
  if (multiplier > 0.0f) {
    return fabsf(gap);
  }
  return gap < 0.0f ? -gap : 0.0f;
}

// The gap of `row` at the multipliers themselves, stored in `gaps`, and the
// row's terms: its residual alone.
__device__ inline float4 contact_row_initial(uint row, const ContactRowData* rows,
                                             const ContactResponse* response,
                                             const float* multipliers, float* gaps,
                                             ContactSolveData solve) {
  float multiplier = multipliers[row];
  float gap = contact_row_gap(row, rows, response, multiplier, solve);
  gaps[row] = gap;
  return make_float4(0.0f, 0.0f, 0.0f, contact_row_residual(multiplier, gap));
}

// The projected step of `row` into `next_multipliers` and `next_gaps`, and
// the row's terms.
__device__ inline float4 contact_row_step(uint row, const ContactRowData* rows,
                                          const ContactResponse* response, const float* multipliers,
                                          const float* gaps, float* next_multipliers,
                                          float* next_gaps, float length, ContactSolveData solve) {
  float multiplier = contact_projected(multipliers[row], gaps[row], length);
  float gap = contact_row_gap(row, rows, response, multiplier, solve);
  next_multipliers[row] = multiplier;
  next_gaps[row] = gap;
  float step = multiplier - multipliers[row];
  float change = gap - gaps[row];
  return make_float4(step * step, step * change, change * change,
                     contact_row_residual(multiplier, gap));
}

// Two partial sums of terms: the first three components add and the fourth
// takes the larger.
__device__ inline float4 contact_terms_combine(float4 left, float4 right) {
  return make_float4(left.x + right.x, left.y + right.y, left.z + right.z,
                     left.w < right.w ? right.w : left.w);
}

// The sum of `count` terms, 1 <= count <= contact_reduction_width, in a fixed
// order: for stride = width / 2, ..., 1, element i takes
// element i + stride whenever i < stride and i + stride < count. A device
// runs each stride across a threadgroup, skipping the strides no element
// takes; the host runs this.
__device__ inline float4 contact_reduction_tree(float4* values, uint count) {
  for (uint stride = contact_reduction_width / 2u; stride > 0u; stride /= 2u) {
    for (uint lane = 0u; lane < stride && lane + stride < count; ++lane) {
      values[lane] = contact_terms_combine(values[lane], values[lane + stride]);
    }
  }
  return values[0];
}

// What a solve step's summed terms make of its progress: the iteration it
// counts, the residual it reports, whether the solve is done, and the next
// step length. The initial evaluation only sets the residual and the first
// step length. The two Barzilai-Borwein lengths alternate, and a vanishing
// step . change keeps the current length.
__device__ inline void contact_record_step(ContactSolveState& state, float4 sums,
                                           ContactSolveData solve, uint initial,
                                           float first_step_length, uint max_iterations) {
  bool stop = !(sums.w > solve.tolerance) || !isfinite(sums.w);
  if (initial != 0u) {
    state.step_length = first_step_length;
    state.residual = sums.w;
    state.iterations = 0u;
    state.done = stop || max_iterations == 0u ? 1u : 0u;
    return;
  }
  if (state.done != 0u) {
    return;
  }
  state.iterations += 1u;
  state.residual = sums.w;
  if (stop || state.iterations >= max_iterations) {
    state.done = 1u;
    return;
  }
  if (sums.y > 0.0f && sums.z > 0.0f) {
    float next = (state.iterations & 1u) != 0u ? sums.x / sums.y : sums.y / sums.z;
    if (isfinite(next) && next > 0.0f) {
      state.step_length = next;
    }
  }
}

// A bound on the diagonal of row `row`'s system: dt times what a unit
// multiplier does to its own gap, plus its compliance. The largest over the
// rows sets the first step length.
__device__ inline float contact_side_bound(float4 linear, float4 angular, ContactBodyData body) {
  float translational = body.axis_mobility.w;
  float transverse = body.rates.x;
  float axial = body.rates.y;
  float3 axis = make_float3(body.axis_mobility.x, body.axis_mobility.y, body.axis_mobility.z);
  float3 torque = make_float3(angular.x, angular.y, angular.z);
  float3 turn = ((torque * transverse) + (axis * ((axial - transverse) * dot(axis, torque))));
  float along = fmaf(axis.x, linear.x, fmaf(axis.y, linear.y, axis.z * linear.z));
  float value = linear.x * (linear.x * translational);
  value += linear.y * (linear.y * translational);
  value += linear.z * (linear.z * translational);
  value += along * (along * body.rates.w);
  value += angular.x * turn.x;
  value += angular.y * turn.y;
  value += angular.z * turn.z;
  return value;
}

__device__ inline float contact_row_bound(uint row, const ContactRowData* rows,
                                          const ContactBodyData* bodies, ContactSolveData solve) {
  ContactRowData data = rows[row];
  float entry = contact_side_bound(data.first_linear, data.first_angular, bodies[data.first_slot]);
  if (data.second_slot != 0xffffffffu) {
    entry += contact_side_bound(data.second_linear, data.second_angular, bodies[data.second_slot]);
  }
  return solve.dt * entry + data.second_angular.w;
}

}  // namespace microsimulator::cuda::device

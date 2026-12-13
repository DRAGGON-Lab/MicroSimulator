#pragma once

#include "cuda/device_types.cuh"
#include "cuda/kernels/vector_math.cuh"

namespace microsimulator::cuda::device {

using namespace microsimulator::shared;

#include "shared/contact_blocks.h"

// The projected Barzilai-Borwein solve of a contact system, one cell or one
// row at a time.
//
// A step from multipliers m with gaps g and step length s takes the projected
// multipliers m' = m - s g, each held to its row's bounds, which are zero and
// infinity for a contact. Each cell responds to m', each row takes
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

__device__ inline float contact_material_rate(float nominal, float load, ContactSolveData solve) {
  return nominal > 0.0f ? nominal * contact_growth_factor(solve.law, solve.sensitivity,
                                                          solve.free_load, solve.stall_load, load)
                        : nominal;
}

// A multiplier held to its row's bounds.
__device__ inline float contact_bounded(float value, float lower, float upper) {
  return value > lower ? (value < upper ? value : upper) : lower;
}

// The multiplier of a row one projected step of length `length` on.
__device__ inline float contact_projected(float multiplier, float gap, float length, float lower,
                                          float upper) {
  float value = fmaf(-length, gap, multiplier);
  return contact_bounded(value, lower, upper);
}

// How the next step moves from where `state` stands.
__device__ inline ContactSolveMove contact_solve_move(ContactSolveState state) {
  ContactSolveMove move;
  move.length = state.step_length;
  move.extrapolation = state.extrapolation;
  move.report = state.report;
  move.padding = 0u;
  return move;
}

// Where a row's multiplier goes in a step: from the projected step `iterate`
// on along its change from the last one.
__device__ inline float contact_extrapolated(float iterate, float last, float extrapolation,
                                             float lower, float upper) {
  float value = iterate + extrapolation * (iterate - last);
  return contact_bounded(value, lower, upper);
}

// The multiplier of `row` the response is taken at: the multiplier itself, or
// with `project` the one a step on. `gaps` holds each row's gap and then each
// row's projected step, `row_count` after it.
__device__ inline float contact_multiplier_at(const float* multipliers, const float* gaps,
                                              ContactSolveMove move, uint project, uint row,
                                              uint row_count, float lower, float upper) {
  if (project == 0u) {
    return multipliers[row];
  }
  float iterate = contact_projected(multipliers[row], gaps[row], move.length, lower, upper);
  return contact_extrapolated(iterate, gaps[row_count + row], move.extrapolation, lower, upper);
}

__device__ inline float roof_response(float4 point, const ContactRowData* rows,
                                      const float* multipliers, const float* gaps,
                                      ContactSolveMove move, uint project, uint count) {
  float displacement = 0;
  for (uint r = 0; r < count; ++r) {
    if (rows[r].kind != MS_ROW_ROOF) continue;
    float force = contact_multiplier_at(multipliers, gaps, move, project, r, count, 0.0f, INFINITY);
    if (force > 0) displacement += force * roof_kernel(point, rows[r].second_linear);
  }
  return displacement;
}

// The response of `body` to the multipliers: its velocity and elongation rate
// in `linear_length`, its angular velocity and axial load in `rotation`.
__device__ inline ContactResponse contact_respond_body(
    uint body, const ContactRowData* rows, const ContactBodyData* bodies, const float* multipliers,
    const float* gaps, ContactSolveMove move, uint project, const uint* incidence_offsets,
    const uint* incidence_entries, ContactSolveData solve) {
  ContactSum force_x_sum = {};
  ContactSum force_y_sum = {};
  ContactSum force_z_sum = {};
  ContactSum torque_x_sum = {};
  ContactSum torque_y_sum = {};
  ContactSum torque_z_sum = {};
  float load = 0.0f;
  for (uint offset = incidence_offsets[body]; offset < incidence_offsets[body + 1u]; ++offset) {
    uint entry = incidence_entries[offset];
    uint row = entry >> 1;
    float multiplier;
    if (project != 0u && rows[row].kind == MS_ROW_LINK) {
      uint first = rows[row].block;
      multiplier =
          contact_block_move(multipliers, gaps, move, first, solve.row_count, rows[row].upper)
              .next.v[row - first];
    } else {
      multiplier = contact_multiplier_at(multipliers, gaps, move, project, row, solve.row_count,
                                         rows[row].lower, rows[row].upper);
    }
    if (multiplier == 0.0f) {
      continue;
    }
    bool second = (entry & 1u) != 0u;
    float4 linear = second ? rows[row].second_linear : rows[row].first_linear;
    float4 angular = second ? rows[row].second_angular : rows[row].first_angular;
    if (solve.effective) {
      force_x_sum = contact_add(force_x_sum, multiplier * linear.x);
      force_y_sum = contact_add(force_y_sum, multiplier * linear.y);
      force_z_sum = contact_add(force_z_sum, multiplier * linear.z);
      torque_x_sum = contact_add(torque_x_sum, multiplier * angular.x);
      torque_y_sum = contact_add(torque_y_sum, multiplier * angular.y);
      torque_z_sum = contact_add(torque_z_sum, multiplier * angular.z);
    } else {
      force_x_sum.sum = fmaf(multiplier, linear.x, force_x_sum.sum);
      force_y_sum.sum = fmaf(multiplier, linear.y, force_y_sum.sum);
      force_z_sum.sum = fmaf(multiplier, linear.z, force_z_sum.sum);
      torque_x_sum.sum = fmaf(multiplier, angular.x, torque_x_sum.sum);
      torque_y_sum.sum = fmaf(multiplier, angular.y, torque_y_sum.sum);
      torque_z_sum.sum = fmaf(multiplier, angular.z, torque_z_sum.sum);
    }
    load = fmaf(multiplier, linear.w, load);
  }
  float force_x = force_x_sum.sum + force_x_sum.correction;
  float force_y = force_y_sum.sum + force_y_sum.correction;
  float force_z = force_z_sum.sum + force_z_sum.correction;
  float torque_x = torque_x_sum.sum + torque_x_sum.correction;
  float torque_y = torque_y_sum.sum + torque_y_sum.correction;
  float torque_z = torque_z_sum.sum + torque_z_sum.correction;
  // Outward traction can relieve compression. Never discard it per row.
  if (load < 0.0f) load = 0.0f;
  ContactBodyData data = bodies[body];
  float translational = data.axis_mobility.w;
  float transverse = data.rates.x;
  float axial = data.rates.y;
  float nominal = data.rates.z;
  float4 axis = data.axis_mobility;
  float along =
      (axial - transverse) * fmaf(axis.x, torque_x, fmaf(axis.y, torque_y, (axis.z * torque_z)));
  float rate = contact_material_rate(nominal, load, solve);
  // A cell's length also yields to its load as a spring's does, from the
  // load its compression already holds.
  rate = rate - data.drift_linear.w * (load - data.drift_angular.w);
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

// How far a row is from its complementarity condition: a multiplier between
// its bounds needs a zero gap, one at its lower bound a gap that is not
// negative, and one at its upper bound a gap that is not positive. Infinite
// when either is not finite.
__device__ inline float contact_row_residual(float multiplier, float gap, float lower,
                                             float upper) {
  if (!isfinite(gap) || !isfinite(multiplier)) {
    return INFINITY;
  }
  if (multiplier > lower) {
    if (multiplier < upper) {
      return fabsf(gap);
    }
    return gap > 0.0f ? gap : 0.0f;
  }
  if (!(lower < upper)) {
    return 0.0f;
  }
  return gap < 0.0f ? -gap : 0.0f;
}

__device__ inline float contact_link_residual(uint row, const ContactRowData* rows,
                                              const ContactResponse* response, ContactTriple force,
                                              ContactSolveData solve) {
  // One lane owns the block residual, including when a triple straddles groups.
  if (row != rows[row].block) return 0.0f;
  ContactTriple gap;
  for (uint j = 0; j < 3; ++j) {
    gap.v[j] = contact_row_gap(row + j, rows, response, force.v[j], solve);
  }
  return contact_block_error(force, gap, rows[row].second_angular.w, rows[row].upper);
}

// The gap of `row` at the multipliers themselves, stored in `gaps`, and the
// row's terms: its residual alone.
__device__ inline float4 contact_row_initial(uint row, const ContactRowData* rows,
                                             const ContactResponse* response,
                                             const float* multipliers, float* gaps,
                                             ContactSolveData solve) {
  float multiplier = multipliers[row];
  float gap = contact_row_gap(row, rows, response, multiplier, solve);
  if (rows[row].kind == MS_ROW_ROOF) {
    ContactSolveMove still = {};
    gap +=
        roof_response(rows[row].second_linear, rows, multipliers, gaps, still, 0u, solve.row_count);
  }
  gaps[row] = gap;
  gaps[solve.row_count + row] = multiplier;
  float residual;
  if (rows[row].kind == MS_ROW_LINK) {
    uint first = rows[row].block;
    ContactTriple force;
    for (uint j = 0; j < 3; ++j) force.v[j] = multipliers[first + j];
    residual = contact_link_residual(row, rows, response, force, solve);
  } else {
    residual = contact_row_residual(multiplier, gap, rows[row].lower, rows[row].upper);
  }
  return make_float4(0.0f, 0.0f, 0.0f, residual);
}

// The projected step of `row` into `next_multipliers` and `next_gaps`, and
// the row's terms.
__device__ inline float4 contact_row_step(uint row, const ContactRowData* rows,
                                          const ContactResponse* response, const float* multipliers,
                                          const float* gaps, float* next_multipliers,
                                          float* next_gaps, ContactSolveMove move,
                                          ContactSolveData solve) {
  float last = gaps[solve.row_count + row];
  float lower = rows[row].lower;
  float upper = rows[row].upper;
  float iterate, multiplier, residual, gap;
  if (rows[row].kind == MS_ROW_LINK) {
    uint base = rows[row].block;
    ContactBlockMove block =
        contact_block_move(multipliers, gaps, move, base, solve.row_count, upper);
    iterate = block.iterate.v[row - base];
    multiplier = block.next.v[row - base];
    gap = contact_row_gap(row, rows, response, multiplier, solve);
    residual = contact_link_residual(row, rows, response, block.next, solve);
  } else {
    iterate = contact_projected(multipliers[row], gaps[row], move.length, lower, upper);
    multiplier = contact_extrapolated(iterate, last, move.extrapolation, lower, upper);
    gap = contact_row_gap(row, rows, response, multiplier, solve);
    if (rows[row].kind == MS_ROW_ROOF)
      gap += roof_response(rows[row].second_linear, rows, multipliers, gaps, move, 1u,
                           solve.row_count);
    residual = contact_row_residual(multiplier, gap, lower, upper);
  }
  next_multipliers[row] = multiplier;
  next_gaps[row] = gap;
  next_gaps[solve.row_count + row] = iterate;
  float step = multiplier - multipliers[row];
  float change = gap - gaps[row];
  float first = step * step;
  if (move.report == contact_report_restart) {
    first = (multipliers[row] - iterate) * (iterate - last);
  } else if (move.report == contact_report_multipliers) {
    first = multiplier * multiplier;
  }
  return make_float4(first, step * change, change * change, residual);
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
// counts, the residual it reports, whether the solve is done, and how the
// next step moves. The initial evaluation only sets the residual and the
// first step length.
//
// The two Barzilai-Borwein lengths alternate at first, and a vanishing
// step . change keeps the current length. A solve that has not converged by
// contact_accelerate_after then takes steps of the length its curvature
// allows with Nesterov's extrapolation, which restarts whenever a step and
// the change it follows disagree. A solve is done at its tolerance, or at the
// residual that rounding leaves multipliers of this size with.
__device__ inline void contact_record_step(ContactSolveState& state, float4 sums,
                                           ContactSolveData solve, uint initial,
                                           float first_step_length, uint max_iterations) {
  if (initial != 0u) {
    state.step_length = first_step_length;
    state.residual = sums.w;
    state.iterations = 0u;
    state.done = !(sums.w > solve.tolerance) || !isfinite(sums.w) || max_iterations == 0u ? 1u : 0u;
    state.momentum = 1.0f;
    state.extrapolation = 0.0f;
    state.curvature = 0.0f;
    state.roundoff = first_step_length > 0.0f ? contact_roundoff / first_step_length : 0.0f;
    state.floor = 0.0f;
    state.report = contact_report_step;
    state.padding0 = 0u;
    state.padding1 = 0u;
    return;
  }
  if (state.done != 0u) {
    return;
  }
  state.iterations += 1u;
  state.residual = sums.w;
  if (state.report == contact_report_multipliers) {
    state.floor = fminf(state.roundoff * sqrtf(sums.x / (float)solve.row_count),
                        contact_floor_limit * solve.tolerance);
  }
  if (!(sums.w > fmaxf(solve.tolerance, state.floor)) || !isfinite(sums.w) ||
      state.iterations >= max_iterations) {
    state.done = 1u;
    return;
  }
  bool curved = sums.y > 0.0f && sums.z > 0.0f;
  // A change that rounding could account for says nothing of the curvature.
  float rounding = contact_rounding_margin * fmaxf(0.1f * solve.tolerance, state.floor);
  if (curved && state.iterations > contact_measure_after + contact_floor_interval &&
      sums.z > (float)solve.row_count * rounding * rounding && isfinite(sums.z / sums.y)) {
    state.curvature = fmaxf(state.curvature, sums.z / sums.y);
  }
  bool measure =
      state.iterations >= contact_measure_after && state.iterations % contact_floor_interval == 0u;
  if (state.iterations < contact_accelerate_after || !(state.curvature > 0.0f)) {
    if (curved && state.report == contact_report_step) {
      float next = (state.iterations & 1u) != 0u ? sums.x / sums.y : sums.y / sums.z;
      if (isfinite(next) && next > 0.0f) {
        state.step_length = next;
      }
    }
    state.report = measure ? contact_report_multipliers : contact_report_step;
    return;
  }
  if (state.report == contact_report_restart && sums.x > 0.0f) {
    state.momentum = 1.0f;
  }
  float momentum = 0.5f * (1.0f + sqrtf(1.0f + 4.0f * state.momentum * state.momentum));
  state.extrapolation = (state.momentum - 1.0f) / momentum;
  state.momentum = momentum;
  state.step_length = 1.0f / state.curvature;
  state.report = measure ? contact_report_multipliers : contact_report_restart;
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
  return solve.dt * entry + data.second_angular.w +
         (data.kind == MS_ROW_ROOF ? data.second_linear.w : 0.0f);
}

}  // namespace microsimulator::cuda::device

// Compiled into each native solver. Every lane reads the same immutable old
// triple. Recomputing two components avoids communication across a group
// boundary and lets the body response and the row update use the same iterate.
#if defined(__METAL_VERSION__)
#define MS_BLOCK inline
#define MS_INPUT device const
#define MS_SQRT sqrt
#elif defined(__CUDACC__)
#define MS_BLOCK __device__ inline
#define MS_INPUT const
#define MS_SQRT sqrtf
#else
#define MS_BLOCK inline
#define MS_INPUT const
#define MS_SQRT std::sqrt
#endif

struct ContactTriple {
  float v[3];
};

MS_BLOCK float contact_norm(ContactTriple x) {
  float scale = 0.0f;
  for (uint j = 0; j < 3; ++j) {
    float a = x.v[j] < 0 ? -x.v[j] : x.v[j];
    if (a != a) return INFINITY;
    scale = a > scale ? a : scale;
  }
  if (scale == 0.0f) return 0.0f;
  float sum = 0.0f;
  for (uint j = 0; j < 3; ++j) {
    float a = x.v[j] / scale;
    sum += a * a;
  }
  return scale * MS_SQRT(sum);
}

MS_BLOCK ContactTriple contact_project_ball(ContactTriple x, float limit) {
  float magnitude = contact_norm(x);
  if (magnitude > limit) {
    float factor = limit / magnitude;
    for (uint j = 0; j < 3; ++j) x.v[j] *= factor;
  }
  return x;
}

struct ContactBlockMove {
  ContactTriple iterate;
  ContactTriple next;
};

MS_BLOCK ContactBlockMove contact_block_move(MS_INPUT float* multipliers, MS_INPUT float* gaps,
                                             ContactSolveMove move, uint first, uint count,
                                             float limit) {
  ContactBlockMove result;
  for (uint j = 0; j < 3; ++j) {
    uint r = first + j;
    result.iterate.v[j] = multipliers[r] - move.length * gaps[r];
  }
  result.iterate = contact_project_ball(result.iterate, limit);
  for (uint j = 0; j < 3; ++j) {
    float x = result.iterate.v[j];
    result.next.v[j] = x + move.extrapolation * (x - gaps[count + first + j]);
  }
  result.next = contact_project_ball(result.next, limit);
  return result;
}

MS_BLOCK float contact_side_rate(float4 linear, float4 angular, ContactResponse response);

// The extension at the force limit supplies a displacement scale for all
// three components. A moving pole may almost cancel the initial stretch or
// the free drift. Keep the requested accuracy above roundoff in that sum. The
// joints of chains have no limit and need no scale.
MS_BLOCK float contact_block_scale(MS_INPUT ContactRowData* rows, ContactBodyData body, float dt) {
  ContactResponse free_motion = {body.drift_linear, body.drift_angular};
  free_motion.linear_length.w = body.rates.z + body.drift_linear.w * body.drift_angular.w;
  ContactTriple travel;
  for (uint j = 0; j < 3; ++j) {
    float offset = rows[j].first_angular.w;
    float speed = contact_side_rate(rows[j].first_linear, rows[j].first_angular, free_motion);
    travel.v[j] = (offset < 0 ? -offset : offset) + dt * (speed < 0 ? -speed : speed);
  }
  float extension = rows[0].second_angular.w * rows[0].upper;
  float rounding = (contact_roundoff / contact_link_fraction) * contact_norm(travel);
  return rounding > extension ? rounding : extension;
}

// For any positive scale, the force at equilibrium is unchanged by a
// projected step along the negative gap. Check its correction in both
// displacement units and fractions of the breaking force. Otherwise a
// short breaking extension can hide an unloaded but overstretched link. A
// spring with no limit answers for displacement alone, as a contact does.
MS_BLOCK float contact_block_error(ContactTriple force, ContactTriple gap, float scale, float limit,
                                   float tolerance) {
  if (!(limit < INFINITY)) return contact_norm(gap);
  if (!(scale > 0.0f && scale < INFINITY)) return INFINITY;
  ContactTriple position, trial;
  for (uint j = 0; j < 3; ++j) {
    position.v[j] = (force.v[j] / limit) * scale;
    trial.v[j] = position.v[j] - gap.v[j];
  }
  trial = contact_project_ball(trial, scale);
  for (uint j = 0; j < 3; ++j) trial.v[j] -= position.v[j];
  float error = contact_norm(trial);
  float relative = (error / scale) * (tolerance / contact_link_fraction);
  return relative > error ? relative : error;
}
#undef MS_BLOCK
#undef MS_INPUT
#undef MS_SQRT

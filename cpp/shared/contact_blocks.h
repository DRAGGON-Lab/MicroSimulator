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

// Keep the low part of the resultant. Near force balance a rounding
// error in a large wall reaction can dominate the small fluid drag.
struct ContactSum {
  float sum;
  float correction;
};
MS_BLOCK ContactSum contact_add(ContactSum acc, float x) {
  float t = acc.sum + x;
  float a = acc.sum < 0.0f ? -acc.sum : acc.sum;
  float b = x < 0.0f ? -x : x;
  acc.correction += a >= b ? (acc.sum - t) + x : (x - t) + acc.sum;
  acc.sum = t;
  return acc;
}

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

// Project in displacement units so the residual has the same dimension as a gap.
MS_BLOCK float contact_block_error(ContactTriple lambda, ContactTriple gap, float compliance,
                                   float limit) {
  ContactTriple trial;
  for (uint j = 0; j < 3; ++j) trial.v[j] = compliance * lambda.v[j] - gap.v[j];
  trial = contact_project_ball(trial, compliance * limit);
  for (uint j = 0; j < 3; ++j) trial.v[j] -= compliance * lambda.v[j];
  return contact_norm(trial);
}
// Convolution of 1/d with two identical Gaussian footprints. The
// normalized kernel is exp(-q) I0(q), q = d^2 / (8 sigma^2). Use its series
// near the origin (self term exactly one) and the scaled far-field expansion
// to avoid overflow. No discretization of the physical contact is required.
MS_BLOCK float roof_kernel(float4 target, float4 source) {
  float x = target.x - source.x;
  float y = target.y - source.y;
  float q = (x * x + y * y) * source.z;
  if (q >= 12.0f) {
    float t = 1.0f / q;
    float series =
        1.0f +
        t * (0.125f + t * (0.0703125f + t * (0.0732421875f + t * (0.1121521f + t * 0.227108f))));
    return source.w * 0.3989422804f * MS_SQRT(t) * series;
  }
  float term = 1.0f;
  float sum = 1.0f;
  for (uint k = 1; k <= 24; ++k) {
    term *= q * q / (4.0f * float(k * k));
    sum += term;
    if (term <= 1.0e-7f * sum) break;
  }
#if defined(__METAL_VERSION__)
  return source.w * exp(-q) * sum;
#elif defined(__CUDACC__)
  return source.w * expf(-q) * sum;
#else
  return source.w * std::exp(-q) * sum;
#endif
}

// The pressure is held fixed during the row solve. Eliminate the wall
// slip rows exactly, including the coupling to the rate of elongation.
// If R and y are the triangular factor and its last column, the quadratic
// drag potential is (|R v - y e|^2 + b e^2)/2. Solving R^T w = F gives
// v = R^-1 (w + y e), with extra axial load b e - y^T w.
MS_BLOCK float contact_material_rate(float nominal, float load, ContactSolveData solve);

MS_BLOCK ContactResponse contact_wall_response(ContactBodyData body, ContactSolveData solve,
                                               float fx, float fy, float fz, float tx, float ty,
                                               float tz, float load) {
  float u[6] = {fx, fy, fz, tx, ty, tz};
  for (uint i = 0; i < 6; ++i) {
    float f = u[i] + body.wall.drive[i];
    for (uint j = 0; j < i; ++j) f -= body.wall.r[j][i] * u[j];
    u[i] = body.wall.fixed ? 0 : f / body.wall.r[i][i];
    load -= body.wall.r[i][6] * u[i];
  }

  // Solve Q = max(0, load + b * e(Q)). The linear law has three
  // affine pieces. The exponential law is monotone with a bounded root.
  float b = body.wall.axial;
  float nominal = body.rates.z;
  float elastic = body.drift_linear.w;
  float held = body.drift_angular.w;
  float base = load + body.wall.bias + b * (elastic * held);
  float slope = 1.0f + b * elastic;
  float q = (base + b * nominal) / slope;
  if (nominal > 0 && b > 0 && q > 0) {
    if (solve.law == growth_load_law_linear && q > solve.free_load) {
      float k = b * nominal / (solve.stall_load - solve.free_load);
      q = base >= slope * solve.stall_load ? base / slope
                                           : (base + k * solve.stall_load) / (slope + k);
    } else if (solve.law == growth_load_law_exponential && solve.sensitivity > 0) {
      float lo = 0.0f, hi = q;
      for (uint j = 0; j < 24; ++j) {
        q = 0.5f * (lo + hi);
        if (slope * q < base + b * contact_material_rate(nominal, q, solve))
          lo = q;
        else
          hi = q;
      }
    }
  }
  q = q < 0 ? 0 : q;
  float e = contact_material_rate(nominal, q, solve) - elastic * (q - held);
  for (int i = 5; i >= 0; --i) {
    float value = u[i] + body.wall.r[i][6] * e;
    for (int j = i + 1; j < 6; ++j) value -= body.wall.r[i][j] * u[j];
    u[i] = body.wall.fixed ? 0 : value / body.wall.r[i][i];
  }
  ContactResponse result = {{u[0], u[1], u[2], e}, {u[3], u[4], u[5], q}};
  return result;
}

#undef MS_BLOCK
#undef MS_INPUT
#undef MS_SQRT

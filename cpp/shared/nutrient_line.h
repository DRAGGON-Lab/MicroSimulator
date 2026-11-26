// Backward Euler on a one-dimensional diffusion grid gives a positive
// tridiagonal system. Eliminate a row in terms of its excess diagonal over
// the right coupling. This avoids subtracting two nearly equal diffusion
// coefficients in the no-flux, large-time-step limit.
#if defined(__METAL_VERSION__)
#define MS_LINE_ADDRESS device
#define MS_LINE_FUNCTION inline
#elif defined(__CUDACC__)
#define MS_LINE_ADDRESS
#define MS_LINE_FUNCTION __device__ inline
#else
#define MS_LINE_ADDRESS
#define MS_LINE_FUNCTION inline
#endif

MS_LINE_FUNCTION void nutrient_line_eliminate(MS_LINE_ADDRESS const float* diagonal,
                                              MS_LINE_ADDRESS float* rhs,
                                              MS_LINE_ADDRESS float* upper, unsigned count,
                                              float diffusion) {
  float left_excess = 0.0F;
  float left_rhs = 0.0F;
  for (unsigned i = 0; i < count; ++i) {
    const float excess = diagonal[i] + left_excess;
    const float right = i + 1 < count ? diffusion : 0.0F;
    const float pivot = excess + right;
    rhs[i] = (rhs[i] + left_rhs) / pivot;
    upper[i] = right / pivot;
    left_excess = upper[i] * excess;
    left_rhs = right * rhs[i];
  }
  for (unsigned i = count - 1; i > 0; --i) rhs[i - 1] += upper[i - 1] * rhs[i];
}

// Eliminate a positive diffusion network using nonnegative conductances.
// The row's diagonal excess is its accumulation, loss and reservoir coupling.
// Forming Schur complements in these variables retains the constant mode in
// stiff closed chambers. Row i stores the edges to i+1 ... i+bandwidth.
MS_LINE_FUNCTION void nutrient_band_eliminate(MS_LINE_ADDRESS float* excess,
                                              MS_LINE_ADDRESS float* rhs,
                                              MS_LINE_ADDRESS float* edges, unsigned n,
                                              unsigned width) {
  for (unsigned i = 0; i < n; ++i) {
    const unsigned ends = n - i - 1 < width ? n - i - 1 : width;
    MS_LINE_ADDRESS float* row = edges + i * width;
    float pivot = excess[i];
    for (unsigned j = 0; j < ends; ++j) pivot += row[j];
    for (unsigned j = 0; j < ends; ++j) {
      const float fraction = row[j] / pivot;
      const unsigned neighbor = i + 1 + j;
      excess[neighbor] += fraction * excess[i];
      rhs[neighbor] += fraction * rhs[i];
      for (unsigned k = j + 1; k < ends; ++k)
        edges[neighbor * width + k - j - 1] += fraction * row[k];
      row[j] = fraction;
    }
    rhs[i] /= pivot;
  }
  for (unsigned end = n; end > 0; --end) {
    const unsigned i = end - 1;
    const unsigned count = n - i - 1 < width ? n - i - 1 : width;
    float x = rhs[i];
    for (unsigned j = 0; j < count; ++j) x += edges[i * width + j] * rhs[i + j + 1];
    rhs[i] = x;
  }
}

#undef MS_LINE_ADDRESS
#undef MS_LINE_FUNCTION

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv /- the series of log (1 + x) - log (1 - x) -/
public import Mathlib.Analysis.SpecificLimits.Basic /- the geometric series -/

/-!
# The drag of open fluid on a rod

In open fluid a cell is dragged as the prolate spheroid of its half length `a` and radius `r`.
With the eccentricity `e = √(1 - r²/a²)` and the *span* `L = log((1 + e) / (1 - e))`, the four
resistances, each as a multiple of a sphere's of radius `a`, are (Kim and Karrila 1991)

  along the axis    `(8/3) e³ / ((1 + e²) L - 2e)`,
  across the axis   `(16/3) e³ / (2e + (3e² - 1) L)`,
  spin about it     `(4/3) e³ (1 - e²) / (2e - (1 - e²) L)`,
  tumbling          `(4/3) e³ (2 - e²) / ((1 + e²) L - 2e)`,

times `6 π μ a` for the two translations and `8 π μ a³` for the two rotations.

Each is a quotient whose numerator and denominator both vanish at the sphere, `e = 0`, so the
formulas are only usable if the denominators keep one sign. They do. From the series
`L = 2 (e + e³/3 + e⁵/5 + ⋯)`,

  `2e + (2/3) e³ + (2/5) e⁵ ≤ L < 2e / (1 - e²)`   for `0 < e < 1`,

and from these two bounds every denominator is positive, so every resistance is positive, and a
rod is dragged at least as hard across its axis as along it.

Close to a sphere the quotients lose their digits, and the kernel switches to rational series in
`e²`, which take the sphere's values at `e = 0`. That those series are the expansions of the
closed forms, to within `e⁶` where the kernel uses them, is proved in `SpheroidSeries`.

The engine computes these in `step_spheroid_drag`, in `cpp/cpu/kernels/contact_step.hpp`,
`cpp/cuda/kernels/contact_step.cuh`, and `cpp/metal/kernels/contact_step_kernels.metal`.
-/

@[expose] public section

open Real

namespace MicroSimulator

variable {e s : ℝ}

/-- **The span** of a spheroid of eccentricity `e`, `L = log((1 + e) / (1 - e))`. -/
noncomputable def span (e : ℝ) : ℝ :=
  log ((1 + e) / (1 - e))

/-- The span is a difference of logarithms. -/
theorem span_eq (e_pos : 0 < e) (e_lt_one : e < 1) : span e = log (1 + e) - log (1 - e) :=
  Real.log_div (by linarith) (by linarith)

/-- **The span from below**, by the first three terms of its series. -/
theorem le_span (e_pos : 0 < e) (e_lt_one : e < 1) :
    2 * e + 2 / 3 * e ^ 3 + 2 / 5 * e ^ 5 ≤ span e := by
  have series := hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, e_lt_one⟩)
  have partial_sum := sum_le_hasSum (Finset.range 3) (fun k _ => by positivity) series
  rw [span_eq e_pos e_lt_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at partial_sum
  norm_num at partial_sum
  linarith

/-- **The span from above**, by the geometric series. -/
theorem span_lt (e_pos : 0 < e) (e_lt_one : e < 1) : span e < 2 * e / (1 - e ^ 2) := by
  have series := hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, e_lt_one⟩)
  have square_lt_one : e ^ 2 < 1 := by nlinarith
  have geometric := (hasSum_geometric_of_lt_one (sq_nonneg e) square_lt_one).mul_left (2 * e)
  have termwise : ∀ k : ℕ,
      (2 : ℝ) * (1 / (2 * k + 1)) * e ^ (2 * k + 1) ≤ 2 * e * (e ^ 2) ^ k := by
    intro k
    have power : e ^ (2 * k + 1) = e * (e ^ 2) ^ k := by
      rw [pow_succ, pow_mul]
      ring
    have power_nonneg : 0 ≤ e * (e ^ 2) ^ k := by positivity
    have share : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have index_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    rw [power]
    nlinarith
  have strict : (2 : ℝ) * (1 / (2 * (1 : ℕ) + 1)) * e ^ (2 * 1 + 1) < 2 * e * (e ^ 2) ^ 1 := by
    have cube_pos : 0 < e ^ 3 := by positivity
    norm_num
    nlinarith
  have bound := hasSum_lt termwise strict series geometric
  rw [span_eq e_pos e_lt_one]
  rwa [← div_eq_mul_inv] at bound

/-- **The denominator of the two resistances along the axis**, `(1 + e²) L - 2e`. -/
noncomputable def lengthwise (e : ℝ) : ℝ :=
  (1 + e ^ 2) * span e - 2 * e

/-- **The resistance to motion along the axis**, as a multiple of the sphere's. -/
noncomputable def openAlong (e : ℝ) : ℝ :=
  8 / 3 * e ^ 3 / lengthwise e

/-- **The resistance to motion across the axis**, as a multiple of the sphere's. -/
noncomputable def openAcross (e : ℝ) : ℝ :=
  16 / 3 * e ^ 3 / (2 * e + (3 * e ^ 2 - 1) * span e)

/-- **The resistance to spin about the axis**, as a multiple of the sphere's. -/
noncomputable def openSpin (e : ℝ) : ℝ :=
  4 / 3 * e ^ 3 * (1 - e ^ 2) / (2 * e - (1 - e ^ 2) * span e)

/-- **The resistance to tumbling**, as a multiple of the sphere's. -/
noncomputable def openTumble (e : ℝ) : ℝ :=
  4 / 3 * e ^ 3 * (2 - e ^ 2) / lengthwise e

/-- The denominator along the axis is positive. -/
theorem lengthwise_pos (e_pos : 0 < e) (e_lt_one : e < 1) : 0 < lengthwise e := by
  have lower := le_span e_pos e_lt_one
  have cube_pos : 0 < e ^ 3 := by positivity
  have fifth_pos : 0 < e ^ 5 := by positivity
  unfold lengthwise
  nlinarith [sq_nonneg e]

/-- The denominator across the axis is positive. -/
theorem across_denominator_pos (e_pos : 0 < e) (e_lt_one : e < 1) :
    0 < 2 * e + (3 * e ^ 2 - 1) * span e := by
  have lower := le_span e_pos e_lt_one
  have span_pos : 0 < span e := by
    have cube_pos : 0 < e ^ 3 := by positivity
    have fifth_pos : 0 < e ^ 5 := by positivity
    linarith
  rcases le_total 0 (3 * e ^ 2 - 1) with slender | round
  · have product := mul_nonneg slender span_pos.le
    linarith
  · have upper := span_lt e_pos e_lt_one
    have room : 0 < 1 - e ^ 2 := by nlinarith
    have scaled : (1 - e ^ 2) * span e < 2 * e := by
      rw [lt_div_iff₀ room] at upper
      linarith
    nlinarith [sq_nonneg e]

/-- The denominator of the spin is positive. -/
theorem spin_denominator_pos (e_pos : 0 < e) (e_lt_one : e < 1) :
    0 < 2 * e - (1 - e ^ 2) * span e := by
  have upper := span_lt e_pos e_lt_one
  have room : 0 < 1 - e ^ 2 := by nlinarith
  rw [lt_div_iff₀ room] at upper
  linarith

/-- **The resistance along the axis is positive.** -/
theorem openAlong_pos (e_pos : 0 < e) (e_lt_one : e < 1) : 0 < openAlong e := by
  have denominator := lengthwise_pos e_pos e_lt_one
  unfold openAlong
  positivity

/-- **The resistance across the axis is positive.** -/
theorem openAcross_pos (e_pos : 0 < e) (e_lt_one : e < 1) : 0 < openAcross e := by
  have denominator := across_denominator_pos e_pos e_lt_one
  unfold openAcross
  positivity

/-- **The resistance to spin is positive.** -/
theorem openSpin_pos (e_pos : 0 < e) (e_lt_one : e < 1) : 0 < openSpin e := by
  have denominator := spin_denominator_pos e_pos e_lt_one
  have room : 0 < 1 - e ^ 2 := by nlinarith
  unfold openSpin
  positivity

/-- **The resistance to tumbling is positive.** -/
theorem openTumble_pos (e_pos : 0 < e) (e_lt_one : e < 1) : 0 < openTumble e := by
  have denominator := lengthwise_pos e_pos e_lt_one
  have room : 0 < 2 - e ^ 2 := by nlinarith
  unfold openTumble
  positivity

/-- **A rod is dragged at least as hard across its axis as along it.** -/
theorem openAlong_le_openAcross (e_pos : 0 < e) (e_lt_one : e < 1) :
    openAlong e ≤ openAcross e := by
  have along_denominator := lengthwise_pos e_pos e_lt_one
  have across_denominator := across_denominator_pos e_pos e_lt_one
  have lower := le_span e_pos e_lt_one
  have cube_pos : 0 < e ^ 3 := by positivity
  have fifth_pos : 0 < e ^ 5 := by positivity
  have seventh_le : e ^ 7 ≤ e ^ 5 := by
    have square_le : e ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have room : 0 < 3 - e ^ 2 := by nlinarith
  have weighed := mul_le_mul_of_nonneg_left lower room.le
  have comparison : 2 * e + (3 * e ^ 2 - 1) * span e ≤ 2 * lengthwise e := by
    unfold lengthwise
    nlinarith
  unfold openAlong openAcross
  rw [div_le_div_iff₀ along_denominator across_denominator]
  nlinarith [mul_le_mul_of_nonneg_left comparison cube_pos.le]

/-! ## Close to a sphere -/

/-- **The resistance along the axis close to a sphere**, in `s = e²`. -/
noncomputable def nearAlong (s : ℝ) : ℝ :=
  1 / (1 + 2 / 5 * s + 9 / 35 * s ^ 2)

/-- **The resistance across the axis close to a sphere**, in `s = e²`. -/
noncomputable def nearAcross (s : ℝ) : ℝ :=
  1 / (1 + 3 / 10 * s + 6 / 35 * s ^ 2)

/-- **The resistance to spin close to a sphere**, in `s = e²`. -/
noncomputable def nearSpin (s : ℝ) : ℝ :=
  (1 - s) / (1 + 1 / 5 * s + 3 / 35 * s ^ 2)

/-- **The resistance to tumbling close to a sphere**, in `s = e²`. -/
noncomputable def nearTumble (s : ℝ) : ℝ :=
  1 / 2 * (2 - s) * nearAlong s

/-- **At the sphere every resistance is the sphere's.** -/
theorem near_sphere :
    nearAlong 0 = 1 ∧ nearAcross 0 = 1 ∧ nearSpin 0 = 1 ∧ nearTumble 0 = 1 := by
  norm_num [nearAlong, nearAcross, nearSpin, nearTumble]

/-- **Close to a sphere a rod is dragged at least as hard across its axis as along it.** -/
theorem nearAlong_le_nearAcross (s_nonneg : 0 ≤ s) : nearAlong s ≤ nearAcross s := by
  unfold nearAlong nearAcross
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg s]

end MicroSimulator

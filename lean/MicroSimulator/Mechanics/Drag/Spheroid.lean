module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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

and from these two bounds every denominator is positive, so every resistance is positive. A rod
is dragged at least as hard across its axis as along it, and it resists tumbling at least as hard
as spin.
-/

@[expose] public section

open Real

namespace MicroSimulator

variable {e : ℝ}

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

/-- **The span from above**, by three terms of its series and a geometric tail, for every
eccentricity. -/
theorem span_le_tail (e_pos : 0 < e) (e_lt_one : e < 1) :
    span e ≤ 2 * e + 2 / 3 * e ^ 3 + 2 / 5 * e ^ 5 + 2 / 7 * e ^ 7 / (1 - e ^ 2) := by
  have series := hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, e_lt_one⟩)
  have tail := (hasSum_nat_add_iff' 3).mpr series
  have square_lt_one : e ^ 2 < 1 := by nlinarith
  have geometric :=
    (hasSum_geometric_of_lt_one (sq_nonneg e) square_lt_one).mul_left (2 / 7 * e ^ 7)
  have termwise : ∀ k : ℕ,
      (2 : ℝ) * (1 / (2 * ((k + 3 : ℕ) : ℝ) + 1)) * e ^ (2 * (k + 3) + 1)
        ≤ 2 / 7 * e ^ 7 * (e ^ 2) ^ k := by
    intro k
    have power : e ^ (2 * (k + 3) + 1) = e ^ 7 * (e ^ 2) ^ k := by
      rw [show 2 * (k + 3) + 1 = 7 + 2 * k by ring, pow_add, pow_mul]
    have power_nonneg : 0 ≤ e ^ 7 * (e ^ 2) ^ k := by positivity
    have share : (1 : ℝ) / (2 * ((k + 3 : ℕ) : ℝ) + 1) ≤ 1 / 7 := by
      have index_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      linarith
    rw [power]
    nlinarith
  have bound := hasSum_le termwise tail geometric
  rw [span_eq e_pos e_lt_one, div_eq_mul_inv (2 / 7 * e ^ 7)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at bound
  norm_num at bound
  linarith

/-- **A rod resists spin about its axis no more than tumbling.** -/
theorem openSpin_le_openTumble (e_pos : 0 < e) (e_lt_one : e < 1) :
    openSpin e ≤ openTumble e := by
  have spin_denominator := spin_denominator_pos e_pos e_lt_one
  have tumble_denominator := lengthwise_pos e_pos e_lt_one
  have gap : 2 * e * (2 / 3 * e ^ 2 + 2 / 15 * e ^ 4) ≤ 2 * e - (1 - e ^ 2) * span e := by
    have upper := span_le_tail e_pos e_lt_one
    have room : 0 < 1 - e ^ 2 := by nlinarith
    have seventh_pos : 0 < e ^ 7 := by positivity
    have scaled := mul_le_mul_of_nonneg_left upper room.le
    have cancel : (1 - e ^ 2) * (2 / 7 * e ^ 7 / (1 - e ^ 2)) = 2 / 7 * e ^ 7 := by
      field_simp
    rw [mul_add, cancel] at scaled
    nlinarith
  have cube_pos : 0 < e ^ 3 := by positivity
  have fifth_pos : 0 < e ^ 5 := by positivity
  have weaker : 2 * e * (2 / 3 * e ^ 2) ≤ 2 * e - (1 - e ^ 2) * span e := by nlinarith
  have scaled := mul_le_mul_of_nonneg_left weaker cube_pos.le
  unfold openSpin openTumble
  rw [div_le_div_iff₀ spin_denominator tumble_denominator]
  unfold lengthwise
  nlinarith

end MicroSimulator

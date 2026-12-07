module

public import MicroSimulator.Scheme.Contact.SpheroidDrag /- the closed forms and the series -/

/-!
# The drag series close to a sphere

`SpheroidDrag` states the four resistances of a prolate spheroid as closed forms in the
eccentricity `e` and the *span* `L = log((1 + e) / (1 - e))`, and the rational series in `e²`
that the kernel uses in their place where `e² < 0.05`. Here the switch is proved sound: for
`0 < e` and `e² ≤ 1/20` each series is within `e⁶` of its closed form,

  `|openAlong e - nearAlong (e²)| ≤ e⁶`,

and the same for the resistance across the axis, to spin, and to tumbling.

The argument rests on the span to the ninth power of `e`. From the series
`L = 2 (e + e³/3 + e⁵/5 + ⋯)`, a partial sum bounds the span from below, and the terms from
`e⁹` on are at most a geometric series of ratio `e² ≤ 1/20`, so

  `2e + (2/3) e³ + (2/5) e⁵ + (2/7) e⁷ ≤ L ≤ 2e + (2/3) e³ + (2/5) e⁵ + (2/7) e⁷ + (1/4) e⁹`.

Each closed form is `n / d` with `d` a denominator that is linear in `L`, and each series is
`m / D` with `D` a polynomial in `e²`, so that

  `n / d - m / D = (n D - m d) / (d D)`.

Between the two bounds on the span the denominator `d` differs from its leading polynomial by a
multiple of `e⁹`: for the resistance along the axis,

  `(8/3) e³ D ≤ d ≤ (8/3) e³ D + (2/7) e⁹ + (1/4) e⁹ (1 + e²)`,

and `d D` is at least `(8/3) e³`, so the quotient is at most a fraction of `e⁶`. The other two
denominators are bounded the same way. The resistance to tumbling is the resistance along the
axis times `(2 - e²) / 2`, in the closed form and in the series alike, and that factor is at
most one.

The engine computes these in `step_spheroid_drag`, in `cpp/cpu/kernels/contact_step.hpp`,
`cpp/cuda/kernels/contact_step.cuh`, and `cpp/metal/kernels/contact_step_kernels.metal`.
-/

@[expose] public section

open Real

namespace MicroSimulator

variable {e : ℝ}

/-- **The span from below**, by the first four terms of its series. -/
theorem series_le_span (e_pos : 0 < e) (e_lt_one : e < 1) :
    2 * e + 2 / 3 * e ^ 3 + 2 / 5 * e ^ 5 + 2 / 7 * e ^ 7 ≤ span e := by
  have series := hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, e_lt_one⟩)
  have partial_sum := sum_le_hasSum (Finset.range 4) (fun k _ => by positivity) series
  rw [span_eq e_pos e_lt_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at partial_sum
  norm_num at partial_sum
  linarith

/-- **The span from above close to a sphere**, by four terms of its series and a geometric
tail. -/
theorem span_le_series (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    span e ≤ 2 * e + 2 / 3 * e ^ 3 + 2 / 5 * e ^ 5 + 2 / 7 * e ^ 7 + 1 / 4 * e ^ 9 := by
  have e_lt_one : e < 1 := by nlinarith
  have series := hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, e_lt_one⟩)
  have tail := (hasSum_nat_add_iff' 4).mpr series
  have square_lt_one : e ^ 2 < 1 := by linarith
  have geometric :=
    (hasSum_geometric_of_lt_one (sq_nonneg e) square_lt_one).mul_left (2 / 9 * e ^ 9)
  have termwise : ∀ k : ℕ,
      (2 : ℝ) * (1 / (2 * ((k + 4 : ℕ) : ℝ) + 1)) * e ^ (2 * (k + 4) + 1)
        ≤ 2 / 9 * e ^ 9 * (e ^ 2) ^ k := by
    intro k
    have power : e ^ (2 * (k + 4) + 1) = e ^ 9 * (e ^ 2) ^ k := by
      rw [show 2 * (k + 4) + 1 = 9 + 2 * k by ring, pow_add, pow_mul]
    have power_nonneg : 0 ≤ e ^ 9 * (e ^ 2) ^ k := by positivity
    have share : (1 : ℝ) / (2 * ((k + 4 : ℕ) : ℝ) + 1) ≤ 1 / 9 := by
      have index_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      linarith
    rw [power]
    nlinarith
  have bound := hasSum_le termwise tail geometric
  have ninth_pos : 0 < e ^ 9 := by positivity
  have room : 0 < 1 - e ^ 2 := by linarith
  have tail_le : 2 / 9 * e ^ 9 * (1 - e ^ 2)⁻¹ ≤ 1 / 4 * e ^ 9 := by
    rw [← div_eq_mul_inv, div_le_iff₀ room]
    nlinarith
  rw [span_eq e_pos e_lt_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at bound
  norm_num at bound
  linarith

/-- Close to a sphere the series for the resistance along the axis is within `e⁶` of the
closed form. -/
theorem abs_openAlong_sub_nearAlong_le (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openAlong e - nearAlong (e ^ 2)| ≤ e ^ 6 := by
  have e_lt_one : e < 1 := by nlinarith
  have lower := series_le_span e_pos e_lt_one
  have upper := span_le_series e_pos near_sphere
  have denominator := lengthwise_pos e_pos e_lt_one
  have cube_pos : 0 < e ^ 3 := by positivity
  have sixth_pos : 0 < e ^ 6 := by positivity
  have ninth_pos : 0 < e ^ 9 := by positivity
  have series_pos : 0 < 1 + 2 / 5 * e ^ 2 + 9 / 35 * (e ^ 2) ^ 2 := by positivity
  have one_le_series : 1 ≤ 1 + 2 / 5 * e ^ 2 + 9 / 35 * (e ^ 2) ^ 2 := by nlinarith [sq_nonneg e]
  have weight : 0 ≤ 1 + e ^ 2 := by positivity
  have from_below := mul_le_mul_of_nonneg_left lower weight
  have from_above := mul_le_mul_of_nonneg_left upper weight
  have denominator_ge :
      8 / 3 * e ^ 3 * (1 + 2 / 5 * e ^ 2 + 9 / 35 * (e ^ 2) ^ 2) ≤ lengthwise e := by
    unfold lengthwise
    nlinarith
  have denominator_le :
      lengthwise e ≤ 8 / 3 * e ^ 3 * (1 + 2 / 5 * e ^ 2 + 9 / 35 * (e ^ 2) ^ 2)
        + (2 / 7 + 1 / 4 * (1 + e ^ 2)) * e ^ 9 := by
    unfold lengthwise
    nlinarith
  have cube_le : 8 / 3 * e ^ 3 ≤ lengthwise e := by nlinarith
  have product_ge :
      8 / 3 * e ^ 3 ≤ lengthwise e * (1 + 2 / 5 * e ^ 2 + 9 / 35 * (e ^ 2) ^ 2) := by
    nlinarith
  have scaled := mul_le_mul_of_nonneg_left product_ge sixth_pos.le
  have ninth : e ^ 6 * (8 / 3 * e ^ 3) = 8 / 3 * e ^ 9 := by ring
  have difference : openAlong e - nearAlong (e ^ 2)
      = (8 / 3 * e ^ 3 * (1 + 2 / 5 * e ^ 2 + 9 / 35 * (e ^ 2) ^ 2) - lengthwise e)
        / (lengthwise e * (1 + 2 / 5 * e ^ 2 + 9 / 35 * (e ^ 2) ^ 2)) := by
    unfold openAlong nearAlong
    field_simp
  rw [difference, abs_div, abs_of_pos (mul_pos denominator series_pos),
    div_le_iff₀ (mul_pos denominator series_pos), abs_le]
  constructor <;> nlinarith

/-- Close to a sphere the series for the resistance across the axis is within `e⁶` of the
closed form. -/
theorem abs_openAcross_sub_nearAcross_le (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openAcross e - nearAcross (e ^ 2)| ≤ e ^ 6 := by
  have e_lt_one : e < 1 := by nlinarith
  have lower := series_le_span e_pos e_lt_one
  have upper := span_le_series e_pos near_sphere
  have denominator := across_denominator_pos e_pos e_lt_one
  have cube_pos : 0 < e ^ 3 := by positivity
  have sixth_pos : 0 < e ^ 6 := by positivity
  have ninth_pos : 0 < e ^ 9 := by positivity
  have series_pos : 0 < 1 + 3 / 10 * e ^ 2 + 6 / 35 * (e ^ 2) ^ 2 := by positivity
  have one_le_series : 1 ≤ 1 + 3 / 10 * e ^ 2 + 6 / 35 * (e ^ 2) ^ 2 := by
    nlinarith [sq_nonneg e]
  have weight : 0 ≤ 1 - 3 * e ^ 2 := by linarith
  have from_below := mul_le_mul_of_nonneg_left lower weight
  have from_above := mul_le_mul_of_nonneg_left upper weight
  have denominator_ge :
      16 / 3 * e ^ 3 * (1 + 3 / 10 * e ^ 2 + 6 / 35 * (e ^ 2) ^ 2)
        ≤ 2 * e + (3 * e ^ 2 - 1) * span e := by
    nlinarith
  have denominator_le :
      2 * e + (3 * e ^ 2 - 1) * span e
        ≤ 16 / 3 * e ^ 3 * (1 + 3 / 10 * e ^ 2 + 6 / 35 * (e ^ 2) ^ 2) + 6 / 7 * e ^ 9 := by
    nlinarith
  have cube_le : 16 / 3 * e ^ 3 ≤ 2 * e + (3 * e ^ 2 - 1) * span e := by nlinarith
  have product_ge :
      16 / 3 * e ^ 3
        ≤ (2 * e + (3 * e ^ 2 - 1) * span e) * (1 + 3 / 10 * e ^ 2 + 6 / 35 * (e ^ 2) ^ 2) := by
    nlinarith
  have scaled := mul_le_mul_of_nonneg_left product_ge sixth_pos.le
  have ninth : e ^ 6 * (16 / 3 * e ^ 3) = 16 / 3 * e ^ 9 := by ring
  have difference : openAcross e - nearAcross (e ^ 2)
      = (16 / 3 * e ^ 3 * (1 + 3 / 10 * e ^ 2 + 6 / 35 * (e ^ 2) ^ 2)
          - (2 * e + (3 * e ^ 2 - 1) * span e))
        / ((2 * e + (3 * e ^ 2 - 1) * span e)
          * (1 + 3 / 10 * e ^ 2 + 6 / 35 * (e ^ 2) ^ 2)) := by
    unfold openAcross nearAcross
    rw [div_sub_div _ _ denominator.ne' series_pos.ne']
    ring
  rw [difference, abs_div, abs_of_pos (mul_pos denominator series_pos),
    div_le_iff₀ (mul_pos denominator series_pos), abs_le]
  constructor <;> nlinarith

/-- Close to a sphere the series for the resistance to spin is within `e⁶` of the closed
form. -/
theorem abs_openSpin_sub_nearSpin_le (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openSpin e - nearSpin (e ^ 2)| ≤ e ^ 6 := by
  have e_lt_one : e < 1 := by nlinarith
  have lower := series_le_span e_pos e_lt_one
  have upper := span_le_series e_pos near_sphere
  have denominator := spin_denominator_pos e_pos e_lt_one
  have cube_pos : 0 < e ^ 3 := by positivity
  have sixth_pos : 0 < e ^ 6 := by positivity
  have ninth_pos : 0 < e ^ 9 := by positivity
  have series_pos : 0 < 1 + 1 / 5 * e ^ 2 + 3 / 35 * (e ^ 2) ^ 2 := by positivity
  have one_le_series : 1 ≤ 1 + 1 / 5 * e ^ 2 + 3 / 35 * (e ^ 2) ^ 2 := by
    nlinarith [sq_nonneg e]
  have weight : 0 ≤ 1 - e ^ 2 := by linarith
  have weight_le : 1 - e ^ 2 ≤ 1 := by nlinarith [sq_nonneg e]
  have from_below := mul_le_mul_of_nonneg_left lower weight
  have from_above := mul_le_mul_of_nonneg_left upper weight
  have denominator_ge :
      4 / 3 * e ^ 3 * (1 + 1 / 5 * e ^ 2 + 3 / 35 * (e ^ 2) ^ 2)
        ≤ 2 * e - (1 - e ^ 2) * span e := by
    nlinarith
  have denominator_le :
      2 * e - (1 - e ^ 2) * span e
        ≤ 4 / 3 * e ^ 3 * (1 + 1 / 5 * e ^ 2 + 3 / 35 * (e ^ 2) ^ 2) + 2 / 7 * e ^ 9 := by
    nlinarith
  have cube_le : 4 / 3 * e ^ 3 ≤ 2 * e - (1 - e ^ 2) * span e := by nlinarith
  have product_ge :
      4 / 3 * e ^ 3
        ≤ (2 * e - (1 - e ^ 2) * span e) * (1 + 1 / 5 * e ^ 2 + 3 / 35 * (e ^ 2) ^ 2) := by
    nlinarith
  have scaled := mul_le_mul_of_nonneg_left product_ge sixth_pos.le
  have ninth : e ^ 6 * (4 / 3 * e ^ 3) = 4 / 3 * e ^ 9 := by ring
  have gap_nonneg : 0 ≤ 2 * e - (1 - e ^ 2) * span e
      - 4 / 3 * e ^ 3 * (1 + 1 / 5 * e ^ 2 + 3 / 35 * (e ^ 2) ^ 2) := by linarith
  have weighed_gap := mul_le_mul_of_nonneg_right weight_le gap_nonneg
  have difference : openSpin e - nearSpin (e ^ 2)
      = (1 - e ^ 2) * (4 / 3 * e ^ 3 * (1 + 1 / 5 * e ^ 2 + 3 / 35 * (e ^ 2) ^ 2)
          - (2 * e - (1 - e ^ 2) * span e))
        / ((2 * e - (1 - e ^ 2) * span e) * (1 + 1 / 5 * e ^ 2 + 3 / 35 * (e ^ 2) ^ 2)) := by
    unfold openSpin nearSpin
    rw [div_sub_div _ _ denominator.ne' series_pos.ne']
    ring
  rw [difference, abs_div, abs_of_pos (mul_pos denominator series_pos),
    div_le_iff₀ (mul_pos denominator series_pos), abs_le]
  constructor <;> nlinarith

/-- Close to a sphere the series for the resistance to tumbling is within `e⁶` of the closed
form. -/
theorem abs_openTumble_sub_nearTumble_le (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openTumble e - nearTumble (e ^ 2)| ≤ e ^ 6 := by
  have along := abs_openAlong_sub_nearAlong_le e_pos near_sphere
  have factor_nonneg : 0 ≤ 1 / 2 * (2 - e ^ 2) := by linarith
  have factor_le : 1 / 2 * (2 - e ^ 2) ≤ 1 := by nlinarith [sq_nonneg e]
  have difference : openTumble e - nearTumble (e ^ 2)
      = 1 / 2 * (2 - e ^ 2) * (openAlong e - nearAlong (e ^ 2)) := by
    unfold openTumble nearTumble openAlong
    ring
  rw [difference, abs_mul, abs_of_nonneg factor_nonneg]
  nlinarith [abs_nonneg (openAlong e - nearAlong (e ^ 2))]

end MicroSimulator

module

public import MicroSimulator.Grid.Lattice /- Direction -/
public import Mathlib.Analysis.Calculus.Deriv.Pow /- the derivative of a square -/
public import Mathlib.Analysis.Calculus.MeanValue /- a bound on a derivative -/

/-!
# A smooth concentration almost satisfies the scheme

Put the values of a smooth concentration at the sites of a grid. This module bounds by how much the
scheme's rate of change at a site then differs from the one that the transport equation gives there.

Take a site at `x` and one of its six sides. Along the line out of the site through that side the
concentration is a function `g` of the distance, with `g(0)` its value at the site. Behind the side
lies one of three things.

* *Another site*, at the distance `h`, which holds `g(h)`.
* *A port*, whose held concentration the scheme places at the distance `h`, so it is `g(h)` too.
* *A wall*, at the distance `h/2`, where the concentration has no slope, `g'(h/2) = 0`, and which
  nothing crosses.

By Taylor's theorem the diffusive flux through the side, over the spacing, is in the first two cases

  `(g(h) - g(0)) / h² = g'(0) / h + g''(0) / 2 + …`,

and in the third it is zero, which is `g'(h/2) / h = g'(0) / h + g''(0) / 2 + …` as well. What is
left out is no more than the change of `g''` along the line, `abs_diffusion_sub_le` and
`abs_wall_sub_le`. The slopes `g'(0)` out of two opposite sides are opposite, so they cancel in the
sum, and the second derivatives add up to the Laplacian. A wall that lies on the faces of the grid
therefore costs no accuracy, and the argument asks only that the second derivatives are continuous.

The flow enters a site through the sides where its outward velocity `w` is negative, and brings the
concentration behind them. The upwind scheme is therefore

  `Σ max(-w, 0) (g(h) - g(0)) / h = Σ max(-w, 0) g'(0) + …`

less what the outflow of the site carries away, and the sum on the right is `-⟪u, ∇c⟫`,
`sum_inflow_mul_slope`.
-/

@[expose] public section

open Set

namespace MicroSimulator

namespace Consistency

/-! ### Along one line -/

variable {g g₁ g₂ : ℝ → ℝ} {h ω : ℝ}

/-- A line taken off a function takes its slope off the derivative. -/
theorem hasDerivWithinAt_sub_line {f : ℝ → ℝ} {f' r : ℝ} {s : Set ℝ} (a : ℝ)
    (derivative : HasDerivWithinAt f f' s r) :
    HasDerivWithinAt (fun r => f r - a * r) (f' - a) s r :=
  (derivative.fun_sub ((hasDerivWithinAt_id r s).const_mul a)).congr_deriv (by ring)

/-- **The slope changes at the rate of the second derivative.** -/
theorem abs_slope_sub_le {s : ℝ} (s_mem : s ∈ Icc 0 h)
    (second : ∀ s ∈ Icc 0 h, HasDerivWithinAt g₁ (g₂ s) (Icc 0 h) s)
    (steady : ∀ s ∈ Icc 0 h, |g₂ s - g₂ 0| ≤ ω) : |g₁ s - g₁ 0 - g₂ 0 * s| ≤ ω * s := by
  have line (r : ℝ) (r_mem : r ∈ Icc 0 h) :
      HasDerivWithinAt (fun r => g₁ r - g₂ 0 * r) (g₂ r - g₂ 0) (Icc 0 h) r :=
    hasDerivWithinAt_sub_line _ (second r r_mem)
  have bound := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le line
    (fun r r_mem => steady r r_mem) (left_mem_Icc.mpr (s_mem.1.trans s_mem.2)) s_mem
  simp only [Real.norm_eq_abs, mul_zero, sub_zero, abs_of_nonneg s_mem.1] at bound
  convert bound using 2
  ring

/-- **Taylor's theorem** to the second order. -/
theorem abs_taylor_le (h_nonneg : 0 ≤ h)
    (first : ∀ s ∈ Icc 0 h, HasDerivWithinAt g (g₁ s) (Icc 0 h) s)
    (second : ∀ s ∈ Icc 0 h, HasDerivWithinAt g₁ (g₂ s) (Icc 0 h) s)
    (steady : ∀ s ∈ Icc 0 h, |g₂ s - g₂ 0| ≤ ω) :
    |g h - g 0 - h * g₁ 0 - h ^ 2 / 2 * g₂ 0| ≤ ω * h ^ 2 := by
  have ω_nonneg : 0 ≤ ω := (abs_nonneg _).trans (steady 0 (left_mem_Icc.mpr h_nonneg))
  have line (r : ℝ) (r_mem : r ∈ Icc 0 h) :
      HasDerivWithinAt (fun r => g r - g₁ 0 * r - g₂ 0 / 2 * r ^ 2)
        (g₁ r - g₁ 0 - g₂ 0 * r) (Icc 0 h) r := by
    have square := ((hasDerivWithinAt_id r (Icc 0 h)).fun_pow 2).const_mul (g₂ 0 / 2)
    refine ((hasDerivWithinAt_sub_line (g₁ 0) (first r r_mem)).fun_sub square).congr_deriv ?_
    simp only [id_eq]
    ring
  have bound := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le line
    (C := ω * h) (fun r r_mem => (abs_slope_sub_le r_mem second steady).trans
      (mul_le_mul_of_nonneg_left r_mem.2 ω_nonneg)) (left_mem_Icc.mpr h_nonneg)
      (right_mem_Icc.mpr h_nonneg)
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg h_nonneg] at bound
  calc _ = _ := congrArg _ (by ring)
    _ ≤ ω * h * h := bound
    _ = ω * h ^ 2 := by ring

/-- **Diffusion through a side** with a value at the distance `h` behind it. -/
theorem abs_diffusion_sub_le (h_pos : 0 < h)
    (first : ∀ s ∈ Icc 0 h, HasDerivWithinAt g (g₁ s) (Icc 0 h) s)
    (second : ∀ s ∈ Icc 0 h, HasDerivWithinAt g₁ (g₂ s) (Icc 0 h) s)
    (steady : ∀ s ∈ Icc 0 h, |g₂ s - g₂ 0| ≤ ω) :
    |(g h - g 0) / h ^ 2 - (g₁ 0 / h + g₂ 0 / 2)| ≤ ω := by
  have taylor := abs_taylor_le h_pos.le first second steady
  have same : (g h - g 0) / h ^ 2 - (g₁ 0 / h + g₂ 0 / 2) =
      (g h - g 0 - h * g₁ 0 - h ^ 2 / 2 * g₂ 0) / h ^ 2 := by
    field_simp
    ring
  rwa [same, abs_div, abs_of_pos (pow_pos h_pos 2), div_le_iff₀ (pow_pos h_pos 2)]

/-- **Diffusion through a wall** at the distance `h / 2`, which is none. -/
theorem abs_wall_sub_le (h_pos : 0 < h)
    (second : ∀ s ∈ Icc 0 (h / 2), HasDerivWithinAt g₁ (g₂ s) (Icc 0 (h / 2)) s)
    (steady : ∀ s ∈ Icc 0 (h / 2), |g₂ s - g₂ 0| ≤ ω) (flat : g₁ (h / 2) = 0) :
    |0 - (g₁ 0 / h + g₂ 0 / 2)| ≤ ω := by
  have half_mem : h / 2 ∈ Icc 0 (h / 2) := right_mem_Icc.mpr (by positivity)
  have ω_nonneg : 0 ≤ ω := (abs_nonneg _).trans (steady _ half_mem)
  have slope := abs_slope_sub_le half_mem second steady
  have same : 0 - (g₁ 0 / h + g₂ 0 / 2) = (g₁ (h / 2) - g₁ 0 - g₂ 0 * (h / 2)) / h := by
    rw [flat]
    field_simp
    ring
  rw [same, abs_div, abs_of_pos h_pos, div_le_iff₀ h_pos]
  nlinarith

/-- **What the flow brings through a side**, at the outward velocity `w`, against what it would at
the outward velocity `U` and the slope at the site. -/
theorem abs_inflow_sub_le (h_pos : 0 < h) {w U A₁ A₂ : ℝ}
    (first : ∀ s ∈ Icc 0 h, HasDerivWithinAt g (g₁ s) (Icc 0 h) s)
    (second : ∀ s ∈ Icc 0 h, HasDerivWithinAt g₁ (g₂ s) (Icc 0 h) s)
    (slope_le : |g₁ 0| ≤ A₁) (curve_le : ∀ s ∈ Icc 0 h, |g₂ s| ≤ A₂) :
    |max (-w) 0 * ((g h - g 0) / h) - max (-U) 0 * g₁ 0| ≤ |w - U| * A₁ + |w| * (A₂ * h) := by
  have A₂_nonneg : 0 ≤ A₂ := (abs_nonneg _).trans (curve_le 0 (left_mem_Icc.mpr h_pos.le))
  have slopes (s : ℝ) (s_mem : s ∈ Icc 0 h) : |g₁ s - g₁ 0| ≤ A₂ * h := by
    have bound := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le second
      (fun r r_mem => curve_le r r_mem) (left_mem_Icc.mpr h_pos.le) s_mem
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg s_mem.1] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left s_mem.2 A₂_nonneg)
  have line (r : ℝ) (r_mem : r ∈ Icc 0 h) :
      HasDerivWithinAt (fun r => g r - g₁ 0 * r) (g₁ r - g₁ 0) (Icc 0 h) r :=
    hasDerivWithinAt_sub_line _ (first r r_mem)
  have bound := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le line slopes
    (left_mem_Icc.mpr h_pos.le) (right_mem_Icc.mpr h_pos.le)
  simp only [Real.norm_eq_abs, sub_zero, mul_zero, abs_of_pos h_pos] at bound
  have quotient : |(g h - g 0) / h - g₁ 0| ≤ A₂ * h := by
    have same : (g h - g 0) / h - g₁ 0 = (g h - g₁ 0 * h - g 0) / h := by
      field_simp
      ring
    rwa [same, abs_div, abs_of_pos h_pos, div_le_iff₀ h_pos]
  have inflow : |max (-w) 0 - max (-U) 0| ≤ |w - U| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [abs_sub_comm]
    congr 1
    ring
  have inflow_le : |max (-w) 0| ≤ |w| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs w) (abs_nonneg w)
  have split : max (-w) 0 * ((g h - g 0) / h) - max (-U) 0 * g₁ 0 =
      (max (-w) 0 - max (-U) 0) * g₁ 0 + max (-w) 0 * ((g h - g 0) / h - g₁ 0) := by ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul inflow slope_le (abs_nonneg _) (abs_nonneg _)
  · exact mul_le_mul inflow_le quotient (abs_nonneg _) (abs_nonneg _)

/-! ### Over the six sides -/

/-- **The sign of a direction**: one up an axis, and minus one down it. -/
def sign (d : Lattice.Direction) : ℝ := if d.2 then 1 else -1

/-- The slopes out of opposite sides cancel. -/
theorem sum_sign_mul (slope : Fin 3 → ℝ) : ∑ d : Lattice.Direction, sign d * slope d.1 = 0 := by
  simp [sign, Fintype.sum_prod_type]

/-- **The inflow through the sides times the slopes out of them** is `-⟪u, ∇c⟫`. -/
theorem sum_inflow_mul_slope (u slope : Fin 3 → ℝ) :
    ∑ d : Lattice.Direction, max (-(sign d * u d.1)) 0 * (sign d * slope d.1) =
      -∑ axis, u axis * slope axis := by
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun axis _ => ?_
  simp only [sign, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rcases le_total (u axis) 0 with negative | positive
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

end Consistency

end MicroSimulator

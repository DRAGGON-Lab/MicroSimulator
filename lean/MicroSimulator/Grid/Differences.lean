module

public import MicroSimulator.Foundations.Coordinates /- ℝ³ -/
public import MicroSimulator.Grid.Lattice /- Direction -/
public import Mathlib.Analysis.Calculus.Deriv.Comp /- a derivative along a moving point -/
public import Mathlib.Analysis.Calculus.Deriv.Pow /- the derivative of a square -/
public import Mathlib.Analysis.Calculus.MeanValue /- a bound on a derivative -/

/-!
# Differences and derivatives

A grid knows a function by its values a spacing apart. This module says how near their differences
are to the derivatives of the function, where those are continuous.

Go out of a point in one of the six directions of the grid, `along`. On this line the function is a
function `g` of the distance, with the slope `g'(0)` and the second derivative `g''(0)` at the point
itself. By Taylor's theorem

  `(g(h) - g(0)) / h² = g'(0) / h + g''(0) / 2 + …`,

and what is left out is no more than the change of `g''` along the line, `abs_diffusion_sub_le`. The
slopes out of the two sides of an axis are opposite, so they cancel in the sum over the directions,
`sum_sign_mul`, and the second derivatives add up to the Laplacian. If nothing crosses a side
because `g` has no slope at the distance `h/2`, the difference is zero and as near,
`abs_wall_sub_le`.

The functions here may be known on a closed region alone, which holds its walls. A derivative at a
wall is that from within, `HasSlopeOn`.
-/

@[expose] public section

open Set
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

/-- **The unit vector** along an axis. -/
noncomputable abbrev unitAxis (axis : Fin 3) : ℝ³ := EuclideanSpace.single axis 1

/-- **The slope of a function along an axis** on a region, from within at its edge. -/
def HasSlopeOn (K : Set ℝ³) (axis : Fin 3) (f f' : ℝ³ → ℝ) : Prop :=
  ∀ x ∈ K, HasDerivWithinAt (fun r : ℝ => f (x + r • unitAxis axis)) (f' x)
    {r : ℝ | x + r • unitAxis axis ∈ K} 0

namespace Difference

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

/-- **A difference over a spacing** against the derivatives at its start. -/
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

/-- **No difference** where the slope vanishes at half the spacing. -/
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

/-! ### Out of a point in the six directions -/

/-- **The sign of a direction**: one up an axis, and minus one down it. -/
def sign (d : Direction) : ℝ := if d.2 then 1 else -1

/-- The slopes out of opposite sides cancel. -/
theorem sum_sign_mul (slope : Fin 3 → ℝ) : ∑ d : Direction, sign d * slope d.1 = 0 := by
  simp [sign, Fintype.sum_prod_type]

end Difference

/-- **The point at a distance** `s` out of `x` in a direction. -/
noncomputable def along (x : ℝ³) (d : Direction) (s : ℝ) : ℝ³ :=
  x + (Difference.sign d * s) • unitAxis d.1

/-- A point along a line out of `x` is its distance away. -/
theorem dist_along (x : ℝ³) (d : Direction) (s : ℝ) : dist (along x d s) x = |s| := by
  rw [along, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one,
    mul_one, Real.norm_eq_abs, abs_mul]
  rcases d with ⟨axis, up | up⟩ <;> simp [Difference.sign]

/-- The line out of `x` starts there. -/
theorem along_zero (x : ℝ³) (d : Direction) : along x d 0 = x := by
  simp [along]

/-- **Derivatives along a line** out of a site, from those along the axes. -/
theorem HasSlopeOn.hasDerivWithinAt {K : Set ℝ³} {f f' : ℝ³ → ℝ} {x : ℝ³} {d : Direction} {l : ℝ}
    (derivative : HasSlopeOn K d.1 f f')
    (inside : ∀ s ∈ Icc 0 l, along x d s ∈ K) (s : ℝ) (s_mem : s ∈ Icc 0 l) :
    HasDerivWithinAt (fun s => f (along x d s)) (Difference.sign d * f' (along x d s))
      (Icc 0 l) s := by
  have shifted (r : ℝ) : along x d r =
      along x d s + (Difference.sign d * (r - s)) • unitAxis d.1 := by
    unfold along
    module
  have moved : HasDerivWithinAt (fun r => Difference.sign d * (r - s)) (Difference.sign d)
      (Icc 0 l) s := by
    simpa using ((hasDerivWithinAt_id s (Icc 0 l)).sub_const s).const_mul (Difference.sign d)
  have start : Difference.sign d * (s - s) = 0 := by simp
  have outer := derivative _ (inside s s_mem)
  rw [← start] at outer
  have composed := outer.comp s moved fun r r_mem => by
    rw [mem_ofPred_eq, ← shifted]
    exact inside r r_mem
  rw [mul_comm]
  refine composed.congr_of_mem (fun r _ => ?_) s_mem
  exact congrArg f (shifted r)

end MicroSimulator

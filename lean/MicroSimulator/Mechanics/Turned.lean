module

public import MicroSimulator.Mechanics.SpringRows /- torqueOf -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds /- cos and sin near zero -/

/-!
# Turning an axis

A substep turns the axis of a cell about the direction of its angular velocity, by the angle that
this makes in the substep. The formula of Rodrigues gives the turned axis, `rotated`. It has the
length of the axis, `norm_rotated`, and for a small angle it is the axis moved at the velocity of
its tip, but for the square of the angle, `norm_rotated_sub_le`.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **The vector `p` turned** about the direction of `θ` by the angle `|θ|`. -/
noncomputable def rotated (θ p : ℝ³) : ℝ³ :=
  Real.cos ‖θ‖ • p + Real.sin ‖θ‖ • torqueOf (‖θ‖⁻¹ • θ) p +
    ((1 - Real.cos ‖θ‖) * ⟪‖θ‖⁻¹ • θ, p⟫) • ‖θ‖⁻¹ • θ

/-- About a direction `u` a turn keeps the length. -/
private theorem norm_turn_sq {u p : ℝ³} (unit : ‖u‖ = 1) {c s : ℝ} (circle : s ^ 2 + c ^ 2 = 1) :
    ‖c • p + s • torqueOf u p + ((1 - c) * ⟪u, p⟫) • u‖ ^ 2 = ‖p‖ ^ 2 := by
  have one : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) unit
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] using this
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torqueOf, cross_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, cons_val_zero, cons_val_one, cons_val]
  linear_combination (s ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) +
    (1 - c) ^ 2 * (u 0 * p 0 + u 1 * p 1 + u 2 * p 2) ^ 2) * one +
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (u 0 * p 0 + u 1 * p 1 + u 2 * p 2) ^ 2) * circle

/-- **A turned vector is as long as before.** -/
theorem norm_rotated (θ p : ℝ³) : ‖rotated θ p‖ = ‖p‖ := by
  rcases eq_or_ne θ 0 with rfl | some
  · simp [rotated]
  have unit : ‖‖θ‖⁻¹ • θ‖ = 1 := norm_smul_inv_norm some
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_turn_sq unit (Real.sin_sq_add_cos_sq _))

/-- **By a small angle it moves at the velocity of its tip**, but for the square of the angle. -/
theorem norm_rotated_sub_le {θ p : ℝ³} (small : ‖θ‖ ≤ 1) (short : ‖p‖ ≤ 1) :
    ‖rotated θ p - p - torqueOf θ p‖ ≤ 2 * ‖θ‖ ^ 2 := by
  rcases eq_or_ne θ 0 with rfl | some
  · simp [rotated, torqueOf]
  have pos : 0 < ‖θ‖ := norm_pos_iff.mpr some
  have unit : ‖‖θ‖⁻¹ • θ‖ = 1 := norm_smul_inv_norm some
  have whole : torqueOf θ p = ‖θ‖ • torqueOf (‖θ‖⁻¹ • θ) p := by
    rw [torqueOf_smul_left, smul_smul, mul_inv_cancel₀ pos.ne', one_smul]
  set u := ‖θ‖⁻¹ • θ
  set x := ‖θ‖
  have cos_le := Real.cos_le_one x
  have cos_ge := Real.one_sub_sq_div_two_le_cos (x := x)
  have sin_le := Real.sin_le pos.le
  have sin_ge := Real.sin_gt_sub_cube pos
  have cube : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one pos.le small (by norm_num)
  have split : rotated θ p - p - torqueOf θ p = -((1 - Real.cos x) • p) -
      (x - Real.sin x) • torqueOf u p + ((1 - Real.cos x) * ⟪u, p⟫) • u := by
    rw [whole]
    change Real.cos x • p + Real.sin x • torqueOf u p + ((1 - Real.cos x) * ⟪u, p⟫) • u - p -
      x • torqueOf u p = _
    module
  have across : ‖torqueOf u p‖ ≤ 1 := (norm_torqueOf_le _ _).trans (by rwa [unit, one_mul])
  have along : |⟪u, p⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by rwa [unit, one_mul])
  have first : ‖-((1 - Real.cos x) • p)‖ ≤ 1 - Real.cos x := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) short
  have second : ‖(x - Real.sin x) • torqueOf u p‖ ≤ x - Real.sin x := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) across
  have third : ‖((1 - Real.cos x) * ⟪u, p⟫) • u‖ ≤ 1 - Real.cos x := by
    rw [norm_smul, unit, mul_one, norm_mul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) along
  rw [split]
  refine (norm_add_le_of_le (norm_sub_le_of_le first second) third).trans ?_
  linarith

end MicroSimulator

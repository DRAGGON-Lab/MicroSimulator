module

public import MicroSimulator.Document.Format.Expression /- Expression, value -/
public import Mathlib.Analysis.Calculus.MeanValue /- monotone from the derivative -/
public import Mathlib.Analysis.Calculus.Deriv.Inv /- derivative of an inverse -/
public import Mathlib.Analysis.Calculus.Deriv.Mul /- derivative of a product -/

/-!
# Rules that have no solution

An expression can state a rate that no quantity can follow. The two here are why a model is not
allowed every expression as a rate.

*A rate that runs away.* A species that makes itself at the rate `y²`, as an enzyme that activates
its own gene in pairs would without a limit, reaches infinity in finite time. From the level `1` the
solution is `y = 1 / (1 - t)`, and none lasts until the time `1`.

*A rate that jumps.* A species that is made below the level `1` and broken down at and above it, at
the rate one in both cases, has no solution that starts from the level `1`. It cannot stay there,
where its rate is minus one. It cannot fall, because below that level it rises. A computed solution
flickers about the level, by an amount and at a pace that the step of time decides.
-/

@[expose] public section

open Set

namespace MicroSimulator

/-- **A quantity follows a rate** up to the time `T`: its derivative is the value of the expression
at its level, and it is continuous. -/
structure Follows (rate : Expression Empty Unit Empty) (T : ℝ) (y : ℝ → ℝ) : Prop where
  /-- the level has no jumps -/
  continuous : ContinuousOn y (Icc 0 T)
  /-- the level changes at the rate -/
  hasDerivAt : ∀ t ∈ Ico 0 T, HasDerivWithinAt y
    (rate.value ⟨nofun, fun _ => y t, nofun, fun _ => 0⟩) (Ici t) t

/-- `y²` -/
def squareRate : Expression Empty Unit Empty :=
  .binary .multiply (.species ()) (.species ())

/-- One below the level `1`, and minus one from there on. -/
noncomputable def switchRate : Expression Empty Unit Empty :=
  .select (.binary .less (.species ()) (.constant 1)) (.constant 1) (.constant (-1))

/-- **Nothing that starts at one follows the rate `y²` until the time one.** -/
theorem not_follows_squareRate {y : ℝ → ℝ} (start : y 0 = 1) : ¬ Follows squareRate 1 y := by
  intro follows
  have rises : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y (y t * y t) (Ici t) t :=
    follows.hasDerivAt
  have above : ∀ t ∈ Icc (0 : ℝ) 1, -y t ≤ -1 := fun t t_mem =>
    image_le_of_deriv_right_le_deriv_boundary follows.continuous.neg
      (fun t t_mem => (rises t t_mem).neg) (by simp [start]) continuousOn_const
      (fun t _ => hasDerivWithinAt_const t _ (-1)) (fun t _ => by nlinarith [sq_nonneg (y t)])
      t_mem
  have slope : ∀ t ∈ Icc (0 : ℝ) 1, (fun t => (y t)⁻¹ + t) t = 1 := by
    intro t t_mem
    have constant := constant_of_has_deriv_right_zero (f := fun t => (y t)⁻¹ + t) (a := 0) (b := 1)
      ((follows.continuous.inv₀ fun t t_mem => (by linarith [above t t_mem] : y t ≠ 0)).add
        continuousOn_id)
      (fun t t_mem => by
        have nonzero : y t ≠ 0 := by linarith [above t (Ico_subset_Icc_self t_mem)]
        refine ((rises t t_mem).inv nonzero |>.add (hasDerivWithinAt_id t _)).congr_deriv ?_
        field_simp
        ring)
      t t_mem
    simpa [start] using constant
  have last := slope 1 (right_mem_Icc.mpr zero_le_one)
  have positive : 0 < (y 1)⁻¹ :=
    inv_pos.mpr (by linarith [above 1 (right_mem_Icc.mpr zero_le_one)])
  simp only at last
  linarith

/-- **Nothing that starts at one follows the rate that switches there**, for any time at all. -/
theorem not_follows_switchRate {T : ℝ} (T_pos : 0 < T) {y : ℝ → ℝ} (start : y 0 = 1) :
    ¬ Follows switchRate T y := by
  intro follows
  set rate : ℝ → ℝ := fun t => if y t < 1 then 1 else -1 with rate_eq
  have changes : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (rate t) (Ici t) t := by
    intro t t_mem
    refine (follows.hasDerivAt t t_mem).congr_deriv ?_
    by_cases below : y t < 1 <;>
      simp [switchRate, Expression.value, BinaryOp.apply, rate_eq, below]
  have square : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => (y t - 1) * (y t - 1))
      (rate t * (y t - 1) + (y t - 1) * rate t) (Ici t) t := fun t t_mem =>
    ((changes t t_mem).sub_const 1).mul ((changes t t_mem).sub_const 1)
  have stays : ∀ t ∈ Icc 0 T, (y t - 1) * (y t - 1) ≤ 0 := fun t t_mem =>
    image_le_of_deriv_right_le_deriv_boundary
      ((follows.continuous.sub continuousOn_const).mul (follows.continuous.sub continuousOn_const))
      square (by simp [start]) continuousOn_const (fun t _ => hasDerivWithinAt_const t _ 0)
      (fun t _ => by
        rw [rate_eq]
        dsimp only
        split_ifs with below <;> linarith) t_mem
  have constant : ∀ t ∈ Icc 0 T, y t = 1 := fun t t_mem =>
    sub_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm (stays t t_mem) (mul_self_nonneg _)))
  have first : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr T_pos
  have still : HasDerivWithinAt y 0 (Icc 0 T) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 T) (1 : ℝ)).congr constant start
  have falls : HasDerivWithinAt y (rate 0) (Icc 0 T) 0 :=
    (changes 0 first).mono Icc_subset_Ici_self
  have same := (uniqueDiffOn_Icc T_pos 0 (left_mem_Icc.mpr T_pos.le)).eq_deriv _ still falls
  simp [rate_eq, start] at same

end MicroSimulator

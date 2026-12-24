module

public import MicroSimulator.Transport.Evolution.Reacting /- IsReaction, IsMild -/

/-!
# Rates that are cut off

The rates of a colony are products of its levels, and no Lipschitz constant holds for all of space.
One holds in each ball. `retract R` moves what is outside the ball of radius `R` straight back to
its surface, and a rate that is read after it is Lipschitz everywhere, `isReaction_retract`. The
equation with that rate has a solution for all times, which is a solution of the true equation for
as long as it stays in the ball.

`exists_isMild_of_bound` turns a bound on true solutions into a true solution for all times. A
solution moves continuously. If it left the ball, there would be a first time at which it is on the
surface, and until then it is a true solution, which the bound keeps strictly inside.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E]

/-- **A reaction in a ball** of radius `R`: a rate that may depend on time, with one Lipschitz
constant `K` in the ball for all times, that can be measured in time. -/
structure IsReactionWithin (R : ℝ) (F : ℝ → E → E) (K C : ℝ) : Prop where
  /-- the rate is Lipschitz in the ball -/
  lipschitz : ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ K * ‖x - y‖
  /-- along a continuous course the rate can be measured in time -/
  measurable : ∀ y : ℝ → E, Continuous y → AEStronglyMeasurable (fun t => F t (y t)) volume
  /-- the rate at zero is bounded -/
  zero_le : ∀ t, ‖F t 0‖ ≤ C

variable [NormedSpace ℝ E]

/-- **The nearest point of a ball along the ray** from its center. -/
noncomputable def retract (R : ℝ) (x : E) : E :=
  min 1 (R / ‖x‖) • x

/-- Within the ball nothing moves. -/
theorem retract_of_le {R : ℝ} {x : E} (le : ‖x‖ ≤ R) : retract R x = x := by
  rcases eq_or_ne x 0 with rfl | nonzero
  · simp [retract]
  · rw [retract, min_eq_left ((one_le_div (norm_pos_iff.mpr nonzero)).mpr le), one_smul]

omit [NormedSpace ℝ E] in
/-- The scale is not negative. -/
theorem scale_nonneg {R : ℝ} (R_nonneg : 0 ≤ R) (x : E) : 0 ≤ min 1 (R / ‖x‖) :=
  le_min zero_le_one (div_nonneg R_nonneg (norm_nonneg _))

/-- The norm of what is moved back. -/
theorem norm_retract {R : ℝ} (R_nonneg : 0 ≤ R) (x : E) : ‖retract R x‖ = min ‖x‖ R := by
  rw [retract, norm_smul, Real.norm_of_nonneg (scale_nonneg R_nonneg x)]
  rcases eq_or_ne x 0 with rfl | nonzero
  · simp [R_nonneg]
  · have positive := norm_pos_iff.mpr nonzero
    rw [min_mul_of_nonneg _ _ positive.le, one_mul, div_mul_cancel₀ _ positive.ne']

/-- **Moving back is Lipschitz**, with the constant two. -/
theorem norm_retract_sub_le {R : ℝ} (R_nonneg : 0 ≤ R) (x y : E) :
    ‖retract R x - retract R y‖ ≤ 2 * ‖x - y‖ := by
  have split : retract R x - retract R y =
      min 1 (R / ‖x‖) • (x - y) + (min 1 (R / ‖x‖) - min 1 (R / ‖y‖)) • y := by
    unfold retract
    module
  have first : ‖min 1 (R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (scale_nonneg R_nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  have second : ‖(min 1 (R / ‖x‖) - min 1 (R / ‖y‖)) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg y), ← abs_mul, sub_mul,
      abs_of_nonneg (norm_nonneg y)]
    have scaled_y : min 1 (R / ‖y‖) * ‖y‖ = min ‖y‖ R := by
      rw [← norm_retract R_nonneg y, retract, norm_smul,
        Real.norm_of_nonneg (scale_nonneg R_nonneg y)]
    have apart := abs_le.mp (abs_norm_sub_norm_le x y)
    rw [scaled_y]
    rcases eq_or_ne x 0 with rfl | nonzero
    · have min_nonneg := le_min (norm_nonneg y) R_nonneg
      simp [abs_of_nonneg min_nonneg]
    have x_pos := norm_pos_iff.mpr nonzero
    have y_nonneg := norm_nonneg y
    rcases le_total ‖x‖ R with small | large
    · rw [min_eq_left ((one_le_div x_pos).mpr small), one_mul, abs_le]
      constructor <;> rcases min_cases ‖y‖ R with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] <;> linarith
    · rw [min_eq_right ((div_le_one x_pos).mpr large)]
      have ratio_le : R / ‖x‖ ≤ 1 := (div_le_one x_pos).mpr large
      have ratio_nonneg : 0 ≤ R / ‖x‖ := div_nonneg R_nonneg x_pos.le
      have ratio : R / ‖x‖ * ‖x‖ = R := div_mul_cancel₀ _ x_pos.ne'
      rw [abs_le]
      constructor <;> rcases min_cases ‖y‖ R with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] <;> nlinarith
  rw [split]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **A rate that is Lipschitz in a ball**, read after moving back into it, is a reaction. -/
theorem isReaction_retract {F : ℝ → E → E} {K C R : ℝ} (K_nonneg : 0 ≤ K) (R_nonneg : 0 ≤ R)
    (reaction : IsReactionWithin R F K C) :
    IsReaction (fun t y => F t (retract R y)) (2 * K) C := by
  have inside (x : E) : ‖retract R x‖ ≤ R := (norm_retract R_nonneg x).trans_le (min_le_right _ _)
  have continuous : Continuous (retract R : E → E) :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_retract_sub_le R_nonneg x y).continuous
  refine ⟨fun t x y => ?_, fun y y_continuous => reaction.measurable _ (continuous.comp
    y_continuous), fun t => ?_⟩
  · refine (reaction.lipschitz t _ _ (inside x) (inside y)).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_retract_sub_le R_nonneg x y) K_nonneg).trans_eq ?_
    ring
  · rw [retract_of_le (by simpa using R_nonneg)]
    exact reaction.zero_le t

/-- **What can not cross a line stays below it.** A quantity that varies continuously, starts at
most at `R`, and is below `R` whenever it has been at most `R` until then, never reaches `R`. -/
theorem lt_of_continuousOn {n : ℝ → ℝ} {R T : ℝ} (continuous : ContinuousOn n (Icc 0 T))
    (start : n 0 ≤ R) (below : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, n s ≤ R) → n t < R) :
    ∀ t ∈ Icc 0 T, n t < R := by
  by_contra crosses
  push Not at crosses
  obtain ⟨t₀, t₀_mem, t₀_above⟩ := crosses
  -- the first time at which it is not below
  have above_closed : IsClosed (Icc 0 T ∩ n ⁻¹' Ici R) :=
    continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨t₁, ⟨t₁_mem, t₁_above⟩, first⟩ := (isCompact_Icc.of_isClosed_subset above_closed
    inter_subset_left).exists_isLeast ⟨t₀, t₀_mem, t₀_above⟩
  have before : ∀ s ∈ Ico 0 t₁, n s ≤ R := by
    intro s s_mem
    by_contra above
    push Not at above
    exact absurd (first ⟨⟨s_mem.1, s_mem.2.le.trans t₁_mem.2⟩, above.le⟩) (not_le.mpr s_mem.2)
  have until_then : ∀ s ∈ Icc 0 t₁, n s ≤ R := by
    rcases t₁_mem.1.eq_or_lt with rfl | positive
    · intro s s_mem
      rwa [le_antisymm s_mem.2 s_mem.1]
    · have closed : IsClosed (Icc 0 T ∩ n ⁻¹' Iic R) :=
        continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have inside : Ico 0 t₁ ⊆ Icc 0 T ∩ n ⁻¹' Iic R := fun s s_mem =>
        ⟨⟨s_mem.1, s_mem.2.le.trans t₁_mem.2⟩, before s s_mem⟩
      have all := closure_minimal inside closed
      rw [closure_Ico positive.ne] at all
      exact fun s s_mem => (all s_mem).2
  exact absurd (below t₁ t₁_mem until_then) (not_lt.mpr t₁_above)

/-- **A solution of the equation that is cut off** at `R` solves the true equation where it has been
within `R`. -/
theorem IsMild.of_retract {S : SpreadingLaw E} {F : ℝ → E → E} {T T₀ A R : ℝ} {y₀ : E}
    {y : ℝ → E} (spreading : IsSpreading S T₀ A)
    (mild : IsMild S (fun t y => F t (retract R y)) T y₀ y) {t : ℝ} (t_mem : t ∈ Icc 0 T)
    (within : ∀ s ∈ Icc 0 t, ‖y s‖ ≤ R) : IsMild S F t y₀ y :=
  (mild.mono spreading t_mem).congr spreading t_mem.1 fun s s_mem => by
    rw [retract_of_le (within s s_mem)]

/-- **A solution of the true equation** solves the one that is cut off, where it is within `R`. -/
theorem IsMild.retract {S : SpreadingLaw E} {F : ℝ → E → E} {T T₀ A R : ℝ} {y₀ : E}
    {y : ℝ → E} (spreading : IsSpreading S T₀ A) (T_nonneg : 0 ≤ T) (mild : IsMild S F T y₀ y)
    (within : ∀ s ∈ Icc 0 T, ‖y s‖ ≤ R) :
    IsMild S (fun t y => F t (MicroSimulator.retract R y)) T y₀ y :=
  mild.congr spreading T_nonneg fun s s_mem => by rw [retract_of_le (within s s_mem)]

variable [CompleteSpace E]

/-- **A true solution exists** for the time `T` where a bound is known of all true solutions, and
the rate is a reaction in a larger ball. -/
theorem exists_isMild_of_bound {S : SpreadingLaw E} {F : ℝ → E → E} {K C R T T₀ A : ℝ} {y₀ : E}
    (spreading : IsSpreading S T₀ A) (T_mem : T ∈ Icc 0 T₀) (K_nonneg : 0 ≤ K)
    (reaction : IsReactionWithin R F K C) (start_le : ‖y₀‖ ≤ R)
    (bound : ∀ t ∈ Icc 0 T, ∀ y, IsMild S F t y₀ y → (∀ s ∈ Icc 0 t, ‖y s‖ ≤ R) → ‖y t‖ < R) :
    ∃ y, IsMild S F T y₀ y ∧ ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R := by
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans start_le
  obtain ⟨y, mild⟩ := exists_isMild spreading T_mem (isReaction_retract K_nonneg R_nonneg reaction)
    (by positivity) y₀
  have below := lt_of_continuousOn (spreading.continuousOn mild.law).norm
    (by rwa [mild.start]) fun t t_mem within =>
      bound t t_mem y (mild.of_retract spreading t_mem within) within
  exact ⟨y, mild.of_retract spreading ⟨T_mem.1, le_rfl⟩ fun s s_mem => (below s s_mem).le,
    fun t t_mem => (below t t_mem).le⟩

end MicroSimulator

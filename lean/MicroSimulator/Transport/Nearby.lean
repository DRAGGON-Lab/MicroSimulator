module

public import MicroSimulator.Transport.Reacting /- IsMild -/

/-!
# Near rates give near solutions

`IsMild.exists_near` compares solutions of two of Duhamel's equations, whose starts are near and
whose rates are near wherever the first solution goes. Its rate has to be Lipschitz only in a ball
that is a little larger than what the solution needs, and nothing at all is asked of the other
solution but that it exists. It cannot leave the ball, because it would have to move away from the
first one before it did.

This is what continuous dependence on the start comes down to. Where a cell stands and how thick it
is decides which part of a signal it reads, so a change of the start changes the rate as well.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : ℝ → E →L[ℝ] E}

/-- **Two solutions with rates that differ by `δ` more than their distance explains** are no farther
apart than Grönwall's inequality says. -/
theorem IsMild.norm_sub_le_of_rate {F F' : ℝ → E → E} {K δ T : ℝ} {y₀ y₀' : E} {y y' : ℝ → E}
    (mild : IsMild S F T y₀ y) (mild' : IsMild S F' T y₀' y') (spreading : IsSpreading S)
    (K_nonneg : 0 ≤ K) (δ_nonneg : 0 ≤ δ)
    (rate : IntervalIntegrable (fun t => F t (y t)) volume 0 T)
    (rate' : IntervalIntegrable (fun t => F' t (y' t)) volume 0 T)
    (near : ∀ t ∈ Icc 0 T, ‖F' t (y' t) - F t (y t)‖ ≤ δ + K * ‖y' t - y t‖) :
    ∀ t ∈ Icc 0 T, ‖y' t - y t‖ ≤ (‖y₀' - y₀‖ + δ * T) * Real.exp (K * t) := by
  rcases lt_or_ge T 0 with none | T_nonneg
  · intro t t_mem
    exact absurd (t_mem.1.trans t_mem.2) (not_le.mpr none)
  have distance := (mild'.continuousOn.sub mild.continuousOn).norm
  refine le_mul_exp_of_le_integral K_nonneg (distance.intervalIntegrable_of_Icc T_nonneg)
    fun t t_mem => ?_
  have part : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
  have difference : y' t - y t = S t (y₀' - y₀) +
      ∫ s in 0..t, S (t - s) (F' s (y' s) - F s (y s)) := by
    simp only [map_sub]
    rw [intervalIntegral.integral_sub (spreading.intervalIntegrable (rate'.mono_set part) t)
      (spreading.intervalIntegrable (rate.mono_set part) t), mild.eq t t_mem, mild'.eq t t_mem]
    abel
  have distance_integrable : IntervalIntegrable (fun s => ‖y' s - y s‖) volume 0 t :=
    (distance.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  have made : ‖∫ s in 0..t, S (t - s) (F' s (y' s) - F s (y s))‖ ≤
      ∫ s in 0..t, (δ + K * ‖y' s - y s‖) := by
    refine intervalIntegral.norm_integral_le_of_norm_le t_mem.1 (.of_forall fun s s_mem => ?_)
      (intervalIntegrable_const.add (distance_integrable.const_mul K))
    exact (spreading.norm_le _ _).trans (near s ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩)
  rw [intervalIntegral.integral_add intervalIntegrable_const (distance_integrable.const_mul K),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
    smul_eq_mul] at made
  have short : t * δ ≤ δ * T := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left t_mem.2 δ_nonneg
  rw [difference]
  refine (norm_add_le _ _).trans ?_
  linarith [spreading.norm_le t (y₀' - y₀)]

/-- **Two solutions with known rates** that differ by `δ` more than their distance explains are
near, where `δ` is small. -/
theorem IsMild.norm_sub_lt_of_known {g g' : ℝ → E} {K δ ε T T' : ℝ} {y₀ y₀' : E} {y y' : ℝ → E}
    (mild : IsMild S (fun t _ => g t) T y₀ y) (mild' : IsMild S (fun t _ => g' t) T' y₀' y')
    (spreading : IsSpreading S) (T'_mem : T' ∈ Icc 0 T) (K_nonneg : 0 ≤ K) (δ_nonneg : 0 ≤ δ)
    (rate : IntervalIntegrable g volume 0 T) (rate' : IntervalIntegrable g' volume 0 T')
    (ε_pos : 0 < ε) (small : (1 + T) * Real.exp (K * T) * δ ≤ ε / 2) (start : ‖y₀' - y₀‖ ≤ δ)
    (near : ∀ t ∈ Icc 0 T', ‖g' t - g t‖ ≤ δ + K * ‖y' t - y t‖) :
    ∀ t ∈ Icc 0 T', ‖y' t - y t‖ < ε := by
  intro t t_mem
  have T_nonneg : 0 ≤ T := T'_mem.1.trans T'_mem.2
  have short : IsMild S (fun t _ => g t) T' y₀ y :=
    ⟨mild.continuousOn.mono (Icc_subset_Icc_right T'_mem.2),
      fun t t_mem => mild.eq t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩⟩
  have apart := short.norm_sub_le_of_rate mild' spreading K_nonneg δ_nonneg
    (rate.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))) rate' near t t_mem
  have exp_le : Real.exp (K * t) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (t_mem.2.trans T'_mem.2) K_nonneg)
  have sum_le : ‖y₀' - y₀‖ + δ * T' ≤ (1 + T) * δ := by
    linarith [mul_le_mul_of_nonneg_left T'_mem.2 δ_nonneg]
  have := mul_le_mul sum_le exp_le (Real.exp_pos _).le (by positivity)
  linarith

/-- **Near starts and near rates give near solutions**, for as long as both last. -/
theorem IsMild.exists_near {F : E → E} {K R T : ℝ} {y₀ : E} {y : ℝ → E}
    (mild : IsMild S (fun _ => F) T y₀ y) (spreading : IsSpreading S) (T_nonneg : 0 ≤ T)
    (within : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R) (K_nonneg : 0 ≤ K)
    (lipschitz : ∀ x x', ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 → ‖F x - F x'‖ ≤ K * ‖x - x'‖)
    {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ (F' : E → E) (y₀' : E) (y' : ℝ → E), ∀ T' ∈ Icc 0 T,
      IsMild S (fun _ => F') T' y₀' y' → ContinuousOn F' {x | ‖x‖ ≤ R + 1} →
      S 0 y₀' = y₀' → S 0 y₀ = y₀ →
      ‖y₀' - y₀‖ ≤ δ → (∀ x, ‖x‖ ≤ R + 1 → ‖F' x - F x‖ ≤ δ) →
      ∀ t ∈ Icc 0 T', ‖y' t - y t‖ < ε := by
  -- the distance that is not to be reached
  let far := min ε 1
  have far_pos : 0 < far := lt_min ε_pos one_pos
  let growth := (1 + T) * Real.exp (K * T)
  have growth_pos : 0 < growth := by positivity
  have one_le : 1 ≤ growth := by
    have := Real.one_le_exp (mul_nonneg K_nonneg T_nonneg)
    nlinarith
  refine ⟨far / (2 * growth), by positivity, ?_⟩
  intro F' y₀' y' T' T'_mem mild' continuous' zero' zero start rates
  set δ := far / (2 * growth)
  have δ_pos : 0 < δ := by positivity
  have δ_growth : δ * growth = far / 2 := by
    simp only [δ]
    field_simp
  have distance := (mild'.continuousOn.sub
    (mild.continuousOn.mono (Icc_subset_Icc_right T'_mem.2))).norm
  have F_continuous : ContinuousOn F {x | ‖x‖ ≤ R + 1} :=
    (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun x x_mem x' x'_mem => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ K_nonneg]
      exact lipschitz x x' x_mem x'_mem).continuousOn
  suffices all : ∀ t ∈ Icc 0 T', ‖y' t - y t‖ < far from
    fun t t_mem => (all t t_mem).trans_le (min_le_left _ _)
  by_contra some
  push Not at some
  -- the first time at which it is reached
  have closed : IsClosed {t ∈ Icc 0 T' | far ≤ ‖y' t - y t‖} :=
    distance.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨τ, ⟨τ_mem, reached⟩, first⟩ :=
    (isCompact_Icc.of_isClosed_subset closed (sep_subset _ _)).exists_isLeast some
  have before : ∀ t ∈ Ico 0 τ, ‖y' t - y t‖ < far := fun t t_mem => by
    by_contra not
    exact not_le.mpr t_mem.2 (first ⟨⟨t_mem.1, t_mem.2.le.trans τ_mem.2⟩, not_lt.mp not⟩)
  have τ_pos : 0 < τ := by
    refine lt_of_le_of_ne τ_mem.1 fun none => ?_
    have start_mem : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, T'_mem.1⟩
    have y_start := mild.eq 0 ⟨le_rfl, T_nonneg⟩
    have y'_start := mild'.eq 0 start_mem
    rw [intervalIntegral.integral_same, add_zero] at y_start y'_start
    rw [← none, y_start, y'_start, zero, zero'] at reached
    have : δ ≤ δ * growth := le_mul_of_one_le_right δ_pos.le one_le
    linarith
  have until_τ : ∀ t ∈ Icc 0 τ, ‖y' t - y t‖ ≤ far := by
    have closure_eq : closure (Ico 0 τ) = Icc 0 τ := closure_Ico τ_pos.ne
    refine fun t t_mem => ContinuousWithinAt.closure_le (s := Ico 0 τ) (closure_eq ▸ t_mem)
      ((distance t ⟨t_mem.1, t_mem.2.trans τ_mem.2⟩).mono fun s s_mem =>
        ⟨s_mem.1, s_mem.2.le.trans τ_mem.2⟩) continuousWithinAt_const fun s s_mem =>
          (before s s_mem).le
  have τ_le : τ ≤ T := τ_mem.2.trans T'_mem.2
  have y_le : ∀ t ∈ Icc 0 τ, ‖y t‖ ≤ R + 1 := fun t t_mem =>
    (within t ⟨t_mem.1, t_mem.2.trans τ_le⟩).trans (by linarith)
  have y'_le : ∀ t ∈ Icc 0 τ, ‖y' t‖ ≤ R + 1 := fun t t_mem => by
    have moved := norm_sub_norm_le (y' t) (y t)
    have := within t ⟨t_mem.1, t_mem.2.trans τ_le⟩
    have := until_τ t t_mem
    have := min_le_right ε 1
    linarith
  have near := IsMild.norm_sub_le_of_rate (T := τ) (F := fun _ => F) (F' := fun _ => F')
    ⟨mild.continuousOn.mono (Icc_subset_Icc_right τ_le),
      fun t t_mem => mild.eq t ⟨t_mem.1, t_mem.2.trans τ_le⟩⟩
    ⟨mild'.continuousOn.mono (Icc_subset_Icc_right τ_mem.2),
      fun t t_mem => mild'.eq t ⟨t_mem.1, t_mem.2.trans τ_mem.2⟩⟩ spreading K_nonneg δ_pos.le
    ((F_continuous.comp (mild.continuousOn.mono (Icc_subset_Icc_right τ_le))
      y_le).intervalIntegrable_of_Icc τ_mem.1)
    ((continuous'.comp (mild'.continuousOn.mono (Icc_subset_Icc_right τ_mem.2))
      y'_le).intervalIntegrable_of_Icc τ_mem.1)
    (fun t t_mem => by
      have split := norm_sub_le_norm_sub_add_norm_sub (F' (y' t)) (F (y' t)) (F (y t))
      linarith [rates _ (y'_le t t_mem), lipschitz _ _ (y'_le t t_mem) (y_le t t_mem)])
    τ ⟨τ_mem.1, le_rfl⟩
  have small : (‖y₀' - y₀‖ + δ * τ) * Real.exp (K * τ) ≤ δ * growth := by
    have exp_le : Real.exp (K * τ) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left τ_le K_nonneg)
    have sum_le : ‖y₀' - y₀‖ + δ * τ ≤ δ * (1 + T) := by
      nlinarith [mul_le_mul_of_nonneg_left τ_le δ_pos.le]
    calc _ ≤ δ * (1 + T) * Real.exp (K * T) :=
          mul_le_mul sum_le exp_le (Real.exp_pos _).le (by positivity)
      _ = δ * growth := by simp only [growth]; ring
  linarith

end MicroSimulator

module

public import MicroSimulator.Transport.Reacting /- IsMild -/

/-!
# Near rates give near solutions

`IsMild.exists_near` compares two solutions that spread by the same law, whose starts are near
and whose rates are near wherever the first solution goes. Its rate has to be Lipschitz only in a
ball that is a little larger than what the solution needs, and nothing at all is asked of the other
solution but that it exists. It cannot leave the ball, because it would have to move away from the
first one before it did.

This is what continuous dependence on the start comes down to. Where a cell stands and how thick it
is decides which part of a signal it reads, so a change of the start changes the rate as well.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] {S : SpreadingLaw E} {T₀ A : ℝ}

/-- **Two courses with rates that differ by `δ` more than their distance explains** are no farther
apart than Grönwall's inequality says. -/
theorem IsSpreading.norm_sub_le_of_rate (spreading : IsSpreading S T₀ A) {g g' y y' : ℝ → E}
    {K δ T : ℝ} (T_mem : T ∈ Icc 0 T₀) (law : S T g y) (law' : S T g' y') (K_nonneg : 0 ≤ K)
    (δ_nonneg : 0 ≤ δ) (near : ∀ t ∈ Icc 0 T, ‖g' t - g t‖ ≤ δ + K * ‖y' t - y t‖) :
    ∀ t ∈ Icc 0 T, ‖y' t - y t‖ ≤ A * (‖y' 0 - y 0‖ + δ * T) * Real.exp (A * K * t) := by
  have A_nonneg : 0 ≤ A := zero_le_one.trans spreading.one_le
  have distance := ((spreading.continuousOn law').sub (spreading.continuousOn law)).norm
  refine le_mul_exp_of_le_integral (mul_nonneg A_nonneg K_nonneg)
    (distance.intervalIntegrable_of_Icc T_mem.1) fun t t_mem => ?_
  have apart := spreading.near T_mem law' law t t_mem
  have distance_integrable : IntervalIntegrable (fun s => ‖y' s - y s‖) volume 0 t :=
    (distance.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  have made : ∫ s in 0..t, ‖g' s - g s‖ ≤ ∫ s in 0..t, (δ + K * ‖y' s - y s‖) :=
    intervalIntegral.integral_mono_on t_mem.1
      (intervalIntegrable_norm_sub (spreading.square law') (spreading.square law) t_mem)
      (intervalIntegrable_const.add (distance_integrable.const_mul K))
      fun s s_mem => near s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const (distance_integrable.const_mul K),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
    smul_eq_mul] at made
  have short : t * δ ≤ δ * T := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left t_mem.2 δ_nonneg
  have := mul_le_mul_of_nonneg_left (made.trans (add_le_add_left short _)) A_nonneg
  refine apart.trans ?_
  linarith

/-- **Two courses with rates that differ by `δ`** more than their distance explains are near, where
`δ` is small. -/
theorem IsSpreading.norm_sub_lt_of_known (spreading : IsSpreading S T₀ A) {g g' y y' : ℝ → E}
    {K δ ε T T' : ℝ} (T_le : T ≤ T₀) (law : S T g y) (law' : S T' g' y') (T'_mem : T' ∈ Icc 0 T)
    (K_nonneg : 0 ≤ K) (δ_nonneg : 0 ≤ δ) (ε_pos : 0 < ε)
    (small : A * (1 + T) * Real.exp (A * K * T) * δ ≤ ε / 2) (start : ‖y' 0 - y 0‖ ≤ δ)
    (near : ∀ t ∈ Icc 0 T', ‖g' t - g t‖ ≤ δ + K * ‖y' t - y t‖) :
    ∀ t ∈ Icc 0 T', ‖y' t - y t‖ < ε := by
  intro t t_mem
  have A_nonneg : 0 ≤ A := zero_le_one.trans spreading.one_le
  have T_nonneg : 0 ≤ T := T'_mem.1.trans T'_mem.2
  have apart := spreading.norm_sub_le_of_rate ⟨T'_mem.1, T'_mem.2.trans T_le⟩
    (spreading.mono law T'_mem) law' K_nonneg δ_nonneg near t t_mem
  have exp_le : Real.exp (A * K * t) ≤ Real.exp (A * K * T) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (t_mem.2.trans T'_mem.2) (mul_nonneg A_nonneg K_nonneg))
  have sum_le : ‖y' 0 - y 0‖ + δ * T' ≤ (1 + T) * δ := by
    linarith [mul_le_mul_of_nonneg_left T'_mem.2 δ_nonneg]
  have := mul_le_mul (mul_le_mul_of_nonneg_left sum_le A_nonneg) exp_le (Real.exp_pos _).le
    (by positivity)
  linarith

/-- **Near starts and near rates give near solutions**, for as long as both last. -/
theorem IsMild.exists_near {F : ℝ → E → E} {K R T : ℝ} {y₀ : E} {y : ℝ → E}
    (mild : IsMild S F T y₀ y) (spreading : IsSpreading S T₀ A) (T_mem : T ∈ Icc 0 T₀)
    (within : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R) (K_nonneg : 0 ≤ K)
    (lipschitz : ∀ t x x', ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 → ‖F t x - F t x'‖ ≤ K * ‖x - x'‖)
    {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ (F' : ℝ → E → E) (y₀' : E) (y' : ℝ → E), ∀ T' ∈ Icc 0 T, IsMild S F' T' y₀' y' →
      ‖y₀' - y₀‖ ≤ δ → (∀ t x, ‖x‖ ≤ R + 1 → ‖F' t x - F t x‖ ≤ δ) →
        ∀ t ∈ Icc 0 T', ‖y' t - y t‖ < ε := by
  have A_nonneg : 0 ≤ A := zero_le_one.trans spreading.one_le
  have T_nonneg := T_mem.1
  -- the distance that is not to be reached
  let far := min ε 1
  have far_pos : 0 < far := lt_min ε_pos one_pos
  let growth := A * (1 + T) * Real.exp (A * K * T)
  have one_le : 1 ≤ growth := by
    have exp_le := Real.one_le_exp (mul_nonneg (mul_nonneg A_nonneg K_nonneg) T_nonneg)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le spreading.one_le (by linarith)) exp_le
  have growth_pos : 0 < growth := zero_lt_one.trans_le one_le
  refine ⟨far / (2 * growth), by positivity, ?_⟩
  intro F' y₀' y' T' T'_mem mild' start rates
  set δ := far / (2 * growth)
  have δ_pos : 0 < δ := by positivity
  have δ_growth : growth * δ = far / 2 := by
    simp only [δ]
    field_simp
  have distance := ((spreading.continuousOn mild'.law).sub
    ((spreading.continuousOn mild.law).mono (Icc_subset_Icc_right T'_mem.2))).norm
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
    rw [← none, mild.start, mild'.start] at reached
    have : δ ≤ growth * δ := le_mul_of_one_le_left δ_pos.le one_le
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
  have near := spreading.norm_sub_lt_of_known (ε := far) (T := T) (T' := τ) T_mem.2 mild.law
    (spreading.mono mild'.law τ_mem) ⟨τ_mem.1, τ_le⟩ K_nonneg δ_pos.le far_pos δ_growth.le
    (by rwa [mild.start, mild'.start])
    (fun t t_mem => by
      have split := norm_sub_le_norm_sub_add_norm_sub (F' t (y' t)) (F t (y' t)) (F t (y t))
      linarith [rates t _ (y'_le t t_mem), lipschitz t _ _ (y'_le t t_mem) (y_le t t_mem)])
    τ ⟨τ_mem.1, le_rfl⟩
  exact not_lt.mpr reached near

end MicroSimulator

module

public import MicroSimulator.Transport.Signals.Diverted /- sq_norm_sub_le -/
public import MicroSimulator.Transport.Signals.Made /- Carries.exists_reacting -/

/-!
# One bound on gradients for all flows

How steep a signal is decides how much a change of the flow changes it. `exists_slope_le` bounds
the gradient of a signal over the time by one number for all flows of no more than a given energy,
if no more is made of the signal than a multiple of what is there.

The signal is compared with one of which nothing is made, in one fixed flow. That one is bounded, so
the square mean of what the two differ by obeys an inequality of Grönwall, whatever the other flow.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} [IsFiniteMeasure device.volume] {level : ℝ → σ → ℝ}
  {D T : ℝ} {u₀ : ℝ → device.Flow}

/-- **The gradient of a signal over the time has one bound** for all flows whose energy is at most
`W`, where at most `K` times what is there and `C` is made of the signal. -/
theorem Carries.exists_slope_le (carries : device.Carries level D u₀) (T_nonneg : 0 ≤ T)
    {c₀ : Lp ℝ 2 device.volume} {M : ℝ} (start_le : ∀ᵐ x ∂device.volume, |c₀ x| ≤ M) {W K C : ℝ}
    (W_nonneg : 0 ≤ W) (K_nonneg : 0 ≤ K) (C_nonneg : 0 ≤ C) :
    ∃ G : ℝ, ∀ {u : ℝ → device.Flow} {p : ℝ → device.SoluteField} {g : ℝ → Lp ℝ 2 device.volume},
      MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)) → (∀ t ∈ Icc 0 T, ‖u t‖ ≤ W) →
      device.IsCarried level D 0 u T p g → MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)) →
      (p 0).fst = c₀ → (∀ t ∈ Icc 0 T, ‖g t‖ ≤ K * ‖(p t).fst‖ + C) →
        ∫ s in 0..T, ‖(p s).snd‖ ^ 2 ≤ G := by
  have D_pos := carries.D_pos
  -- a signal of which nothing is made
  obtain ⟨q, still, q_start⟩ := carries.exists_reacting (F := fun _ _ => 0) (K := 0) (C := 0)
    (G := 0) (L := 0) le_rfl T_nonneg
    ⟨by simp, fun _ _ => aestronglyMeasurable_const, by simp⟩ le_rfl le_rfl le_rfl (by
      intro _ _ _ _ _
      filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with x zero
      rw [zero, Pi.zero_apply, abs_zero, zero_mul, add_zero]) start_le
  obtain ⟨N, q_le⟩ := still.bounded
  obtain ⟨Q, Q_le⟩ := isCompact_Icc.exists_bound_of_continuousOn still.continuousOn
  obtain ⟨U, u₀_le⟩ := carries.bounded
  have U_nonneg : 0 ≤ U := (norm_nonneg _).trans (u₀_le 0)
  have Q_nonneg : 0 ≤ Q := (norm_nonneg _).trans (Q_le 0 ⟨le_rfl, T_nonneg⟩)
  let c := K * Q + C + |N| * (W + U)
  have c_nonneg : 0 ≤ c := by positivity
  let E := Real.exp (2 * D * T) / D
  have E_nonneg : 0 ≤ E := by positivity
  let a := E * (2 * c ^ 2 * T)
  let b := E * (2 * K ^ 2)
  have a_nonneg : 0 ≤ a := by positivity
  have b_nonneg : 0 ≤ b := by positivity
  let most := a * Real.exp (b * T)
  refine ⟨2 * ((a + b * (T * most)) / D) + 2 * ∫ s in 0..T, ‖(q s).snd‖ ^ 2, ?_⟩
  intro u p g u_square u_le signal g_square start g_le
  let X (t : ℝ) : ℝ := ‖(p t).fst - (q t).fst‖ ^ 2
  have X_continuous : ContinuousOn X (Icc 0 T) :=
    ((signal.continuousOn.sub still.continuousOn).norm).pow 2
  have X_integrable {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      IntervalIntegrable X MeasureTheory.volume 0 t :=
    (X_continuous.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  have energy (t : ℝ) (t_mem : t ∈ Icc 0 T) :
      X t + D * ∫ s in 0..t, ‖p s - q s‖ ^ 2 ≤ a + b * ∫ s in 0..t, X s := by
    have less : MeasureTheory.volume.restrict (Icc 0 t) ≤
        MeasureTheory.volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
    have near := (signal.mono t_mem).sq_norm_sub_le (still.mono t_mem) D_pos le_rfl
      (u_square.mono_measure less) ((carries.memLp T).mono_measure less)
      (g_square.mono_measure less) (memLp_const 0) (abs_nonneg N)
      (fun s s_mem => (q_le s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩).mono
        fun _ le => le.trans (le_abs_self N)) t ⟨t_mem.1, le_rfl⟩
    rw [start, q_start, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at near
    have added : ∫ s in Icc 0 t, (‖g s - 0‖ + |N| * ‖u s - u₀ s‖) ^ 2 ≤
        2 * c ^ 2 * T + 2 * K ^ 2 * ∫ s in 0..t, X s := by
      have each (s : ℝ) (s_mem : s ∈ Icc 0 t) :
          (‖g s - 0‖ + |N| * ‖u s - u₀ s‖) ^ 2 ≤ 2 * c ^ 2 + 2 * K ^ 2 * X s := by
        have s_mem' : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
        have flows : ‖u s - u₀ s‖ ≤ W + U :=
          (_root_.norm_sub_le _ _).trans (add_le_add (u_le s s_mem') (u₀_le s))
        have size : ‖(p s).fst‖ ≤ ‖(p s).fst - (q s).fst‖ + Q := by
          have := norm_le_norm_add_norm_sub' (p s).fst (q s).fst
          linarith [Q_le s s_mem']
        have sum : ‖g s - 0‖ + |N| * ‖u s - u₀ s‖ ≤ c + K * ‖(p s).fst - (q s).fst‖ := by
          rw [sub_zero]
          have := mul_le_mul_of_nonneg_left size K_nonneg
          have := mul_le_mul_of_nonneg_left flows (abs_nonneg N)
          simp only [c]
          linarith [g_le s s_mem']
        refine (pow_le_pow_left₀ (by positivity) sum 2).trans (add_sq_le.trans_eq ?_)
        simp only [X]
        ring
      have right : IntegrableOn (fun s => 2 * c ^ 2 + 2 * K ^ 2 * X s) (Icc 0 t) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1).mp
          (intervalIntegrable_const.add ((X_integrable t_mem).const_mul _))
      refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) right
        ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall each))).trans ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t_mem.1,
        intervalIntegral.integral_add intervalIntegrable_const
          ((X_integrable t_mem).const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul, mul_comm t]
      gcongr
      exact t_mem.2
    have X_total : 0 ≤ ∫ s in 0..t, X s :=
      intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _
    refine near.trans ?_
    calc (∫ s in Icc 0 t, (‖g s - 0‖ + |N| * ‖u s - u₀ s‖) ^ 2) / D * Real.exp (2 * D * t)
        ≤ (2 * c ^ 2 * T + 2 * K ^ 2 * ∫ s in 0..t, X s) / D * Real.exp (2 * D * T) := by
          gcongr
          exact t_mem.2
      _ = a + b * ∫ s in 0..t, X s := by
          simp only [a, b, E]
          ring
  have X_le : ∀ t ∈ Icc 0 T, X t ≤ most := fun t t_mem => by
    refine (le_mul_exp_of_le_integral b_nonneg (X_integrable ⟨T_nonneg, le_rfl⟩)
      (fun s s_mem => (le_add_of_nonneg_right (mul_nonneg D_pos.le
        (intervalIntegral.integral_nonneg s_mem.1 fun _ _ => sq_nonneg _))).trans
          (energy s s_mem)) t t_mem).trans ?_
    simp only [most]
    gcongr
    exact t_mem.2
  have whole := energy T ⟨T_nonneg, le_rfl⟩
  have total : ∫ s in 0..T, X s ≤ T * most := by
    refine (intervalIntegral.integral_mono_on T_nonneg (X_integrable ⟨T_nonneg, le_rfl⟩)
      intervalIntegrable_const X_le).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have steep : ∫ s in 0..T, ‖p s - q s‖ ^ 2 ≤ (a + b * (T * most)) / D := by
    rw [le_div_iff₀ D_pos]
    have := mul_le_mul_of_nonneg_left total b_nonneg
    have : 0 ≤ X T := sq_nonneg _
    linarith
  have square {w : ℝ → Lp ℝ³ 2 device.volume}
      (w_square : MemLp w 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
      IntervalIntegrable (fun s => ‖w s‖ ^ 2) MeasureTheory.volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
      (w_square.integrable_norm_pow two_ne_zero)
  have p_square : MemLp (fun s => (p s).snd) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    device.fieldSlope.comp_memLp' signal.square_integrable
  have q_square : MemLp (fun s => (q s).snd) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    device.fieldSlope.comp_memLp' still.square_integrable
  have both : IntervalIntegrable (fun s => ‖p s - q s‖ ^ 2) MeasureTheory.volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
      ((signal.square_integrable.sub still.square_integrable).integrable_norm_pow two_ne_zero)
  have split : ∫ s in 0..T, ‖(p s).snd‖ ^ 2 ≤
      ∫ s in 0..T, (2 * ‖p s - q s‖ ^ 2 + 2 * ‖(q s).snd‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on T_nonneg (square p_square)
      ((both.const_mul 2).add ((square q_square).const_mul 2)) fun s _ => ?_
    have part : ‖(p s).snd - (q s).snd‖ ≤ ‖p s - q s‖ := WithLp.norm_snd_le _ (p s - q s)
    have sum : ‖(p s).snd‖ ≤ ‖p s - q s‖ + ‖(q s).snd‖ := by
      have := norm_le_norm_add_norm_sub' (p s).snd (q s).snd
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) sum 2).trans (add_sq_le.trans_eq (by ring))
  rw [intervalIntegral.integral_add (both.const_mul 2) ((square q_square).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at split
  linarith

end MicroSimulator.Device

module

public import MicroSimulator.Transport.Signals.Diverted /- exists_sq_norm_sub_le -/
public import MicroSimulator.Transport.Signals.Made /- Carries.exists_reacting -/

/-!
# One bound on gradients for all flows

How steep a signal is decides how much a change of the flow changes it. `exists_slope_le` bounds
the gradient of a signal over the time by one number. It holds for all flows of no more than a given
energy, all starts of no more than a given size, and all times of the clock at which the signal may
start, if no more is made of the signal than a multiple of what is there.

The signal is compared with one of which nothing is made, in one fixed flow and from one fixed
start. That one is bounded, so the square mean of what the two differ by obeys an inequality of
Grönwall, whatever the other flow.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} [IsFiniteMeasure device.volume] {level : ℝ → σ → ℝ}
  {D T : ℝ} {u₀ : ℝ → device.Flow}

/-- **The gradient of a signal over the time has one bound**, from every time `r` of the clock on,
for all flows whose energy is at most `W` and all starts whose size is at most `S`, where at most
`K` times what is there and `C` is made of the signal. -/
theorem Carries.exists_slope_le (carries : device.Carries level D u₀) (T_nonneg : 0 ≤ T)
    {W K C S : ℝ} (K_nonneg : 0 ≤ K) :
    ∃ G : ℝ, ∀ {u : ℝ → device.Flow} {p : ℝ → device.SoluteField} {g : ℝ → Lp ℝ 2 device.volume}
      {r T' : ℝ}, 0 ≤ r → 0 ≤ T' → r + T' ≤ T →
      MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T')) → (∀ t ∈ Icc 0 T', ‖u t‖ ≤ W) →
      device.IsCarried (fun t => level (r + t)) D 0 u T' p g →
      MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T')) → ‖(p 0).fst‖ ≤ S →
      (∀ t ∈ Icc 0 T', ‖g t‖ ≤ K * ‖(p t).fst‖ + C) → ∫ s in 0..T', ‖(p s).snd‖ ^ 2 ≤ G := by
  have D_pos := carries.D_pos
  -- a signal of which nothing is made
  obtain ⟨q, still, -⟩ := carries.exists_reacting (F := fun _ _ => 0) (K := 0) (C := 0)
    (G := 0) (L := 0) (x₀ := 0) (M := 0) le_rfl T_nonneg
    ⟨by simp, fun _ _ => aestronglyMeasurable_const, by simp⟩ le_rfl le_rfl le_rfl (by
      intro _ _ _ _ _
      filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with x zero
      rw [zero, Pi.zero_apply, abs_zero, zero_mul, add_zero]) (by
      filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with x zero
      rw [zero, Pi.zero_apply, abs_zero])
  obtain ⟨N, q_le⟩ := still.bounded
  obtain ⟨Q, Q_le⟩ := isCompact_Icc.exists_bound_of_continuousOn still.continuousOn
  obtain ⟨U, u₀_le⟩ := carries.bounded
  have Q_nonneg : 0 ≤ Q := (norm_nonneg _).trans (Q_le 0 ⟨le_rfl, T_nonneg⟩)
  let c := K * Q + C + |N| * (‖device.stir‖ * (W + U))
  obtain ⟨A, A_nonneg, near⟩ := exists_sq_norm_sub_le (device := device) (K := K) D_pos T_nonneg
  refine ⟨2 * (A * ((S + Q) ^ 2 + c ^ 2) / D) + 2 * ∫ s in 0..T, ‖(q s).snd‖ ^ 2, ?_⟩
  intro u p g r T' r_nonneg T'_nonneg ends u_square u_le signal g_square start_le g_le
  have r_mem : r ∈ Icc 0 T := ⟨r_nonneg, by linarith⟩
  have T'_mem : T' ∈ Icc 0 (T - r) := ⟨T'_nonneg, by linarith⟩
  have inside {t : ℝ} (t_mem : t ∈ Icc 0 T') : t + r ∈ Icc 0 T :=
    ⟨by linarith [t_mem.1], by linarith [t_mem.2]⟩
  have still' := (still.later r_mem).mono T'_mem
  simp only [add_comm _ r] at still'
  have close := near ⟨T'_nonneg, by linarith⟩ signal still' u_square
    ((carries.later r).memLp T') g_square (memLp_const 0) (abs_nonneg N)
    (fun t t_mem => (q_le (r + t) (add_comm t r ▸ inside t_mem)).mono
      fun _ le => le.trans (le_abs_self N)) (c := c) (fun t t_mem => by
      have there := Q_le (r + t) (add_comm t r ▸ inside t_mem)
      have flows : ‖u t - u₀ (r + t)‖ ≤ W + U :=
        (_root_.norm_sub_le _ _).trans (add_le_add (u_le t t_mem) (u₀_le _))
      have size := norm_le_norm_add_norm_sub' (p t).fst (q (r + t)).fst
      have := mul_le_mul_of_nonneg_left size K_nonneg
      have := mul_le_mul_of_nonneg_left there K_nonneg
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left flows (norm_nonneg device.stir))
        (abs_nonneg N)
      rw [sub_zero]
      simp only [c]
      linarith [g_le t t_mem]) T' ⟨T'_nonneg, le_rfl⟩
  have apart : ‖(p 0).fst - (q (r + 0)).fst‖ ≤ S + Q :=
    (_root_.norm_sub_le _ _).trans (add_le_add start_le (Q_le _ (by rwa [add_zero])))
  have steep : ∫ s in 0..T', ‖p s - q (r + s)‖ ^ 2 ≤ A * ((S + Q) ^ 2 + c ^ 2) / D := by
    rw [le_div_iff₀ D_pos]
    have := mul_le_mul_of_nonneg_left (add_le_add_left
      (pow_le_pow_left₀ (norm_nonneg _) apart 2) (c ^ 2)) A_nonneg
    linarith [sq_nonneg ‖(p T').fst - (q (r + T')).fst‖]
  have square {w : ℝ → Lp ℝ³ 2 device.volume} {R : ℝ} (R_nonneg : 0 ≤ R)
      (w_square : MemLp w 2 (MeasureTheory.volume.restrict (Icc 0 R))) :
      IntervalIntegrable (fun s => ‖w s‖ ^ 2) MeasureTheory.volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le R_nonneg).mpr
      (w_square.integrable_norm_pow two_ne_zero)
  have p_square : MemLp (fun s => (p s).snd) 2 (MeasureTheory.volume.restrict (Icc 0 T')) :=
    device.fieldSlope.comp_memLp' signal.square_integrable
  have q_square : MemLp (fun s => (q (r + s)).snd) 2
      (MeasureTheory.volume.restrict (Icc 0 T')) :=
    device.fieldSlope.comp_memLp' still'.square_integrable
  have q_whole : MemLp (fun s => (q s).snd) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    device.fieldSlope.comp_memLp' still.square_integrable
  have both : IntervalIntegrable (fun s => ‖p s - q (r + s)‖ ^ 2) MeasureTheory.volume 0 T' :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T'_nonneg).mpr
      ((signal.square_integrable.sub still'.square_integrable).integrable_norm_pow two_ne_zero)
  have split : ∫ s in 0..T', ‖(p s).snd‖ ^ 2 ≤
      ∫ s in 0..T', (2 * ‖p s - q (r + s)‖ ^ 2 + 2 * ‖(q (r + s)).snd‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on T'_nonneg (square T'_nonneg p_square)
      ((both.const_mul 2).add ((square T'_nonneg q_square).const_mul 2)) fun s _ => ?_
    have part : ‖(p s).snd - (q (r + s)).snd‖ ≤ ‖p s - q (r + s)‖ :=
      WithLp.norm_snd_le _ (p s - q (r + s))
    have sum : ‖(p s).snd‖ ≤ ‖p s - q (r + s)‖ + ‖(q (r + s)).snd‖ := by
      have := norm_le_norm_add_norm_sub' (p s).snd (q (r + s)).snd
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) sum 2).trans (add_sq_le.trans_eq (by ring))
  have less : ∫ s in 0..T', ‖(q (r + s)).snd‖ ^ 2 ≤ ∫ s in 0..T, ‖(q s).snd‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun s => ‖(q s).snd‖ ^ 2), add_zero]
    exact intervalIntegral.integral_mono_interval r_nonneg (by linarith) ends
      (.of_forall fun _ => sq_nonneg _) (square T_nonneg q_whole)
  rw [intervalIntegral.integral_add (both.const_mul 2) ((square T'_nonneg q_square).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at split
  linarith

end MicroSimulator.Device

module

public import MicroSimulator.Transport.Signals.Diverted /- exists_sq_norm_sub_le -/
public import MicroSimulator.Transport.Signals.Made /- Carries.exists_reacting -/

/-!
# One bound on gradients for all flows

How steep a signal is decides how much a change of the flow changes it. `exists_slope_le` bounds
the gradient of a signal over the time by one number. It holds for all flows of no more than a given
energy, all starts of no more than a given size, and all times of the clock at which the signal may
start, if no more is made of the signal than a multiple of what is there. The levels of the ports
may be any of those that change in steps alike.

The signal is compared with one of which nothing is made, between the same levels, in one fixed flow
and from one fixed start. That one is bounded, so the square mean of what the two differ by obeys an
inequality of Grönwall, whatever the other flow. It is no steeper itself than the fields that move
with the levels, `IsStepped.exists_still_le`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} [IsFiniteMeasure device.volume]
  {levels : Set (ℝ → σ → ℝ)} {T α β : ℝ}
  {D₀ : ℝ → Lp ℝ ⊤ device.volume} {u₀ : ℝ → device.Flow}

omit [IsFiniteMeasure device.volume] in
/-- The square of what a course of fields is can be integrated. -/
private theorem intervalIntegrable_sq {X : Type*} [NormedAddCommGroup X] {w : ℝ → X} {R : ℝ}
    (R_nonneg : 0 ≤ R) (w_square : MemLp w 2 (MeasureTheory.volume.restrict (Icc 0 R))) :
    IntervalIntegrable (fun s => ‖w s‖ ^ 2) MeasureTheory.volume 0 R :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le R_nonneg).mpr
    (w_square.integrable_norm_pow two_ne_zero)

omit [IsFiniteMeasure device.volume] in
/-- **A signal of which nothing is made is no steeper than its levels make it**: over the time, one
number is above the signals of all levels that change in steps alike, in all flows of no more than a
given energy and for all diffusivities between two given numbers, as long as the signals are no
larger than `Q`. -/
theorem IsStepped.exists_still_le (stepped : device.IsStepped levels T) (α_pos : 0 < α) (U Q : ℝ) :
    ∃ G : ℝ, ∀ level ∈ levels, ∀ (D : ℝ → Lp ℝ ⊤ device.volume) (u : ℝ → device.Flow)
      (q : ℝ → device.SoluteField), device.Diffuses (Icc 0 T) D α β →
      AEStronglyMeasurable u MeasureTheory.volume → (∀ t, ‖u t‖ ≤ U) →
      device.IsCarried level D 0 u T q (fun _ => 0) → (∀ t ∈ Icc 0 T, ‖(q t).fst‖ ≤ Q) →
        ∫ s in 0..T, ‖q s‖ ^ 2 ≤ G := by
  induction stepped with
  | start => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ => by rw [intervalIntegral.integral_same]⟩
  | @step T T' before le K moves known =>
    obtain ⟨G, known⟩ := known
    have T_nonneg := before.nonneg
    obtain ⟨r, rfl⟩ : ∃ r, T' = T + r := ⟨T' - T, by ring⟩
    have r_nonneg : 0 ≤ r := by linarith
    let S := (β + 0) * K + ‖device.gift‖ * K +
      |K| * (‖device.current 0‖ + ‖device.stir‖ * U)
    let E := ((Q + K) ^ 2 + r * S ^ 2 / α) * Real.exp (2 * α * r)
    refine ⟨G + (2 * (E / α) + r * (2 * K ^ 2)), ?_⟩
    intro level mem D u q diffuses measurable u_le signal q_le
    obtain ⟨now, held, rate, moving, held_le, same⟩ := moves level mem
    have first := known level mem D u q (diffuses.mono (Icc_subset_Icc_right le)) measurable
      u_le (signal.mono ⟨T_nonneg, le⟩) fun t t_mem => q_le t ⟨t_mem.1, t_mem.2.trans le⟩
    have inside {t : ℝ} (t_mem : t ∈ Icc 0 r) : T + t ∈ Icc T (T + r) :=
      ⟨by linarith [t_mem.1], by linarith [t_mem.2]⟩
    -- the last stretch
    have later := signal.later (r := T) ⟨T_nonneg, le⟩
    simp only [add_sub_cancel_left, add_comm _ T] at later
    have between : device.IsCarried (fun t => now (T + t)) (fun t => D (T + t)) 0
        (fun t => u (T + t)) r (fun t => q (T + t)) fun _ => 0 := by
      refine later.congr r_nonneg (fun _ _ => rfl) (.of_forall fun _ _ => rfl) ?_
        (.of_forall fun _ _ => rfl)
      have inner : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ r :=
        (Measure.ae_ne MeasureTheory.volume 0).and (Measure.ae_ne MeasureTheory.volume r)
      filter_upwards [inner] with t t_ne t_mem
      exact same (T + t) ⟨by linarith [t_mem.1.lt_of_ne' t_ne.1],
        by linarith [t_mem.2.lt_of_ne t_ne.2]⟩
    have spreads := diffuses.restart (r := T) ⟨T_nonneg, le⟩
    simp only [add_sub_cancel_left, add_comm _ T] at spreads
    have energy := between.norm_sub_held_sq_le (moving.later T) spreads le_rfl
      (fun t t_mem => (held_le _ (inside t_mem)).2) (fun t t_mem => (held_le _ (inside t_mem)).1)
      (measurable.comp_measurePreserving (measurePreserving_add_left _ T)).restrict
      (fun _ => u_le _) (t := r) ⟨r_nonneg, le_rfl⟩
    have start : ‖(q (T + 0)).fst - (held (T + 0)).fst‖ ≤ Q + K :=
      (_root_.norm_sub_le _ _).trans (add_le_add
        (q_le _ ⟨by linarith, by linarith⟩) ((WithLp.norm_fst_le _ _).trans
          (held_le _ (inside ⟨le_rfl, r_nonneg⟩)).1))
    have away : ∫ s in 0..r, ‖q (T + s) - held (T + s)‖ ^ 2 ≤ E / α := by
      rw [le_div_iff₀ α_pos]
      have grown := mul_le_mul_of_nonneg_right (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _)
        start 2) (r * S ^ 2 / α)) (Real.exp_pos (2 * α * r)).le
      have := sq_nonneg ‖(q (T + r)).fst - (held (T + r)).fst‖
      linarith
    have q_square := between.square_integrable
    have held_square : MemLp (fun t => held (T + t)) 2
        (MeasureTheory.volume.restrict (Icc 0 r)) :=
      memLp_course_of_continuous (moving.later T).continuous r
    have last : ∫ s in 0..r, ‖q (T + s)‖ ^ 2 ≤ 2 * (E / α) + r * (2 * K ^ 2) := by
      have apart := (intervalIntegrable_sq r_nonneg (q_square.sub held_square)).const_mul 2
      have bound := intervalIntegral.integral_mono_on r_nonneg
        (intervalIntegrable_sq r_nonneg q_square)
        (apart.add (intervalIntegrable_const (c := 2 * K ^ 2))) fun s s_mem => by
          have sum := norm_le_norm_add_norm_sub' (q (T + s)) (held (T + s))
          have size := (held_le _ (inside s_mem)).1
          refine (pow_le_pow_left₀ (norm_nonneg _) (sum.trans (add_comm _ _).le) 2).trans
            (add_sq_le.trans ?_)
          have := pow_le_pow_left₀ (norm_nonneg _) size 2
          change 2 * (_ + _) ≤ 2 * ‖q (T + s) - held (T + s)‖ ^ 2 + 2 * K ^ 2
          linarith
      rw [intervalIntegral.integral_add apart intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul] at bound
      refine bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left away zero_le_two) _)
    have whole := intervalIntegrable_sq (by linarith) signal.square_integrable
    have split := intervalIntegral.integral_add_adjacent_intervals
      (whole.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (by linarith)]
        exact ⟨T_nonneg, le⟩)) : IntervalIntegrable (fun s => ‖q s‖ ^ 2) MeasureTheory.volume 0 T)
      (whole.mono_set (uIcc_subset_uIcc_right (by
        rw [uIcc_of_le (by linarith)]
        exact ⟨T_nonneg, le⟩)))
    have moved := intervalIntegral.integral_comp_add_left (a := 0) (b := r)
      (fun s => ‖q s‖ ^ 2) T
    rw [add_zero] at moved
    rw [← split, ← moved]
    exact add_le_add first last

/-- **The gradient of a signal over the time has one bound**, from every time `r` of the clock on,
for all levels that change in steps alike and are at most `N`, all flows whose energy is at most
`W`, all diffusivities between two given numbers, and all starts whose size is at most `S`, where at
most `K` times what is there and `C` is made of the signal. -/
theorem IsStepped.exists_slope_le (stepped : device.IsStepped levels T)
    (carries : ∀ level ∈ levels, device.Carries level D₀ α β u₀) {N : ℝ}
    (level_le : ∀ level ∈ levels, ∀ t i, level t i ≤ N) {W K C S : ℝ} (K_nonneg : 0 ≤ K) :
    ∃ G : ℝ, ∀ level ∈ levels, ∀ {D : ℝ → Lp ℝ ⊤ device.volume} {u : ℝ → device.Flow}
      {p : ℝ → device.SoluteField} {g : ℝ → Lp ℝ 2 device.volume} {r T' : ℝ},
      0 ≤ r → 0 ≤ T' → r + T' ≤ T → device.Diffuses (Icc 0 T') D α β →
      MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T')) → (∀ t ∈ Icc 0 T', ‖u t‖ ≤ W) →
      device.IsCarried (fun t => level (r + t)) D 0 u T' p g →
      MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T')) → ‖(p 0).fst‖ ≤ S →
      (∀ t ∈ Icc 0 T', ‖g t‖ ≤ K * ‖(p t).fst‖ + C) → ∫ s in 0..T', ‖(p s).snd‖ ^ 2 ≤ G := by
  rcases levels.eq_empty_or_nonempty with rfl | ⟨level₀, mem₀⟩
  · exact ⟨0, fun _ mem => mem.elim⟩
  have T_nonneg := stepped.nonneg
  have α_pos := (carries level₀ mem₀).diffuses.pos
  obtain ⟨U, u₀_le⟩ := (carries level₀ mem₀).bounded
  -- signals of which nothing is made
  have none_le : ∀ᵐ x ∂device.volume, |(0 : Lp ℝ 2 device.volume) x| ≤ |N| := by
    filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with x zero
    rw [zero, Pi.zero_apply, abs_zero]
    exact abs_nonneg N
  have exists_still (level) (mem : level ∈ levels) :
      ∃ q, device.IsCarried level D₀ 0 u₀ T q (fun _ => 0) ∧
        ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(q t).fst x| ≤ |N| := by
    obtain ⟨q, still, start⟩ := (carries level mem).exists_reacting (F := fun _ _ => 0) (K := 0)
      (C := 0) (G := 0) (L := 0) (x₀ := 0) le_rfl T_nonneg
      ⟨by simp, fun _ _ => aestronglyMeasurable_const, by simp⟩ le_rfl le_rfl le_rfl (by
        intro _ _ _ _ _
        filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with x zero
        rw [zero, Pi.zero_apply, abs_zero, zero_mul, add_zero]) none_le
    refine ⟨q, still, fun t t_mem => still.abs_le (carries level mem).inside
      ((carries level mem).diffusing T) le_rfl
      ((carries level mem).memLp T) (memLp_const 0) (m := fun _ => |N|) (integrates_const T |N|)
      (memLp_const 0) (fun _ _ => abs_nonneg N) (.of_forall fun t _ i => ?_) ?_
      (.of_forall fun _ _ => ?_) t_mem⟩
    · exact (abs_of_nonneg ((carries level mem).level_nonneg t i)).trans_le
        ((level_le level mem t i).trans (le_abs_self N))
    · rw [start]
      exact none_le
    · filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with x zero
      rw [zero, Pi.zero_apply, abs_zero]
  let Q := device.volume.real univ ^ (2 : ENNReal).toReal⁻¹ * |N|
  have Q_nonneg : 0 ≤ Q := by positivity
  obtain ⟨G₀, still_le⟩ := stepped.exists_still_le (β := β) α_pos U Q
  let c := K * Q + C + |N| * (‖device.stir‖ * (W + U))
  obtain ⟨A, A_nonneg, near⟩ := exists_sq_norm_sub_le (device := device) (K := K) α_pos T_nonneg
  refine ⟨2 * (A * ((S + Q) ^ 2 + c ^ 2 + (2 * β) ^ 2 * G₀) / α) + 2 * G₀, ?_⟩
  intro level mem D u p g r T' r_nonneg T'_nonneg ends diffuses u_square u_le signal
    g_square start_le g_le
  have carries := carries level mem
  obtain ⟨q, still, q_le⟩ := exists_still level mem
  have Q_le (t : ℝ) (t_mem : t ∈ Icc 0 T) : ‖(q t).fst‖ ≤ Q :=
    Lp.norm_le_of_ae_bound (abs_nonneg N) (q_le t t_mem)
  have r_mem : r ∈ Icc 0 T := ⟨r_nonneg, by linarith⟩
  have T'_mem : T' ∈ Icc 0 (T - r) := ⟨T'_nonneg, by linarith⟩
  have inside {t : ℝ} (t_mem : t ∈ Icc 0 T') : t + r ∈ Icc 0 T :=
    ⟨by linarith [t_mem.1], by linarith [t_mem.2]⟩
  have still' := (still.later r_mem).mono T'_mem
  simp only [add_comm _ r] at still'
  have q_square : MemLp (fun s => (q (r + s)).snd) 2
      (MeasureTheory.volume.restrict (Icc 0 T')) :=
    device.fieldSlope.comp_memLp' still'.square_integrable
  have q_whole : MemLp (fun s => (q s).snd) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    device.fieldSlope.comp_memLp' still.square_integrable
  have less : ∫ s in 0..T', ‖(q (r + s)).snd‖ ^ 2 ≤ ∫ s in 0..T, ‖(q s).snd‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun s => ‖(q s).snd‖ ^ 2), add_zero]
    exact intervalIntegral.integral_mono_interval r_nonneg (by linarith) ends
      (.of_forall fun _ => sq_nonneg _) (intervalIntegrable_sq T_nonneg q_whole)
  have gentle : ∫ s in 0..T, ‖(q s).snd‖ ^ 2 ≤ G₀ :=
    (intervalIntegral.integral_mono_on T_nonneg (intervalIntegrable_sq T_nonneg q_whole)
      (intervalIntegrable_sq T_nonneg still.square_integrable) fun s _ =>
        pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ (q s)) 2).trans
          (still_le level mem D₀ u₀ q (carries.diffusing T) carries.measurable u₀_le still Q_le)
  have there := (carries.later r).diffusing T'
  have uneven : ∫ s in Icc 0 T', (‖D s - D₀ (r + s)‖ * ‖(q (r + s)).snd‖) ^ 2 ≤
      (2 * β) ^ 2 * G₀ := by
    have whole : IntegrableOn (fun s => (2 * β) ^ 2 * ‖(q (r + s)).snd‖ ^ 2) (Icc 0 T') :=
      (q_square.integrable_norm_pow two_ne_zero).const_mul _
    refine (setIntegral_mono_on (diffuses.memLp_uneven there still'.square_integrable).integrable_sq
      whole measurableSet_Icc fun s s_mem => ?_).trans ?_
    · rw [mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
      exact (_root_.norm_sub_le _ _).trans ((add_le_add (diffuses.le s s_mem)
        (there.le s s_mem)).trans_eq (two_mul β).symm)
    · rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le T'_nonneg]
      exact mul_le_mul_of_nonneg_left (less.trans gentle) (sq_nonneg _)
  have close := near ⟨T'_nonneg, by linarith⟩ diffuses there signal still' u_square
    ((carries.later r).memLp T') g_square (memLp_const 0) (abs_nonneg N)
    (fun t t_mem => q_le (r + t) (add_comm t r ▸ inside t_mem)) (c := c) (fun t t_mem => by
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
      linarith [g_le t t_mem]) uneven T' ⟨T'_nonneg, le_rfl⟩
  have apart : ‖(p 0).fst - (q (r + 0)).fst‖ ≤ S + Q :=
    (_root_.norm_sub_le _ _).trans (add_le_add start_le (Q_le _ (by rwa [add_zero])))
  have steep : ∫ s in 0..T', ‖p s - q (r + s)‖ ^ 2 ≤
      A * ((S + Q) ^ 2 + c ^ 2 + (2 * β) ^ 2 * G₀) / α := by
    rw [le_div_iff₀ α_pos]
    have := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
      (pow_le_pow_left₀ (norm_nonneg _) apart 2) (c ^ 2)) ((2 * β) ^ 2 * G₀)) A_nonneg
    linarith [sq_nonneg ‖(p T').fst - (q (r + T')).fst‖]
  have p_square : MemLp (fun s => (p s).snd) 2 (MeasureTheory.volume.restrict (Icc 0 T')) :=
    device.fieldSlope.comp_memLp' signal.square_integrable
  have both : IntervalIntegrable (fun s => ‖p s - q (r + s)‖ ^ 2) MeasureTheory.volume 0 T' :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T'_nonneg).mpr
      ((signal.square_integrable.sub still'.square_integrable).integrable_norm_pow two_ne_zero)
  have split : ∫ s in 0..T', ‖(p s).snd‖ ^ 2 ≤
      ∫ s in 0..T', (2 * ‖p s - q (r + s)‖ ^ 2 + 2 * ‖(q (r + s)).snd‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on T'_nonneg (intervalIntegrable_sq T'_nonneg p_square)
      ((both.const_mul 2).add ((intervalIntegrable_sq T'_nonneg q_square).const_mul 2))
        fun s _ => ?_
    have part : ‖(p s).snd - (q (r + s)).snd‖ ≤ ‖p s - q (r + s)‖ :=
      WithLp.norm_snd_le _ (p s - q (r + s))
    have sum : ‖(p s).snd‖ ≤ ‖p s - q (r + s)‖ + ‖(q (r + s)).snd‖ := by
      have := norm_le_norm_add_norm_sub' (p s).snd (q (r + s)).snd
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) sum 2).trans (add_sq_le.trans_eq (by ring))
  rw [intervalIntegral.integral_add (both.const_mul 2)
    ((intervalIntegrable_sq T'_nonneg q_square).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at split
  linarith

end MicroSimulator.Device

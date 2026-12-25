module

public import MicroSimulator.Transport.Signals.Compared /- excess_le_of_moved -/

/-!
# Signals in two flows

Where the cells of a colony change the flow, two colonies stand in two flows, and to compare them is
to compare signals that different flows carry. What the flows `u` and `u'` differ by moves the
second signal `c'` as well as what the signals differ by:

  `c u - c' u' = (c - c') u + c' (u - u')`.

The first part makes nothing, as in one flow. The second moves `c'` along `∇c'`, so in a moment it
changes amounts by at most `‖u - u'‖ ‖∇c'‖`, `IsCarried.norm_toAmount_sub_le_of_flows`. Only the
gradient of one of the two signals enters, and no bound on either.

In the square mean two such signals stay near as well, `IsCarried.sq_norm_sub_le`, and so do their
gradients over the time. There `M ‖u - u'‖` enters, where `M` is above one of the signals.
Diffusion takes up what the flows move apart.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {level : ℝ → σ → ℝ} {D v T : ℝ}
  {u u' : ℝ → device.Flow} {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume}
  {F : ℝ → Lp ℝ³ 2 device.volume}

/-! ### In amount -/

/-- **What two flows do differently to a signal** `c`, tested with a field `e` between `-1` and `1`
that is zero in the ports: at most what the flows differ by, times the gradient of `c`. -/
theorem IsMoved.inner_diverted_le {c : device.SoluteField} {now : σ → ℝ}
    (c_mem : c ∈ device.solutes now) {M : ℝ} (c_le : ∀ᵐ x ∂device.volume, |c.fst x| ≤ M)
    {e : device.differences} (e_le : ∀ᵐ x ∂device.volume, |e.1.fst x| ≤ 1) {a a' : device.Flow}
    (apart : device.reservoirs.AreApart) {F F' : device.SoluteField} (moved : IsMoved c.fst a F)
    (moved' : IsMoved c.fst a' F') : ⟪F - F', e.1⟫ ≤ ‖a - a'‖ * ‖c.snd‖ := by
  let G := (memLp_smul_of_le e_le (a - a').1).toLp
  have G_eq := (memLp_smul_of_le e_le (a - a').1).coeFn_toLp
  have G_le : ‖G‖ ≤ ‖a - a'‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [G_eq, e_le] with x same le
    rw [same, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) le
  have back := Flow.inner_flux_add apart (a - a') c_mem e c_le e_le (F := (F - F').snd) (by
    filter_upwards [moved.snd, moved'.snd, Lp.coeFn_sub F.snd F'.snd, Lp.coeFn_sub a.1 a'.1]
      with x one two three four
    have four : (a - a').1 x = a.1 x - a'.1 x := four
    rw [four, smul_sub, ← one, ← two]
    exact three) G_eq
  have drawn : ⟪(F - F').fst, e.1.fst⟫ =
      ∫ x, device.draw (a - a').1 x * (c.fst x * e.1.fst x) ∂device.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [moved.fst, moved'.fst, Lp.coeFn_sub F.fst F'.fst,
      Lp.coeFn_sub (device.current a.1).fst (device.current a'.1).fst] with x one two three four
    have three : (F - F').fst x = F.fst x - F'.fst x := three
    have four : (device.current a.1 - device.current a'.1).fst x = _ - _ := four
    rw [fst_current_sub] at four
    have four : device.draw (a - a').1 x =
      (device.current a.1).fst x - (device.current a'.1).fst x := four
    rw [three, one, two, four]
    change e.1.fst x * (c.fst x * _ - c.fst x * _) = _
    ring
  have value : ⟪F - F', e.1⟫ = -⟪G, c.snd⟫ := by
    change ⟪(F - F').fst, e.1.fst⟫ + ⟪(F - F').snd, e.1.snd⟫ = _
    rw [drawn]
    exact eq_neg_of_add_eq_zero_left back
  rw [value]
  exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right G_le (norm_nonneg _)))

/-- A cut of a field is between zero and one. -/
theorem abs_cut_le {β : ℝ → ℝ} {K : ℝ} (cut : IsCut β K) (mono : Monotone β)
    (le_one : ∀ y, β y ≤ 1) (q : device.SoluteField) :
    ∀ᵐ x ∂device.volume, |(cut.field q).fst x| ≤ 1 := by
  filter_upwards [cut.lipschitz.coeFn_compLp (cut.zero 0 le_rfl) q.fst] with x value
  refine (congrArg abs value).trans_le ?_
  exact (abs_of_nonneg (cut.nonneg_apply mono _)).trans_le (le_one _)

/-- What two flows differ by times the gradient of a signal can be integrated in time. -/
theorem intervalIntegrable_diverted (T_nonneg : 0 ≤ T)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (p_square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun s => ‖u s - u' s‖ * ‖(p s).snd‖) MeasureTheory.volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg]
  exact (u_square.sub u'_square).norm.integrable_mul (device.fieldSlope.comp_memLp' p_square).norm

/-- **Two signals that two flows carry are no farther apart in amount** than they were at the start,
what was made of them differently since, and twice what the flows differ by, times the gradient of
one of the signals. -/
theorem IsCarried.norm_toAmount_sub_le_of_flows [IsFiniteMeasure device.volume]
    (signal : device.IsCarried level D v u T p g) (signal' : device.IsCarried level D v u' T p' g')
    (D_nonneg : 0 ≤ D) (v_nonneg : 0 ≤ v)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    ‖toAmount _ (p t).fst - toAmount _ (p' t).fst‖ ≤
      ‖toAmount _ (p 0).fst - toAmount _ (p' 0).fst‖ +
        ∫ s in 0..t, (‖toAmount _ (g s) - toAmount _ (g' s)‖ +
          2 * (‖u s - u' s‖ * ‖(p' s).snd‖)) := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  obtain ⟨F', flux'⟩ := signal'.exists_isFlux u'_square
  obtain ⟨M, p'_le⟩ := signal'.bounded
  have law := signal.isWeakLaw T_nonneg flux g_square
  have law' := signal'.isWeakLaw T_nonneg flux' g'_square
  have diverted := intervalIntegrable_diverted T_nonneg u_square u'_square signal'.square_integrable
  have zero_in {q : ℝ → device.SoluteField} (mem : ∀ᵐ s, s ∈ Icc 0 T → q s ∈ device.solutes 0) :
      ∀ᵐ s, s ∈ Icc 0 T → ∃ now, q s ∈ device.solutes now ∧ ∀ i, now i ≤ 0 :=
    mem.mono fun s inside s_mem => ⟨0, inside s_mem, fun _ => le_rfl⟩
  have above := excess_le_of_moved D_nonneg v_nonneg (isWeakLaw_sub law law')
    (signal.square_integrable.sub signal'.square_integrable) (zero_in (signal.sub_mem signal'))
    (g_square.sub g'_square) diverted (by
      filter_upwards [flux.eq, flux'.eq, signal.sub_mem signal', signal'.mem]
        with s first second inside inside' s_mem β K K₀ cut mono le_one slope_le
      obtain ⟨H, between⟩ := exists_isMoved (p'_le s s_mem) (u s)
      have kept := ((first s_mem).sub between).inner_cut_le (q := p s - p' s)
        (signal.supplies s s_mem) cut mono slope_le (fun _ => le_rfl) (inside s_mem)
      have diverted := between.inner_diverted_le (inside' s_mem) (p'_le s s_mem)
        (e := ⟨_, cut.field_mem (fun _ => le_rfl) (inside s_mem)⟩) (abs_cut_le cut mono le_one _)
          (signal.supplies s s_mem).apart (second s_mem)
      rw [← sub_add_sub_cancel (F s) H (F' s), inner_add_left]
      linarith) t_mem
  have below := excess_le_of_moved D_nonneg v_nonneg (isWeakLaw_sub law' law)
    (signal'.square_integrable.sub signal.square_integrable) (zero_in (signal'.sub_mem signal))
    (g'_square.sub g_square) diverted (by
      filter_upwards [flux.eq, flux'.eq, signal'.sub_mem signal, signal'.mem]
        with s first second inside inside' s_mem β K K₀ cut mono le_one slope_le
      obtain ⟨H, between⟩ := exists_isMoved (p'_le s s_mem) (u s)
      have kept := (between.sub (first s_mem)).inner_cut_le (q := p' s - p s)
        (signal.supplies s s_mem) cut mono slope_le (fun _ => le_rfl) (inside s_mem)
      have diverted := (second s_mem).inner_diverted_le (inside' s_mem) (p'_le s s_mem)
        (e := ⟨_, cut.field_mem (fun _ => le_rfl) (inside s_mem)⟩) (abs_cut_le cut mono le_one _)
          (signal.supplies s s_mem).apart between
      rw [← sub_add_sub_cancel (F' s) H (F s), inner_add_left, norm_sub_rev (u s)]
      linarith) t_mem
  have part := diverted.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]) :
    uIcc 0 t ⊆ uIcc 0 T)
  have sum : ∫ s in 0..t, (‖toAmount _ (g s) - toAmount _ (g' s)‖ +
      2 * (‖u s - u' s‖ * ‖(p' s).snd‖)) =
      (∫ s in 0..t, (excess (g s - g' s) + ‖u s - u' s‖ * ‖(p' s).snd‖)) +
        ∫ s in 0..t, (excess (g' s - g s) + ‖u s - u' s‖ * ‖(p' s).snd‖) := by
    refine Eq.trans ?_ (intervalIntegral.integral_add
      ((intervalIntegrable_excess (g_square.sub g'_square) t_mem).add part)
      ((intervalIntegrable_excess (g'_square.sub g_square) t_mem).add part))
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce
    rw [← map_sub, norm_toAmount_eq, neg_sub]
    ring
  rw [sum, ← map_sub, ← map_sub, norm_toAmount_eq, norm_toAmount_eq, neg_sub, neg_sub]
  have above : excess ((p t).fst - (p' t).fst) ≤ _ := above
  have below : excess ((p' t).fst - (p t).fst) ≤ _ := below
  change _ ≤ excess (p 0 - p' 0).fst + excess (p' 0 - p 0).fst + _
  linarith

/-! ### In the square mean -/

/-- **What two signals differ by feeds itself no faster than exponentially.** The rates at which the
signals are made, and their flows, may differ by a multiple `K` of what the signals differ by, and
by `c`. One constant does for all flows, all rates, and all times up to `T₀`. -/
theorem exists_sq_norm_sub_le (D_pos : 0 < D) {K T₀ : ℝ} (T₀_nonneg : 0 ≤ T₀) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {level : ℝ → σ → ℝ} {u u' : ℝ → device.Flow}
      {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume} {T M c : ℝ},
      T ∈ Icc 0 T₀ → device.IsCarried level D 0 u T p g → device.IsCarried level D 0 u' T p' g' →
      MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)) →
      MemLp u' 2 (MeasureTheory.volume.restrict (Icc 0 T)) →
      MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)) →
      MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T)) → 0 ≤ M →
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p' t).fst x| ≤ M) →
      (∀ t ∈ Icc 0 T, ‖g t - g' t‖ + M * (‖device.stir‖ * ‖u t - u' t‖) ≤
        c + K * ‖(p t).fst - (p' t).fst‖) →
        ∀ t ∈ Icc 0 T, ‖(p t).fst - (p' t).fst‖ ^ 2 + D * ∫ s in 0..t, ‖p s - p' s‖ ^ 2 ≤
          A * (‖(p 0).fst - (p' 0).fst‖ ^ 2 + c ^ 2) := by
  let E := Real.exp (2 * D * T₀)
  let b := 2 * K ^ 2 / D * E
  let a := (1 + 2 * T₀ / D) * E
  have a_nonneg : 0 ≤ a := by positivity
  have b_nonneg : 0 ≤ b := by positivity
  let grown := Real.exp (b * T₀)
  refine ⟨a * (1 + b * (T₀ * grown)), by positivity, ?_⟩
  intro level u u' p p' g g' T M c T_mem signal signal' u_square u'_square g_square g'_square
    M_nonneg p'_le rate t t_mem
  let X (t : ℝ) : ℝ := ‖(p t).fst - (p' t).fst‖ ^ 2
  let start := X 0 + c ^ 2
  have start_nonneg : 0 ≤ start := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have X_continuous : ContinuousOn X (Icc 0 T) :=
    ((signal.continuousOn.sub signal'.continuousOn).norm).pow 2
  have X_integrable {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      IntervalIntegrable X MeasureTheory.volume 0 t :=
    (X_continuous.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  have energy (t : ℝ) (t_mem : t ∈ Icc 0 T) :
      X t + D * ∫ s in 0..t, ‖p s - p' s‖ ^ 2 ≤ a * start + b * ∫ s in 0..t, X s := by
    have less : MeasureTheory.volume.restrict (Icc 0 t) ≤
        MeasureTheory.volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
    have inside {s : ℝ} (s_mem : s ∈ Icc 0 t) : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
    have near := (signal.mono t_mem).sq_norm_sub_le (signal'.mono t_mem) D_pos le_rfl
      (u_square.mono_measure less) (u'_square.mono_measure less) (g_square.mono_measure less)
      (g'_square.mono_measure less) M_nonneg (fun s s_mem => p'_le s (inside s_mem)) t
      ⟨t_mem.1, le_rfl⟩
    have added : ∫ s in Icc 0 t, (‖g s - g' s‖ + M * (‖device.stir‖ * ‖u s - u' s‖)) ^ 2 ≤
        2 * c ^ 2 * T₀ + 2 * K ^ 2 * ∫ s in 0..t, X s := by
      have each (s : ℝ) (s_mem : s ∈ Icc 0 t) :
          (‖g s - g' s‖ + M * (‖device.stir‖ * ‖u s - u' s‖)) ^ 2 ≤
            2 * c ^ 2 + 2 * K ^ 2 * X s := by
        refine (pow_le_pow_left₀ (by positivity) (rate s (inside s_mem)) 2).trans
          (add_sq_le.trans_eq ?_)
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
      exact t_mem.2.trans T_mem.2
    have X_total : 0 ≤ ∫ s in 0..t, X s :=
      intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _
    refine near.trans ?_
    calc (X 0 + (∫ s in Icc 0 t, (‖g s - g' s‖ + M * (‖device.stir‖ * ‖u s - u' s‖)) ^ 2) / D) *
          Real.exp (2 * D * t)
        ≤ (X 0 + (2 * c ^ 2 * T₀ + 2 * K ^ 2 * ∫ s in 0..t, X s) / D) * E := by
          have : 0 ≤ X 0 := sq_nonneg _
          simp only [E]
          gcongr
          exact t_mem.2.trans T_mem.2
      _ ≤ a * start + b * ∫ s in 0..t, X s := by
          have more : 0 ≤ (c ^ 2 + 2 * T₀ / D * X 0) * E := by
            have : 0 ≤ X 0 := sq_nonneg _
            positivity
          have same : a * start + b * (∫ s in 0..t, X s) -
              (X 0 + (2 * c ^ 2 * T₀ + 2 * K ^ 2 * ∫ s in 0..t, X s) / D) * E =
                (c ^ 2 + 2 * T₀ / D * X 0) * E := by
            simp only [a, b, start]
            ring
          linarith
  have X_le : ∀ s ∈ Icc 0 T, X s ≤ a * start * grown := fun s s_mem => by
    refine (le_mul_exp_of_le_integral b_nonneg (X_integrable ⟨T_mem.1, le_rfl⟩)
      (fun r r_mem => (le_add_of_nonneg_right (mul_nonneg D_pos.le
        (intervalIntegral.integral_nonneg r_mem.1 fun _ _ => sq_nonneg _))).trans
          (energy r r_mem)) s s_mem).trans ?_
    simp only [grown]
    gcongr
    exact s_mem.2.trans T_mem.2
  have total : ∫ s in 0..t, X s ≤ T₀ * (a * start * grown) := by
    refine (intervalIntegral.integral_mono_on t_mem.1 (X_integrable t_mem)
      intervalIntegrable_const fun s s_mem => X_le s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (t_mem.2.trans T_mem.2) (by positivity)
  refine (energy t t_mem).trans ((add_le_add_right (mul_le_mul_of_nonneg_left total b_nonneg)
    _).trans_eq ?_)
  simp only [start, X]
  ring

end MicroSimulator.Device

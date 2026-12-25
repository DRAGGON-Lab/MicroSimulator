module

public import MicroSimulator.Transport.Signals.Bounded /- isWeakLaw_sub_standing -/

/-!
# Signals in two flows

Where the cells of a colony change the flow, two colonies stand in two flows, and to compare them is
to compare signals that different flows carry. What the flows `u` and `u'` differ by moves the
second signal `c'` as well as what the signals differ by:

  `c u - c' u' = (c - c') u + c' (u - u')`.

The first part makes nothing, as in one flow. The second moves `c'` along `∇c'`, so in a moment it
changes amounts by at most `‖u - u'‖ ‖∇c'‖`, `IsCarried.norm_toAmount_sub_le_of_flows`. Only the
gradient of one of the two signals enters, and no bound on either. The ports may stand at other
levels as well. If these differ by no more than `m`, then so does, but for `m` times the volume,
what they bring in: `c - m` is no greater than `c'` in the ports.

In the square mean two such signals stay near as well, `IsCarried.sq_norm_sub_le`, and so do their
gradients over the time. There `M ‖u - u'‖` enters, where `M` is above one of the signals.
Diffusion takes up what the flows move apart.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {level level' : ℝ → σ → ℝ}
  {D : ℝ → Lp ℝ ⊤ device.volume} {v T α B : ℝ} {u u' : ℝ → device.Flow}
  {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume} {F : ℝ → Lp ℝ³ 2 device.volume}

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

section Amounts

variable [IsFiniteMeasure device.volume]

/-- What is made of a signal less a uniform concentration `a`: less than of the signal itself where
`a` is positive, and more where it is negative. -/
private abbrev madeLess (device : Device σ) [IsFiniteMeasure device.volume] (v a : ℝ) :
    Lp ℝ 2 device.volume :=
  (device.standing (0 + v * a)).fst + a • device.renewal

/-- Its sign is that of `a`. -/
private theorem madeLess_nonneg (v_nonneg : 0 ≤ v) (a : ℝ) :
    ∀ᵐ x ∂device.volume, (0 ≤ a → 0 ≤ madeLess device v a x) ∧
      (a ≤ 0 → madeLess device v a x ≤ 0) := by
  filter_upwards [coeFn_standing (device := device) (0 + v * a),
    Lp.coeFn_add (device.standing (0 + v * a)).fst (a • device.renewal),
    Lp.coeFn_smul a device.renewal, (Lp.coeFn_nonneg _).mpr (renewal_nonneg (device := device))]
    with x stands sum scaled fed
  rw [sum, Pi.add_apply, stands, scaled, Pi.smul_apply, smul_eq_mul, zero_add]
  exact ⟨fun above => add_nonneg (mul_nonneg v_nonneg above) (mul_nonneg above fed), fun below =>
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos v_nonneg below)
      (mul_nonpos_of_nonpos_of_nonneg below fed)⟩

/-- **Two signals that two flows carry are no farther apart in amount** than they were at the start,
what was made of them differently since, and twice what the flows differ by, times the gradient of
one of the signals, where their levels differ by at most `m`, and by twice that times the volume. -/
theorem IsCarried.norm_toAmount_sub_le_of_flows (bounded : Bornology.IsBounded device.Ω)
    (signal : device.IsCarried level D v u T p g) (signal' : device.IsCarried level' D v u' T p' g')
    (diffuses : device.Diffuses (Icc 0 T) D α B) (v_nonneg : 0 ≤ v)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) {m : ℝ} (m_nonneg : 0 ≤ m)
    (level_near : ∀ t ∈ Icc 0 T, ∀ i, |level t i - level' t i| ≤ m) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ‖toAmount _ (p t).fst - toAmount _ (p' t).fst‖ ≤
      ‖toAmount _ (p 0).fst - toAmount _ (p' 0).fst‖ +
        (∫ s in 0..t, (‖toAmount _ (g s) - toAmount _ (g' s)‖ +
          2 * (‖u s - u' s‖ * ‖(p' s).snd‖))) + 2 * (m * device.volume.real univ) := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have apart := (signal.supplies t t_mem).apart
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  obtain ⟨F', flux'⟩ := signal'.exists_isFlux u'_square
  obtain ⟨M, p'_le⟩ := signal'.bounded
  -- the first signal, less a uniform concentration
  have law (a : ℝ) := isWeakLaw_sub_standing (u := u) T_nonneg apart
    (signal.isWeakLaw T_nonneg diffuses flux g_square) (integrates_const T a) (memLp_const 0)
  have law' := signal'.isWeakLaw T_nonneg diffuses flux' g'_square
  have less_square (a : ℝ) : MemLp (fun s => p s - device.standing a) 2
      (MeasureTheory.volume.restrict (Icc 0 T)) := signal.square_integrable.sub (memLp_const _)
  have made_square (a : ℝ) : MemLp (fun s => g s - madeLess device v a) 2
      (MeasureTheory.volume.restrict (Icc 0 T)) := g_square.sub (memLp_const _)
  have less_mem (a : ℝ) : ∀ᵐ s, s ∈ Icc 0 T →
      p s - device.standing a ∈ device.solutes (level s - fun _ => a) :=
    signal.mem.mono fun s inside s_mem => Device.sub_mem (inside s_mem) (standing_mem bounded a)
  have less_moved (a : ℝ) {s : ℝ} (first : IsMoved (p s).fst (u s) (F s)) :
      IsMoved (p s - device.standing a).fst (u s) (F s - a • device.current (u s).1) :=
    first.sub (isMoved_standing a (u s))
  have diverted := intervalIntegrable_diverted T_nonneg u_square u'_square signal'.square_integrable
  have part := diverted.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]) :
    uIcc 0 t ⊆ uIcc 0 T)
  have above := excess_le_of_moved diffuses v_nonneg (isWeakLaw_sub (law m) law')
    ((less_square m).sub signal'.square_integrable) (by
      filter_upwards [less_mem m, signal'.mem] with s first second s_mem
      exact ⟨_, Device.sub_mem (first s_mem) (second s_mem), fun i => by
        change level s i - m - level' s i ≤ 0
        linarith [(_root_.abs_le.mp (level_near s s_mem i)).2]⟩)
    ((made_square m).sub g'_square) diverted (by
      filter_upwards [flux.eq, flux'.eq, less_mem m, signal'.mem]
        with s first second inside inside' s_mem β K K₀ cut mono le_one slope_le
      obtain ⟨H, between⟩ := exists_isMoved (p'_le s s_mem) (u s)
      have low (i : σ) : ((level s - (fun _ => m) - level' s : σ → ℝ) i) ≤ 0 := by
        change level s i - m - level' s i ≤ 0
        linarith [(_root_.abs_le.mp (level_near s s_mem i)).2]
      have both := Device.sub_mem (inside s_mem) (inside' s_mem)
      have kept := ((less_moved m (first s_mem)).sub between).inner_cut_le
        (q := p s - device.standing m - p' s) (signal.supplies s s_mem) cut mono slope_le low both
      have diverted := between.inner_diverted_le (inside' s_mem) (p'_le s s_mem)
        (e := ⟨_, cut.field_mem low both⟩) (abs_cut_le cut mono le_one _) apart (second s_mem)
      rw [← sub_add_sub_cancel (F s - m • device.current (u s).1) H (F' s), inner_add_left]
      linarith) t_mem
  have below := excess_le_of_moved diffuses v_nonneg (isWeakLaw_sub law' (law (-m)))
    (signal'.square_integrable.sub (less_square (-m))) (by
      filter_upwards [less_mem (-m), signal'.mem] with s first second s_mem
      exact ⟨_, Device.sub_mem (second s_mem) (first s_mem), fun i => by
        change level' s i - (level s i - -m) ≤ 0
        linarith [(_root_.abs_le.mp (level_near s s_mem i)).1]⟩)
    (g'_square.sub (made_square (-m))) diverted (by
      filter_upwards [flux.eq, flux'.eq, less_mem (-m), signal'.mem]
        with s first second inside inside' s_mem β K K₀ cut mono le_one slope_le
      obtain ⟨H, between⟩ := exists_isMoved (p'_le s s_mem) (u s)
      have low (i : σ) : ((level' s - (level s - fun _ => -m) : σ → ℝ) i) ≤ 0 := by
        change level' s i - (level s i - -m) ≤ 0
        linarith [(_root_.abs_le.mp (level_near s s_mem i)).1]
      have both := Device.sub_mem (inside' s_mem) (inside s_mem)
      have kept := (between.sub (less_moved (-m) (first s_mem))).inner_cut_le
        (q := p' s - (p s - device.standing (-m))) (signal.supplies s s_mem) cut mono slope_le low
          both
      have diverted := (second s_mem).inner_diverted_le (inside' s_mem) (p'_le s s_mem)
        (e := ⟨_, cut.field_mem low both⟩) (abs_cut_le cut mono le_one _) apart between
      rw [← sub_add_sub_cancel (F' s) H (F s - -m • device.current (u s).1), inner_add_left,
        norm_sub_rev (u s)]
      linarith) t_mem
  -- what the uniform concentration adds
  have made_above : ∫ s in 0..t, (excess (g s - madeLess device v m - g' s) +
      ‖u s - u' s‖ * ‖(p' s).snd‖) ≤
        ∫ s in 0..t, (excess (g s - g' s) + ‖u s - u' s‖ * ‖(p' s).snd‖) := by
    refine intervalIntegral.integral_mono_on t_mem.1
      ((intervalIntegrable_excess ((made_square m).sub g'_square) t_mem).add part)
      ((intervalIntegrable_excess (g_square.sub g'_square) t_mem).add part) fun s _ =>
        add_le_add_left (excess_mono ((Lp.coeFn_le _ _).mp ?_)) _
    filter_upwards [madeLess_nonneg v_nonneg m, Lp.coeFn_sub (g s - madeLess device v m) (g' s),
      Lp.coeFn_sub (g s) (madeLess device v m), Lp.coeFn_sub (g s) (g' s)] with x sign one two three
    rw [one, Pi.sub_apply, two, Pi.sub_apply, three, Pi.sub_apply]
    linarith [sign.1 m_nonneg]
  have made_below : ∫ s in 0..t, (excess (g' s - (g s - madeLess device v (-m))) +
      ‖u s - u' s‖ * ‖(p' s).snd‖) ≤
        ∫ s in 0..t, (excess (g' s - g s) + ‖u s - u' s‖ * ‖(p' s).snd‖) := by
    refine intervalIntegral.integral_mono_on t_mem.1
      ((intervalIntegrable_excess (g'_square.sub (made_square (-m))) t_mem).add part)
      ((intervalIntegrable_excess (g'_square.sub g_square) t_mem).add part) fun s _ =>
        add_le_add_left (excess_mono ((Lp.coeFn_le _ _).mp ?_)) _
    filter_upwards [madeLess_nonneg v_nonneg (-m),
      Lp.coeFn_sub (g' s) (g s - madeLess device v (-m)),
      Lp.coeFn_sub (g s) (madeLess device v (-m)), Lp.coeFn_sub (g' s) (g s)]
      with x sign one two three
    rw [one, Pi.sub_apply, two, Pi.sub_apply, three, Pi.sub_apply]
    linarith [sign.2 (neg_nonpos.mpr m_nonneg)]
  have last_above : excess ((p t).fst - (p' t).fst) ≤
      excess (p t - device.standing m - p' t).fst + m * device.volume.real univ := by
    refine excess_le_add m_nonneg ?_
    filter_upwards [coeFn_standing (device := device) m, Lp.coeFn_sub (p t).fst (p' t).fst,
      Lp.coeFn_sub (p t - device.standing m).fst (p' t).fst,
      Lp.coeFn_sub (p t).fst (device.standing m).fst] with x stands one two three
    have two : (p t - device.standing m - p' t).fst x = _ - _ := two
    have three : (p t - device.standing m).fst x = _ - _ := three
    rw [one, two, three, stands, Pi.sub_apply]
    linarith
  have last_below : excess ((p' t).fst - (p t).fst) ≤
      excess (p' t - (p t - device.standing (-m))).fst + m * device.volume.real univ := by
    refine excess_le_add m_nonneg ?_
    filter_upwards [coeFn_standing (device := device) (-m), Lp.coeFn_sub (p' t).fst (p t).fst,
      Lp.coeFn_sub (p' t).fst (p t - device.standing (-m)).fst,
      Lp.coeFn_sub (p t).fst (device.standing (-m)).fst] with x stands one two three
    have two : (p' t - (p t - device.standing (-m))).fst x = _ - _ := two
    have three : (p t - device.standing (-m)).fst x = _ - _ := three
    rw [one, two, three, stands, Pi.sub_apply]
    linarith
  have first_above : excess (p 0 - device.standing m - p' 0).fst ≤
      excess ((p 0).fst - (p' 0).fst) := by
    refine excess_mono ((Lp.coeFn_le _ _).mp ?_)
    filter_upwards [coeFn_standing (device := device) m, Lp.coeFn_sub (p 0).fst (p' 0).fst,
      Lp.coeFn_sub (p 0 - device.standing m).fst (p' 0).fst,
      Lp.coeFn_sub (p 0).fst (device.standing m).fst] with x stands one two three
    have two : (p 0 - device.standing m - p' 0).fst x = _ - _ := two
    have three : (p 0 - device.standing m).fst x = _ - _ := three
    rw [one, two, three, stands, Pi.sub_apply]
    linarith
  have first_below : excess (p' 0 - (p 0 - device.standing (-m))).fst ≤
      excess ((p' 0).fst - (p 0).fst) := by
    refine excess_mono ((Lp.coeFn_le _ _).mp ?_)
    filter_upwards [coeFn_standing (device := device) (-m), Lp.coeFn_sub (p' 0).fst (p 0).fst,
      Lp.coeFn_sub (p' 0).fst (p 0 - device.standing (-m)).fst,
      Lp.coeFn_sub (p 0).fst (device.standing (-m)).fst] with x stands one two three
    have two : (p' 0 - (p 0 - device.standing (-m))).fst x = _ - _ := two
    have three : (p 0 - device.standing (-m)).fst x = _ - _ := three
    rw [one, two, three, stands, Pi.sub_apply]
    linarith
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
  have above := last_above.trans
    (add_le_add_left (above.trans (add_le_add first_above made_above)) _)
  have below := last_below.trans
    (add_le_add_left (below.trans (add_le_add first_below made_below)) _)
  rw [sum, ← map_sub, ← map_sub, norm_toAmount_eq, norm_toAmount_eq, neg_sub, neg_sub]
  linarith

end Amounts

/-! ### In the square mean -/

/-- **What two signals differ by feeds itself no faster than exponentially.** The rates at which the
signals are made, and their flows, may differ by a multiple `K` of what the signals differ by, and
by `c`. Their diffusivities may differ as well, by what makes no more than `e` of the gradient of
the second. One constant does for all flows, all rates, all diffusivities of at least `α`, and all
times up to `T₀`. -/
theorem exists_sq_norm_sub_le (α_pos : 0 < α) {K T₀ : ℝ} (T₀_nonneg : 0 ≤ T₀) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {level : ℝ → σ → ℝ} {u u' : ℝ → device.Flow}
      {D D' : ℝ → Lp ℝ ⊤ device.volume} {p p' : ℝ → device.SoluteField}
      {g g' : ℝ → Lp ℝ 2 device.volume} {T M c e B α' B' : ℝ}, T ∈ Icc 0 T₀ →
      device.Diffuses (Icc 0 T) D α B → device.Diffuses (Icc 0 T) D' α' B' →
      device.IsCarried level D 0 u T p g → device.IsCarried level D' 0 u' T p' g' →
      MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)) →
      MemLp u' 2 (MeasureTheory.volume.restrict (Icc 0 T)) →
      MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)) →
      MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T)) → 0 ≤ M →
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p' t).fst x| ≤ M) →
      (∀ t ∈ Icc 0 T, ‖g t - g' t‖ + M * (‖device.stir‖ * ‖u t - u' t‖) ≤
        c + K * ‖(p t).fst - (p' t).fst‖) →
      ∫ s in Icc 0 T, (‖D s - D' s‖ * ‖(p' s).snd‖) ^ 2 ≤ e →
        ∀ t ∈ Icc 0 T, ‖(p t).fst - (p' t).fst‖ ^ 2 + α * ∫ s in 0..t, ‖p s - p' s‖ ^ 2 ≤
          A * (‖(p 0).fst - (p' 0).fst‖ ^ 2 + c ^ 2 + e) := by
  let E := Real.exp (2 * α * T₀)
  let b := 4 * K ^ 2 / α * E
  let a := (1 + (4 * T₀ + 2) / α) * E
  have a_nonneg : 0 ≤ a := by positivity
  have b_nonneg : 0 ≤ b := by positivity
  let grown := Real.exp (b * T₀)
  refine ⟨a * (1 + b * (T₀ * grown)), by positivity, ?_⟩
  intro level u u' D D' p p' g g' T M c e B α' B' T_mem diffuses diffuses' signal signal'
    u_square u'_square g_square g'_square M_nonneg p'_le rate uneven_le t t_mem
  let X (t : ℝ) : ℝ := ‖(p t).fst - (p' t).fst‖ ^ 2
  let start := X 0 + c ^ 2 + e
  have e_nonneg : 0 ≤ e := (integral_nonneg fun _ => sq_nonneg _).trans uneven_le
  have start_nonneg : 0 ≤ start := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) e_nonneg
  have uneven := (diffuses.memLp_uneven diffuses' signal'.square_integrable).integrable_sq
  have X_continuous : ContinuousOn X (Icc 0 T) :=
    ((signal.continuousOn.sub signal'.continuousOn).norm).pow 2
  have X_integrable {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      IntervalIntegrable X MeasureTheory.volume 0 t :=
    (X_continuous.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  have energy (t : ℝ) (t_mem : t ∈ Icc 0 T) :
      X t + α * ∫ s in 0..t, ‖p s - p' s‖ ^ 2 ≤ a * start + b * ∫ s in 0..t, X s := by
    have less : MeasureTheory.volume.restrict (Icc 0 t) ≤
        MeasureTheory.volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
    have inside {s : ℝ} (s_mem : s ∈ Icc 0 t) : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
    have near := (signal.mono t_mem).sq_norm_sub_le (signal'.mono t_mem)
      (diffuses.mono (Icc_subset_Icc_right t_mem.2))
      (diffuses'.mono (Icc_subset_Icc_right t_mem.2)) le_rfl
      (u_square.mono_measure less) (u'_square.mono_measure less) (g_square.mono_measure less)
      (g'_square.mono_measure less) M_nonneg (fun s s_mem => p'_le s (inside s_mem)) t
      ⟨t_mem.1, le_rfl⟩
    have added : ∫ s in Icc 0 t, (‖g s - g' s‖ + M * (‖device.stir‖ * ‖u s - u' s‖) +
        ‖D s - D' s‖ * ‖(p' s).snd‖) ^ 2 ≤
          4 * c ^ 2 * T₀ + 4 * K ^ 2 * (∫ s in 0..t, X s) + 2 * e := by
      have each (s : ℝ) (s_mem : s ∈ Icc 0 t) :
          (‖g s - g' s‖ + M * (‖device.stir‖ * ‖u s - u' s‖) + ‖D s - D' s‖ * ‖(p' s).snd‖) ^ 2 ≤
            4 * c ^ 2 + 4 * K ^ 2 * X s + 2 * (‖D s - D' s‖ * ‖(p' s).snd‖) ^ 2 := by
        have first := (pow_le_pow_left₀ (by positivity) (rate s (inside s_mem)) 2).trans add_sq_le
        refine add_sq_le.trans ?_
        simp only [X]
        linarith [mul_pow K ‖(p s).fst - (p' s).fst‖ 2]
      have left : IntegrableOn (fun s => 4 * c ^ 2 + 4 * K ^ 2 * X s) (Icc 0 t) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1).mp
          (intervalIntegrable_const.add ((X_integrable t_mem).const_mul _))
      have right : IntegrableOn (fun s => 2 * (‖D s - D' s‖ * ‖(p' s).snd‖) ^ 2) (Icc 0 t) :=
        (uneven.const_mul 2).mono_measure less
      have part : ∫ s in Icc 0 t, (‖D s - D' s‖ * ‖(p' s).snd‖) ^ 2 ≤ e :=
        (integral_mono_measure less (.of_forall fun _ => sq_nonneg _) uneven).trans uneven_le
      refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (left.add right)
        ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall each))).trans ?_
      refine (integral_add left right).trans_le (add_le_add ?_ ?_)
      · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t_mem.1,
          intervalIntegral.integral_add intervalIntegrable_const
            ((X_integrable t_mem).const_mul _), intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul, mul_comm t]
        gcongr
        exact t_mem.2.trans T_mem.2
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left part zero_le_two
    have X_total : 0 ≤ ∫ s in 0..t, X s :=
      intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _
    refine near.trans ?_
    calc (X 0 + (∫ s in Icc 0 t, (‖g s - g' s‖ + M * (‖device.stir‖ * ‖u s - u' s‖) +
          ‖D s - D' s‖ * ‖(p' s).snd‖) ^ 2) / α) * Real.exp (2 * α * t)
        ≤ (X 0 + (4 * c ^ 2 * T₀ + 4 * K ^ 2 * (∫ s in 0..t, X s) + 2 * e) / α) * E := by
          have : 0 ≤ X 0 := sq_nonneg _
          simp only [E]
          gcongr
          exact t_mem.2.trans T_mem.2
      _ ≤ a * start + b * ∫ s in 0..t, X s := by
          have more : 0 ≤ (c ^ 2 + e + 2 / α * c ^ 2 + 4 * T₀ / α * e +
              (4 * T₀ + 2) / α * X 0) * E := by
            have : 0 ≤ X 0 := sq_nonneg _
            positivity
          have same : a * start + b * (∫ s in 0..t, X s) -
              (X 0 + (4 * c ^ 2 * T₀ + 4 * K ^ 2 * (∫ s in 0..t, X s) + 2 * e) / α) * E =
                (c ^ 2 + e + 2 / α * c ^ 2 + 4 * T₀ / α * e + (4 * T₀ + 2) / α * X 0) * E := by
            simp only [a, b, start]
            ring
          linarith
  have X_le : ∀ s ∈ Icc 0 T, X s ≤ a * start * grown := fun s s_mem => by
    refine (le_mul_exp_of_le_integral b_nonneg (X_integrable ⟨T_mem.1, le_rfl⟩)
      (fun r r_mem => (le_add_of_nonneg_right (mul_nonneg α_pos.le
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

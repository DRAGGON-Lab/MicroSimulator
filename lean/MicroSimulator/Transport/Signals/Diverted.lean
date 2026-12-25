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

/-- **What a flux moves along a cut of a field** `q` that is zero in the ports, where the flux is
that of `q` in one flow and of a bounded concentration `c` in another: at most what the second flow
is, times the gradient of `c`. -/
theorem inner_cut_le {β : ℝ → ℝ} {K K₀ M : ℝ} (cut : IsCut β K) (mono : Monotone β)
    (le_one : ∀ y, β y ≤ 1) (slope_le : ∀ y, |y * deriv β y| ≤ K₀) {q c : device.SoluteField}
    (q_mem : q ∈ device.solutes 0) {now : σ → ℝ} (c_mem : c ∈ device.solutes now)
    (c_le : ∀ᵐ x ∂device.volume, |c.fst x| ≤ M) {a d : device.Flow} {F : Lp ℝ³ 2 device.volume}
    (flux : F =ᵐ[device.volume] fun x => q.fst x • a.1 x + c.fst x • d.1 x) :
    ⟪F, (cut.field q).snd⟫ ≤ ‖d‖ * ‖c.snd‖ := by
  let e : device.differences := ⟨cut.field q, cut.field_mem (fun _ => le_rfl) q_mem⟩
  have e_le : ∀ᵐ x ∂device.volume, |e.1.fst x| ≤ 1 := by
    filter_upwards [cut.lipschitz.coeFn_compLp (cut.zero 0 le_rfl) q.fst] with x value
    refine (congrArg abs value).trans_le ?_
    exact (abs_of_nonneg (cut.nonneg_apply mono _)).trans_le (le_one _)
  have limited {f : Lp ℝ 2 device.volume} {A : ℝ} (f_le : ∀ᵐ x ∂device.volume, |f x| ≤ A) :
      MemLp (fun x => f x • d.1 x) 2 device.volume := by
    refine (Lp.memLp d.1).of_le_mul (c := A) ((Lp.aestronglyMeasurable f).smul
      (Lp.aestronglyMeasurable d.1)) ?_
    filter_upwards [f_le] with x le
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
  let E := (limited c_le).toLp
  let G := (limited e_le).toLp
  have still : ⟪F - E, (cut.field q).snd⟫ = 0 := by
    refine Flow.inner_flux_cut a cut slope_le (fun _ => le_rfl) q_mem ?_
    filter_upwards [flux, (limited c_le).coeFn_toLp, Lp.coeFn_sub F E] with x whole part difference
    rw [difference, Pi.sub_apply, whole, part, add_sub_cancel_right]
  have back := Flow.inner_flux_add d c_mem e c_le e_le (limited c_le).coeFn_toLp
    (limited e_le).coeFn_toLp
  have G_le : ‖G‖ ≤ ‖d‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(limited e_le).coeFn_toLp, e_le] with x same le
    rw [same, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) le
  rw [inner_sub_left, sub_eq_zero] at still
  have value : ⟪F, (cut.field q).snd⟫ = -⟪G, c.snd⟫ := still.trans (eq_neg_of_add_eq_zero_left back)
  rw [value]
  exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right G_le (norm_nonneg _)))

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
      refine inner_cut_le cut mono le_one slope_le (a := u s) (d := u s - u' s) (inside s_mem)
        (inside' s_mem) (p'_le s s_mem) ?_
      filter_upwards [first s_mem, second s_mem, Lp.coeFn_sub (F s) (F' s),
        Lp.coeFn_sub (p s).fst (p' s).fst, Lp.coeFn_sub (u s).1 (u' s).1]
        with x one two three four five
      have four : (p s - p' s).fst x = (p s).fst x - (p' s).fst x := four
      have five : (u s - u' s).1 x = (u s).1 x - (u' s).1 x := five
      rw [three, Pi.sub_apply, one, two, four, five]
      module) t_mem
  have below := excess_le_of_moved D_nonneg v_nonneg (isWeakLaw_sub law' law)
    (signal'.square_integrable.sub signal.square_integrable) (zero_in (signal'.sub_mem signal))
    (g'_square.sub g_square) diverted (by
      filter_upwards [flux.eq, flux'.eq, signal'.sub_mem signal, signal'.mem]
        with s first second inside inside' s_mem β K K₀ cut mono le_one slope_le
      rw [norm_sub_rev]
      refine inner_cut_le cut mono le_one slope_le (a := u s) (d := u' s - u s) (inside s_mem)
        (inside' s_mem) (p'_le s s_mem) ?_
      filter_upwards [first s_mem, second s_mem, Lp.coeFn_sub (F' s) (F s),
        Lp.coeFn_sub (p' s).fst (p s).fst, Lp.coeFn_sub (u' s).1 (u s).1]
        with x one two three four five
      have four : (p' s - p s).fst x = (p' s).fst x - (p s).fst x := four
      have five : (u' s - u s).1 x = (u' s).1 x - (u s).1 x := five
      rw [three, Pi.sub_apply, one, two, four, five]
      module) t_mem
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

/-- **Near flows carry signals to near places.** Two signals that two flows carry differ in the
square mean by at most what they differ by at the start, what is made of them differently, and `M`
times what the flows differ by, where `M` is above one of the signals. So do their gradients, over
the time. -/
theorem IsCarried.sq_norm_sub_le {u' : ℝ → device.Flow}
    (signal : device.IsCarried level D v u T p g) (signal' : device.IsCarried level D v u' T p' g')
    (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) {M : ℝ} (M_nonneg : 0 ≤ M)
    (p'_le : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p' t).fst x| ≤ M) :
    ∀ t ∈ Icc 0 T, ‖(p t).fst - (p' t).fst‖ ^ 2 + D * ∫ s in 0..t, ‖p s - p' s‖ ^ 2 ≤
      (‖(p 0).fst - (p' 0).fst‖ ^ 2 + (∫ s in Icc 0 T, (‖g s - g' s‖ + M * ‖u s - u' s‖) ^ 2) / D) *
        Real.exp (2 * D * t) := by
  intro t t_mem
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  obtain ⟨F', flux'⟩ := signal'.exists_isFlux u'_square
  -- what the difference of the flows carries of the second signal
  obtain ⟨E, more, E_le⟩ := Device.exists_isFlux signal'.square_integrable (.of_forall p'_le)
    (u_square.sub u'_square)
  obtain ⟨N, le⟩ := signal.bounded
  obtain ⟨w, w_square, w_eq⟩ := exists_differences
    (signal.square_integrable.sub signal'.square_integrable) (signal.sub_mem signal')
  have law := isWeakLaw_differences T_nonneg (isWeakLaw_sub
    (signal.isWeakLaw T_nonneg flux g_square) (signal'.isWeakLaw T_nonneg flux' g'_square)) w_eq
  have bound := (isWeakForm_spread D_pos v_nonneg T).norm_sq_le law w_square (by
    filter_upwards [w_eq] with s s_eq s_mem
    exact congrArg WithLp.fst (s_eq s_mem)) (b := fun s => ‖g s - g' s‖ + M * ‖u s - u' s‖)
    ((g_square.sub g'_square).norm.add ((u_square.sub u'_square).norm.const_mul M)) ?_ t t_mem
  · refine le_of_eq_of_le (congrArg (_ + D * ·) (intervalIntegral.integral_congr_ae ?_)) bound
    filter_upwards [w_eq] with s s_eq s_mem
    rw [uIoc_of_le t_mem.1] at s_mem
    have same : (w s).1 = p s - p' s := s_eq ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩
    rw [← same]
    rfl
  filter_upwards [w_eq, flux.eq, flux'.eq, more.eq] with s s_eq s_flux s_flux' s_more s_mem
  -- the first flow does nothing to what the signals differ by
  have still : ⟪F s - F' s - E s, (w s).1.snd⟫ = 0 := by
    refine Flow.inner_flux (u s) (M := N + M) ?_ ?_
    · rw [s_eq s_mem]
      filter_upwards [le s s_mem, p'_le s s_mem, Lp.coeFn_sub (p s).fst (p' s).fst]
        with x first second difference
      have difference : (p s - p' s).fst x = (p s).fst x - (p' s).fst x := difference
      refine (congrArg abs difference).trans_le ?_
      exact (abs_sub _ _).trans (add_le_add first second)
    · rw [s_eq s_mem]
      filter_upwards [s_flux s_mem, s_flux' s_mem, s_more s_mem, Lp.coeFn_sub (F s) (F' s),
        Lp.coeFn_sub (F s - F' s) (E s), Lp.coeFn_sub (p s).fst (p' s).fst,
        Lp.coeFn_sub (u s).1 (u' s).1] with x one two three four five six seven
      have six : ((p - p') s).fst x = (p s).fst x - (p' s).fst x := six
      have seven : ((u - u') s).1 x = (u s).1 x - (u' s).1 x := seven
      rw [five, Pi.sub_apply, four, Pi.sub_apply, one, two, three, six, seven, smul_sub, sub_smul]
      abel
  have value : ⟪F s - F' s, (w s).1.snd⟫ = ⟪E s, (w s).1.snd⟫ := by
    rwa [inner_sub_left, sub_eq_zero] at still
  change ⟪g s - g' s, (w s).1.fst⟫ + ⟪F s - F' s, (w s).1.snd⟫ ≤ _
  rw [value, add_mul]
  have E_le : ‖E s‖ ≤ M * ‖u s - u' s‖ := (E_le s).trans_eq (by rw [abs_of_nonneg M_nonneg]; rfl)
  exact add_le_add
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (WithLp.norm_fst_le _ (w s).1) (norm_nonneg _)))
    ((real_inner_le_norm _ _).trans (mul_le_mul E_le
      (WithLp.norm_snd_le _ (w s).1) (norm_nonneg _) (by positivity)))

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
      (∀ t ∈ Icc 0 T, ‖g t - g' t‖ + M * ‖u t - u' t‖ ≤ c + K * ‖(p t).fst - (p' t).fst‖) →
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
    have added : ∫ s in Icc 0 t, (‖g s - g' s‖ + M * ‖u s - u' s‖) ^ 2 ≤
        2 * c ^ 2 * T₀ + 2 * K ^ 2 * ∫ s in 0..t, X s := by
      have each (s : ℝ) (s_mem : s ∈ Icc 0 t) :
          (‖g s - g' s‖ + M * ‖u s - u' s‖) ^ 2 ≤ 2 * c ^ 2 + 2 * K ^ 2 * X s := by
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
    calc (X 0 + (∫ s in Icc 0 t, (‖g s - g' s‖ + M * ‖u s - u' s‖) ^ 2) / D) *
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

module

public import Mathlib.Analysis.InnerProductSpace.Basic /- inner products -/
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous /- shifts of functions -/
public import Mathlib.MeasureTheory.Function.Holder /- lpPairing -/
public import Mathlib.Analysis.Convolution /- convolution_integrand -/
public import Mathlib.MeasureTheory.Integral.Prod /- integrals in either order -/
public import MicroSimulator.Foundations.Integrates /- Integrates -/

/-!
# Laws that hold weakly

A concentration in a flow has no time derivative at a point. What changes at a rate is its integral
against each test field. `IsWeakLaw` states such a law without saying what the fields are: `H` holds
the states, `V` the test fields, which have a gradient, `j` forgets the gradient, and for each `φ`
in `V`

  `d/dt ⟪c(t), j φ⟫ = ℓ(t) φ`.

The state is continuous in time, and the rate `ℓ` is square-integrable over the time.

One inequality carries what follows from such a law. Let `Φ` be a convex function of the state whose
slope at `c(t)` is, at almost every time, a test field `w(t)`. Then

  `Φ(c(b)) - Φ(c(a)) ≤ ∫ ℓ(t) w(t) dt`   over the times from `a` to `b`.

With half the square of the norm for `Φ` this is the balance of energy, from which a state is the
only one that its start allows. Other functions `Φ` show that a concentration does not become
negative and that no amount of it appears from nowhere.

The proof takes no derivative of the state. At a time `r` at which the slope is a test field,
convexity bounds the change of `Φ` since the time `r - h` by the slope at `r` times the change of
the state, and the law says what that is. The integral of this over `r`, divided by `h`, has the two
sides of the inequality as its limits as `h` goes to zero, because a square-integrable rate is near
itself a moment earlier.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- **Laws that hold weakly**, over the times from zero to `T`. -/
structure IsWeakLaw (j : V →L[ℝ] H) (T : ℝ) (c : ℝ → H) (ℓ : ℝ → V →L[ℝ] ℝ) :
    Prop where
  /-- the state is continuous in time -/
  continuousOn : ContinuousOn c (Icc 0 T)
  /-- the rate is square-integrable in time -/
  rate_square : MemLp ℓ 2 (volume.restrict (Icc 0 T))
  /-- the law, for each test field -/
  weak : ∀ φ, Integrates T (fun t => ⟪c t, j φ⟫) fun t => ℓ t φ

/-! ### A rate a moment earlier -/

/-- **A square-integrable rate is near itself a moment earlier**: what it makes of `w`, taken a time
`s` earlier, varies continuously with `s`. -/
theorem continuous_integral_shift {ℓ : ℝ → V →L[ℝ] ℝ} {w : ℝ → V}
    (ℓ_square : MemLp ℓ 2 volume) (w_square : MemLp w 2 volume) :
    Continuous fun s : ℝ => ∫ t, ℓ (t - s) (w t) := by
  let pairing := (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).lpPairing (volume : Measure ℝ)
    2 2
  have finite : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have continuous : Continuous fun s : ℝ =>
      pairing (DomAddAct.mk (-s) +ᵥ ℓ_square.toLp) w_square.toLp := by
    have shifts : Continuous fun s : ℝ => DomAddAct.mk (-s) +ᵥ ℓ_square.toLp :=
      (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
    exact (pairing.flip w_square.toLp).continuous.comp shifts
  refine continuous.congr fun s => ?_
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (ℓ_square.comp_measurePreserving
    (measurePreserving_vadd (-s) (volume : Measure ℝ))), w_square.coeFn_toLp] with t first second
  refine (congrArg₂ (fun (a : V →L[ℝ] ℝ) b => a b) first second).trans ?_
  change ℓ (-s + t) (w t) = _
  rw [neg_add_eq_sub]

/-- What a square-integrable rate, taken earlier, makes of a square-integrable state can be
integrated over the times and the delays. -/
theorem integrable_shifted {ℓ : ℝ → V →L[ℝ] ℝ} {w : ℝ → V}
    (ℓ_square : MemLp ℓ 2 volume) (w_square : MemLp w 2 volume) (h : ℝ) :
    Integrable (fun p : ℝ × ℝ => ℓ (p.1 - p.2) (w p.1))
      (volume.prod (volume.restrict (Ioc 0 h))) := by
  have w_part : Integrable (fun p : ℝ × ℝ => ‖w p.1‖ ^ 2)
      (volume.prod (volume.restrict (Ioc 0 h))) :=
    (w_square.integrable_norm_pow two_ne_zero).comp_fst (volume.restrict (Ioc 0 h))
  have ℓ_part : Integrable (fun p : ℝ × ℝ => ‖ℓ (p.1 - p.2)‖ ^ 2)
      (volume.prod (volume.restrict (Ioc 0 h))) := by
    have one : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 h)) := integrable_const _
    have := one.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
      (ℓ_square.integrable_norm_pow two_ne_zero)
    simpa using this
  have measurable : AEStronglyMeasurable (fun p : ℝ × ℝ => ℓ (p.1 - p.2) (w p.1))
      (volume.prod (volume.restrict (Ioc 0 h))) := by
    refine isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (.prodMk ?_
      w_square.aestronglyMeasurable.comp_fst)
    exact ℓ_square.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume _)
  refine (ℓ_part.add w_part).mono' measurable (.of_forall fun p => ?_)
  refine ((ℓ (p.1 - p.2)).le_opNorm _).trans ?_
  change _ ≤ ‖ℓ (p.1 - p.2)‖ ^ 2 + ‖w p.1‖ ^ 2
  nlinarith [sq_nonneg (‖ℓ (p.1 - p.2)‖ - ‖w p.1‖), sq_nonneg ‖ℓ (p.1 - p.2)‖, sq_nonneg ‖w p.1‖]

/-! ### The inequality -/

namespace IsWeakLaw

variable {j : V →L[ℝ] H} {T : ℝ} {c : ℝ → H} {ℓ : ℝ → V →L[ℝ] ℝ}
  (law : IsWeakLaw j T c ℓ)
include law

/-- The state changes by the integral of its rate. -/
theorem inner_sub {s t : ℝ} (s_mem : s ∈ Icc 0 T) (t_mem : t ∈ Icc 0 T) (φ : V) :
    ⟪j φ, c t - c s⟫ = ∫ r in s..t, ℓ r φ := by
  have weak := law.weak φ
  rw [real_inner_comm, inner_sub_left, weak.eq t t_mem, weak.eq s s_mem, add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left (weak.integrable_of_mem t_mem)
    (weak.integrable_of_mem s_mem)

/-- **The change of a convex function** of the state over a time `h`, at a time at which its slope
is a test field. -/
theorem sub_le_integral {Φ : H → ℝ} {g : H → H} (convex : ∀ x y, Φ x - Φ y ≤ ⟪g x, x - y⟫)
    {w : V} {r h : ℝ} (r_mem : r ∈ Icc 0 T) (h_mem : h ∈ Icc 0 r) (slope : j w = g (c r)) :
    Φ (c r) - Φ (c (r - h)) ≤ ∫ s in 0..h, ℓ (r - s) w := by
  have before : r - h ∈ Icc 0 T := ⟨by linarith [h_mem.2], by linarith [h_mem.1, r_mem.2]⟩
  refine (convex _ _).trans_eq ?_
  rw [← slope, law.inner_sub before r_mem,
    intervalIntegral.integral_comp_sub_left (fun s => ℓ s w) r, sub_zero]

end IsWeakLaw

/-- **The change over a time `h`** of what is above is, integrated over the times from `a` to `b`,
at most what the rate makes of the slope, integrated over the delays. -/
theorem integral_change_le {L : ℝ → V →L[ℝ] ℝ} {w : ℝ → V} (L_square : MemLp L 2 volume)
    {a b h : ℝ} (a_le : a ≤ b) (h_nonneg : 0 ≤ h)
    (W_square : MemLp ((Ioc a b).indicator w) 2 volume) {E : ℝ → ℝ}
    (E_integrable : ∀ s t, IntervalIntegrable E volume s t)
    (le : ∀ᵐ r, r ∈ Ioc a b → E r - E (r - h) ≤ ∫ s in 0..h, L (r - s) (w r)) :
    ∫ r in a..b, (E r - E (r - h)) ≤ ∫ s in 0..h, ∫ t, L (t - s) ((Ioc a b).indicator w t) := by
  have integrable := integrable_shifted L_square W_square h
  rw [intervalIntegral.integral_of_le h_nonneg, ← integral_integral_swap integrable,
    intervalIntegral.integral_of_le a_le]
  have zero (r : ℝ) (out : r ∉ Ioc a b) :
      ∫ s in Ioc 0 h, L (r - s) ((Ioc a b).indicator w r) = 0 := by
    rw [indicator_of_notMem out]
    simp only [map_zero, integral_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  refine integral_mono_ae ?_ integrable.integral_prod_left.integrableOn ?_
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le a_le).mp ((E_integrable a b).sub ?_)
    simpa using (E_integrable (a - h) (b - h)).comp_sub_right h
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [le] with r r_le r_mem
    refine (r_le r_mem).trans_eq ?_
    rw [intervalIntegral.integral_of_le h_nonneg]
    simp only [indicator_of_mem r_mem]

/-- **What the changes over short times say in the limit**, at times at which the integral of `E`
has the derivative `E`. -/
theorem sub_le_of_integral_change_le {E Ψ : ℝ → ℝ}
    (E_integrable : ∀ s t, IntervalIntegrable E volume s t)
    (Ψ_continuous : Continuous Ψ) {a b : ℝ} (a_pos : 0 < a)
    (at_a : HasDerivAt (fun t => ∫ s in 0..t, E s) (E a) a)
    (at_b : HasDerivAt (fun t => ∫ s in 0..t, E s) (E b) b)
    (le : ∀ h ∈ Icc 0 a, ∫ r in a..b, (E r - E (r - h)) ≤ ∫ s in 0..h, Ψ s) :
    E b - E a ≤ Ψ 0 := by
  -- the difference of the two sides, and its derivative at zero
  let P (t : ℝ) : ℝ := ∫ s in 0..t, E s
  have Ψ_derivative : HasDerivAt (fun h => ∫ s in 0..h, Ψ s) (Ψ 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (Ψ_continuous.intervalIntegrable 0 0)
      (Ψ_continuous.stronglyMeasurableAtFilter _ _) Ψ_continuous.continuousAt
  have changes (h : ℝ) :
      ∫ r in a..b, (E r - E (r - h)) = P b - P a - (P (b - h) - P (a - h)) := by
    have earlier : IntervalIntegrable (fun r => E (r - h)) volume a b := by
      simpa using (E_integrable (a - h) (b - h)).comp_sub_right h
    rw [intervalIntegral.integral_sub (E_integrable a b) earlier,
      intervalIntegral.integral_comp_sub_right E h]
    rw [intervalIntegral.integral_interval_sub_left (E_integrable 0 _) (E_integrable 0 _),
      intervalIntegral.integral_interval_sub_left (E_integrable 0 _) (E_integrable 0 _)]
  have shifted {t : ℝ} (at_t : HasDerivAt P (E t) t) : HasDerivAt (fun h => P (t - h)) (-E t) 0 :=
    HasDerivAt.comp_const_sub t 0 (by rwa [sub_zero])
  let Q (h : ℝ) : ℝ := (∫ s in 0..h, Ψ s) - (P b - P a - (P (b - h) - P (a - h)))
  have Q_derivative : HasDerivAt Q (Ψ 0 - (0 - (-E b - -E a))) 0 :=
    Ψ_derivative.sub ((hasDerivAt_const _ _).sub ((shifted at_b).sub (shifted at_a)))
  have Q_zero : Q 0 = 0 := by simp [Q]
  have slopes := Q_derivative.tendsto_slope_zero_right
  have nonneg : 0 ≤ Ψ 0 - (0 - (-E b - -E a)) := by
    refine ge_of_tendsto slopes ?_
    filter_upwards [Ioc_mem_nhdsGT a_pos] with h h_mem
    have := le h ⟨h_mem.1.le, h_mem.2⟩
    rw [changes] at this
    rw [zero_add, Q_zero, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr h_mem.1.le) (sub_nonneg.mpr this)
  linarith

namespace IsWeakLaw

variable {j : V →L[ℝ] H} {T : ℝ} {c : ℝ → H} {ℓ : ℝ → V →L[ℝ] ℝ}
  (law : IsWeakLaw j T c ℓ)
include law

/-- **The inequality of a weak law**, from a time after its start. -/
private theorem le_integral_of_pos {Φ : H → ℝ} (Φ_continuous : Continuous Φ) {g : H → H}
    (convex : ∀ x y, Φ x - Φ y ≤ ⟪g x, x - y⟫) {w : ℝ → V}
    (w_square : MemLp w 2 (volume.restrict (Icc 0 T)))
    (slope : ∀ᵐ t, t ∈ Icc 0 T → j (w t) = g (c t)) {a b : ℝ} (a_pos : 0 < a)
    (a_le : a ≤ b) (b_le : b ≤ T) :
    Φ (c b) - Φ (c a) ≤ ∫ t in a..b, ℓ t (w t) := by
  have T_nonneg : 0 ≤ T := a_pos.le.trans (a_le.trans b_le)
  have inside : Ioc a b ⊆ Icc 0 T := fun t t_mem =>
    ⟨a_pos.le.trans t_mem.1.le, t_mem.2.trans b_le⟩
  let L : ℝ → V →L[ℝ] ℝ := (Icc 0 T).indicator ℓ
  have L_square : MemLp L 2 volume := by
    rw [memLp_indicator_iff_restrict (measurableSet_Icc.nullMeasurableSet)]
    exact law.rate_square
  have W_square : MemLp ((Ioc a b).indicator w) 2 volume := by
    rw [memLp_indicator_iff_restrict (measurableSet_Ioc.nullMeasurableSet)]
    exact w_square.mono_measure (Measure.restrict_mono_set _ inside)
  let E : ℝ → ℝ := IccExtend T_nonneg ((Icc 0 T).domRestrict fun t => Φ (c t))
  have E_continuous : Continuous E := (continuousOn_iff_continuous_domRestrict.mp
    (Φ_continuous.comp_continuousOn law.continuousOn)).Icc_extend'
  have E_eq (t) (t_mem : t ∈ Icc 0 T) : E t = Φ (c t) := IccExtend_of_mem _ _ t_mem
  have E_integrable (s t : ℝ) : IntervalIntegrable E volume s t :=
    E_continuous.intervalIntegrable s t
  have derivative (t : ℝ) : HasDerivAt (fun t => ∫ s in 0..t, E s) (E t) t :=
    intervalIntegral.integral_hasDerivAt_right (E_integrable 0 t)
      (E_continuous.stronglyMeasurableAtFilter _ _) E_continuous.continuousAt
  have limit := sub_le_of_integral_change_le E_integrable
    (continuous_integral_shift L_square W_square) a_pos (derivative a) (derivative b) fun h h_mem =>
      integral_change_le L_square a_le h_mem.1 W_square E_integrable (by
        filter_upwards [slope] with r r_slope r_mem
        have r_in := inside r_mem
        have h_le : h ∈ Icc 0 r := ⟨h_mem.1, h_mem.2.trans r_mem.1.le⟩
        rw [E_eq r r_in, E_eq (r - h) ⟨by linarith [h_le.2], by linarith [h_mem.1, r_in.2]⟩]
        refine (law.sub_le_integral convex r_in h_le (r_slope r_in)).trans_eq ?_
        refine intervalIntegral.integral_congr fun s s_mem => ?_
        rw [uIcc_of_le h_mem.1] at s_mem
        exact congrArg (fun a : V →L[ℝ] ℝ => a (w r)) (indicator_of_mem (s := Icc 0 T)
          ⟨by linarith [s_mem.2, h_le.2], by linarith [s_mem.1, r_in.2]⟩ ℓ).symm)
  rw [E_eq b ⟨a_pos.le.trans a_le, b_le⟩, E_eq a ⟨a_pos.le, a_le.trans b_le⟩] at limit
  refine limit.trans_eq ?_
  rw [intervalIntegral.integral_of_le a_le, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases t_mem : t ∈ Ioc a b
  · simp only [sub_zero, L, indicator_of_mem t_mem, indicator_of_mem (inside t_mem)]
  · simp only [indicator_of_notMem t_mem, map_zero]

/-- The rate of what the state changes by can be integrated. -/
theorem intervalIntegrable_rate {w : ℝ → V} (w_square : MemLp w 2 (volume.restrict (Icc 0 T)))
    (T_nonneg : 0 ≤ T) : IntervalIntegrable (fun t => ℓ t (w t)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg]
  refine ((law.rate_square.integrable_norm_pow two_ne_zero).add
    (w_square.integrable_norm_pow two_ne_zero)).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (law.rate_square.aestronglyMeasurable.prodMk w_square.aestronglyMeasurable))
      (.of_forall fun t => ((ℓ t).le_opNorm _).trans ?_)
  change _ ≤ ‖ℓ t‖ ^ 2 + ‖w t‖ ^ 2
  nlinarith [sq_nonneg (‖ℓ t‖ - ‖w t‖), sq_nonneg ‖ℓ t‖, sq_nonneg ‖w t‖]

/-- **The inequality of a weak law.** A convex function of the state rises by at most what the rate
makes of its slope. -/
theorem le_integral {Φ : H → ℝ} (Φ_continuous : Continuous Φ) {g : H → H}
    (convex : ∀ x y, Φ x - Φ y ≤ ⟪g x, x - y⟫) {w : ℝ → V}
    (w_square : MemLp w 2 (volume.restrict (Icc 0 T)))
    (slope : ∀ᵐ t, t ∈ Icc 0 T → j (w t) = g (c t)) {a b : ℝ} (a_nonneg : 0 ≤ a)
    (a_le : a ≤ b) (b_le : b ≤ T) :
    Φ (c b) - Φ (c a) ≤ ∫ t in a..b, ℓ t (w t) := by
  rcases a_nonneg.eq_or_lt with rfl | a_pos
  · rcases a_le.eq_or_lt with rfl | b_pos
    · simp
    have T_nonneg := a_le.trans b_le
    have integrable := law.intervalIntegrable_rate w_square T_nonneg
    have primitive := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := fun t => ℓ t (w t)) (a := 0) (b := b) (by
        rw [uIcc_of_le a_le]
        exact ((intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mp integrable).mono_set
          (Icc_subset_Icc_right b_le))
    rw [uIcc_of_le a_le] at primitive
    have state := (Φ_continuous.comp_continuousOn law.continuousOn).mono (Icc_subset_Icc_right b_le)
    have closure_eq : closure (Ioo 0 b) = Icc 0 b := closure_Ioo b_pos.ne
    refine ContinuousWithinAt.closure_le (s := Ioo 0 b) (f := fun a => Φ (c b) - Φ (c a))
      (g := fun a => ∫ t in a..b, ℓ t (w t)) (x := 0)
      (closure_eq ▸ ⟨le_rfl, a_le⟩)
      ((continuousOn_const.sub state 0 ⟨le_rfl, a_le⟩).mono Ioo_subset_Icc_self)
      ((primitive 0 ⟨le_rfl, a_le⟩).mono Ioo_subset_Icc_self) fun a a_mem => ?_
    exact law.le_integral_of_pos Φ_continuous convex w_square slope a_mem.1 a_mem.2.le b_le
  · exact law.le_integral_of_pos Φ_continuous convex w_square slope a_pos a_le b_le

omit law in
/-- **A law need only hold for the test fields of a dense set.** -/
theorem of_dense (T_nonneg : 0 ≤ T) (continuousOn : ContinuousOn c (Icc 0 T))
    (rate_square : MemLp ℓ 2 (volume.restrict (Icc 0 T))) {S : Set V} (dense : Dense S)
    (weak : ∀ φ ∈ S, Integrates T (fun t => ⟪c t, j φ⟫) fun t => ℓ t φ) :
    IsWeakLaw j T c ℓ := by
  have rate : IntegrableOn ℓ (Icc 0 T) := rate_square.integrable one_le_two
  refine ⟨continuousOn, rate_square, fun φ => ⟨?_, fun t t_mem => ?_⟩⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg]
    exact (ContinuousLinearMap.apply ℝ ℝ φ).integrable_comp rate
  · have rate_part : IntegrableOn ℓ (Ioc 0 t) :=
      IntegrableOn.mono_set rate (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t_mem.2))
    have total (φ : V) : ∫ s in 0..t, ℓ s φ = (∫ s in Ioc 0 t, ℓ s) φ := by
      rw [intervalIntegral.integral_of_le t_mem.1, ContinuousLinearMap.integral_apply rate_part]
    have closed : IsClosed {φ | ⟪c t, j φ⟫ = ⟪c 0, j φ⟫ + (∫ s in Ioc 0 t, ℓ s) φ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    rw [total]
    refine closed.closure_subset_iff.mpr (fun φ φ_mem => ?_) (dense φ)
    exact ((weak φ φ_mem).eq t t_mem).trans (congrArg _ (total φ))

/-- **The difference of two weak laws** is one. -/
theorem sub {c' : ℝ → H} {ℓ' : ℝ → V →L[ℝ] ℝ} (law' : IsWeakLaw j T c' ℓ') :
    IsWeakLaw j T (fun t => c t - c' t) fun t => ℓ t - ℓ' t where
  continuousOn := law.continuousOn.sub law'.continuousOn
  rate_square := law.rate_square.sub law'.rate_square
  weak φ := by
    have := (law.weak φ).add ((law'.weak φ).map (-ContinuousLinearMap.id ℝ ℝ))
    simpa only [inner_sub_left, sub_apply, neg_apply, ContinuousLinearMap.id_apply,
      ← sub_eq_add_neg] using this

/-- What counts of a rate is its value at almost every time. -/
theorem congr_rate {ℓ' : ℝ → V →L[ℝ] ℝ} (T_nonneg : 0 ≤ T)
    (same : ∀ᵐ t, t ∈ Icc 0 T → ℓ t = ℓ' t) : IsWeakLaw j T c ℓ' where
  continuousOn := law.continuousOn
  rate_square := law.rate_square.ae_eq ((ae_restrict_iff' measurableSet_Icc).mpr same)
  weak φ := by
    refine (law.weak φ).congr_ae T_nonneg (fun _ _ => rfl) ?_
    filter_upwards [same] with t t_same t_mem
    rw [t_same t_mem]

/-- **A state that another course is added to** changes at the rate of both, which counts at almost
every time. -/
theorem add_course (T_nonneg : 0 ≤ T) {h x : ℝ → H} (h_continuous : ContinuousOn h (Icc 0 T))
    (x_square : MemLp x 2 (volume.restrict (Icc 0 T)))
    (course : ∀ y, Integrates T (fun t => ⟪h t, y⟫) fun t => ⟪x t, y⟫) {ℓ' : ℝ → V →L[ℝ] ℝ}
    (same : ∀ᵐ t, t ∈ Icc 0 T → ℓ t + (innerSL ℝ (x t)).comp j = ℓ' t) :
    IsWeakLaw j T (fun t => c t + h t) ℓ' where
  continuousOn := law.continuousOn.add h_continuous
  rate_square := (law.rate_square.add ((((ContinuousLinearMap.compL ℝ V H ℝ).flip j).comp
    (innerSL ℝ)).comp_memLp' x_square)).ae_eq
      ((ae_restrict_iff' measurableSet_Icc).mpr same)
  weak φ := by
    refine ((law.weak φ).add (course (j φ))).congr_ae T_nonneg
      (fun t _ => (inner_add_left _ _ _).symm) ?_
    filter_upwards [same] with t t_same t_mem
    rw [← t_same t_mem]
    rfl

/-- **The balance of energy**, for a state that is a test field `w` at almost every time. -/
theorem norm_sq_le {w : ℝ → V} (w_square : MemLp w 2 (volume.restrict (Icc 0 T)))
    (same : ∀ᵐ t, t ∈ Icc 0 T → j (w t) = c t) {a b : ℝ} (a_nonneg : 0 ≤ a) (a_le : a ≤ b)
    (b_le : b ≤ T) : ‖c b‖ ^ 2 ≤ ‖c a‖ ^ 2 + 2 * ∫ t in a..b, ℓ t (w t) := by
  have := law.le_integral (Φ := fun x => ‖x‖ ^ 2 / 2) (by fun_prop) (g := id) (fun x y => ?_)
    w_square same a_nonneg a_le b_le
  · linarith
  · have expand := norm_sub_sq_real x y
    have square := sq_nonneg ‖x - y‖
    rw [id, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith

end IsWeakLaw

end MicroSimulator

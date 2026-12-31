module

public import Mathlib.Analysis.ODE.Gronwall /- le_gronwallBound_of_liminf_deriv_right_le -/
public import Mathlib.MeasureTheory.Function.L2Space /- MemLp.integrable_sq -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun /- products -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus /- d/dt ∫ -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm /- a.e. -/

/-!
# Quantities that are integrals of their rates

The rate at which a quantity changes can jump, when two cells touch for example. The quantity then
has no derivative at that time, but it is still the integral of its rate,

  `f(t) = f(0) + ∫₀ᵗ rate`,

and `Integrates` states a law of change in this form. Such quantities have what differentiable ones
have: they are continuous, they obey the product rule, and one that decays at the rate `r` while it
is fed is what is left of the start and of all that was fed since, `integrates_decay_iff`.

A quantity that is at most `a` and `b` times its own integral over the time so far grows no faster
than `a exp(b t)`. This is Grönwall's inequality, and `le_mul_exp_of_le_integral` states it for
quantities that need not be continuous. In `sq_le_mul_exp_of_le_integral` the factor `b` may vary in
time and have no bound, as long as its square can be integrated.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **A quantity that changes at a rate** over the times from zero to `T`: it is the integral of its
rate. -/
structure Integrates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (f rate : ℝ → E) : Prop where
  /-- the rate can be integrated -/
  integrable : IntervalIntegrable rate volume 0 T
  /-- the change of the quantity is the integral of its rate -/
  eq : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in 0..t, rate s

/-- A quantity that is the integral of its rate varies continuously. -/
theorem Integrates.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {f rate : ℝ → E} (T_nonneg : 0 ≤ T) (integrates : Integrates T f rate) :
    ContinuousOn f (Icc 0 T) := by
  have primitive := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (f := rate) (a := 0) (b := T) (by
      rw [uIcc_of_le T_nonneg]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mp integrates.integrable)
  rw [uIcc_of_le T_nonneg] at primitive
  exact (continuousOn_const.add primitive).congr integrates.eq

/-- The rate of a quantity can be integrated up to every time. -/
theorem Integrates.integrable_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T t : ℝ}
    {f rate : ℝ → E} (integrates : Integrates T f rate) (t_mem : t ∈ Icc 0 T) :
    IntervalIntegrable rate volume 0 t :=
  integrates.integrable.mono_set (uIcc_subset_uIcc_left
    (by rwa [uIcc_of_le (t_mem.1.trans t_mem.2)]))

/-- **A law of change holds from every time on.** -/
theorem Integrates.restart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T s : ℝ}
    {f rate : ℝ → E} (integrates : Integrates T f rate) (s_mem : s ∈ Icc 0 T) :
    Integrates (T - s) (fun t => f (s + t)) fun t => rate (s + t) := by
  have part : IntervalIntegrable rate volume s T :=
    (integrates.integrable_of_mem s_mem).symm.trans
      (integrates.integrable_of_mem ⟨s_mem.1.trans s_mem.2, le_rfl⟩)
  refine ⟨by simpa using part.comp_add_left s, fun t t_mem => ?_⟩
  have now : s + t ∈ Icc 0 T := ⟨add_nonneg s_mem.1 t_mem.1, by linarith [t_mem.2]⟩
  rw [intervalIntegral.integral_comp_add_left (fun t => rate t) s, add_zero,
    integrates.eq _ now, integrates.eq _ s_mem, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (integrates.integrable_of_mem s_mem)
      ((integrates.integrable_of_mem s_mem).symm.trans (integrates.integrable_of_mem now))]

/-- **A law of change is about its times**: the quantity counts at each of them, and the rate at
almost every one. -/
theorem Integrates.congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {f f' rate rate' : ℝ → E} (integrates : Integrates T f rate) (T_nonneg : 0 ≤ T)
    (same_f : ∀ t ∈ Icc 0 T, f t = f' t) (same : ∀ᵐ t, t ∈ Icc 0 T → rate t = rate' t) :
    Integrates T f' rate' where
  integrable := integrates.integrable.congr_ae <| by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [same] with t t_same t_mem
    rw [uIoc_of_le T_nonneg] at t_mem
    exact t_same ⟨t_mem.1.le, t_mem.2⟩
  eq t t_mem := by
    rw [← same_f t t_mem, ← same_f 0 ⟨le_rfl, T_nonneg⟩, integrates.eq t t_mem]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [same] with s s_same s_mem
    rw [uIoc_of_le t_mem.1] at s_mem
    exact s_same ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩

/-- The rate counts only over the times of the law. -/
theorem Integrates.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {f rate rate' : ℝ → E} (integrates : Integrates T f rate) (T_nonneg : 0 ≤ T)
    (same : ∀ t ∈ Icc 0 T, rate t = rate' t) : Integrates T f rate' :=
  integrates.congr_ae T_nonneg (fun _ _ => rfl) (.of_forall same)

/-- **A quantity whose rate is positive is larger at once**, where the rate is continuous. -/
theorem Integrates.exists_lt {T : ℝ} {f rate : ℝ → ℝ} (integrates : Integrates T f rate)
    (T_pos : 0 < T) (continuous : ContinuousOn rate (Icc 0 T)) (rate_pos : 0 < rate 0) :
    ∃ δ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 δ, f 0 < f t := by
  have near := (continuous 0 ⟨le_rfl, T_pos.le⟩).eventually (lt_mem_nhds rate_pos)
  obtain ⟨δ, δ_pos, stays⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset T_pos).mp
    (by rwa [nhdsWithin_Icc_eq_nhdsGE T_pos] at near)
  refine ⟨δ / 2, ⟨by linarith [δ_pos.1], by linarith [δ_pos.1, δ_pos.2]⟩, fun t t_mem => ?_⟩
  have now : t ∈ Icc 0 T := ⟨t_mem.1.le, by linarith [t_mem.2, δ_pos.1, δ_pos.2]⟩
  rw [integrates.eq t now]
  refine lt_add_of_pos_right _ (intervalIntegral.intervalIntegral_pos_of_pos_on
    (integrates.integrable_of_mem now) (fun s s_mem => ?_) t_mem.1)
  exact stays ⟨s_mem.1.le, by linarith [s_mem.2, t_mem.2, δ_pos.1]⟩

/-- What has the rate zero stays as it is. -/
theorem integrates_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) (a : E) :
    Integrates T (fun _ => a) fun _ => 0 :=
  ⟨intervalIntegrable_const, fun _ _ => by simp⟩

/-- A continuous linear map of a quantity changes at the image of its rate. -/
theorem Integrates.map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : ℝ} {f rate : ℝ → E}
    (integrates : Integrates T f rate) (L : E →L[ℝ] F) :
    Integrates T (fun t => L (f t)) fun t => L (rate t) where
  integrable :=
    ⟨L.integrable_comp integrates.integrable.1, L.integrable_comp integrates.integrable.2⟩
  eq t t_mem := by
    rw [integrates.eq t t_mem, map_add,
      ← L.intervalIntegral_comp_comm (integrates.integrable_of_mem t_mem)]

/-- The rates of several quantities add up to that of their sum. -/
theorem Integrates.sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    (s : Finset ι) {f rate : ι → ℝ → E} (integrates : ∀ i ∈ s, Integrates T (f i) (rate i)) :
    Integrates T (fun t => ∑ i ∈ s, f i t) fun t => ∑ i ∈ s, rate i t where
  integrable := by
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum s fun i i_mem => (integrates i i_mem).integrable
  eq t t_mem := by
    rw [intervalIntegral.integral_finsetSum fun i i_mem =>
      (integrates i i_mem).integrable_of_mem t_mem, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i i_mem => (integrates i i_mem).eq t t_mem

/-- The rates of two quantities add up to that of their sum. -/
theorem Integrates.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {f g f' g' : ℝ → E} (f_law : Integrates T f f') (g_law : Integrates T g g') :
    Integrates T (fun t => f t + g t) fun t => f' t + g' t where
  integrable := f_law.integrable.add g_law.integrable
  eq t t_mem := by
    rw [intervalIntegral.integral_add (f_law.integrable_of_mem t_mem)
      (g_law.integrable_of_mem t_mem), f_law.eq t t_mem, g_law.eq t t_mem]
    abel

/-- **Many numbers change at the rate that each has.** -/
theorem integrates_pi {ι : Type*} [Fintype ι] {T : ℝ} {f rate : ℝ → ι → ℝ} :
    Integrates T f rate ↔ ∀ i, Integrates T (fun t => f t i) fun t => rate t i := by
  classical
  refine ⟨fun integrates i => integrates.map (ContinuousLinearMap.proj i), fun coordinates => ?_⟩
  have whole := Integrates.sum Finset.univ fun i _ => (coordinates i).map
    (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  have same (v : ι → ℝ) : ∑ i, ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i (v i) = v :=
    Finset.univ_sum_single v
  simpa only [same] using whole

/-- **A vector changes at the rate that its coordinates have.** -/
theorem integrates_coordinates {ι : Type*} [Fintype ι] {T : ℝ} {f rate : ℝ → EuclideanSpace ℝ ι} :
    Integrates T f rate ↔ ∀ i, Integrates T (fun t => f t i) fun t => rate t i :=
  ⟨fun integrates i => integrates.map (EuclideanSpace.proj i), fun coordinates =>
    (integrates_pi.mpr coordinates).map (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap⟩

/-- A quantity whose rate is at most `h` rises by at most the integral of `h`. -/
theorem Integrates.le {T t : ℝ} {f rate h : ℝ → ℝ} (integrates : Integrates T f rate)
    (integrable : IntervalIntegrable h volume 0 T) (le : ∀ s ∈ Icc 0 T, rate s ≤ h s)
    (t_mem : t ∈ Icc 0 T) : f t ≤ f 0 + ∫ s in 0..t, h s := by
  rw [integrates.eq t t_mem]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_on t_mem.1
    (integrates.integrable_of_mem t_mem) (integrable.mono_set (uIcc_subset_uIcc_left
      (by rwa [uIcc_of_le (t_mem.1.trans t_mem.2)]))) fun s s_mem => ?_)
  exact le s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩

/-! ### Products -/

/-- What a quantity that integrates its rate is near almost every time: a function with that
rate. -/
private theorem exists_primitive {T : ℝ} {f rate : ℝ → ℝ} (T_nonneg : 0 ≤ T)
    (integrates : Integrates T f rate) :
    ∃ F : ℝ → ℝ, (∀ t ∈ Icc 0 T, F t = f t) ∧ AbsolutelyContinuousOnInterval F 0 T ∧
      ∀ᵐ t, t ∈ Icc 0 T → deriv F t = rate t := by
  refine ⟨fun t => f 0 + ∫ s in 0..t, rate s, fun t t_mem => (integrates.eq t t_mem).symm, ?_, ?_⟩
  · have constant : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 T :=
      (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact constant.add
      (integrates.integrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  · filter_upwards [integrates.integrable.ae_hasDerivAt_integral] with t derivative t_mem
    rw [← uIcc_of_le T_nonneg] at t_mem
    exact ((derivative t_mem 0 left_mem_uIcc).const_add (f 0)).deriv

/-- **The product rule.** The product of two quantities that integrate their rates integrates the
rate `f' g + f g'`. -/
theorem Integrates.mul {T : ℝ} {f f' g g' : ℝ → ℝ} (T_nonneg : 0 ≤ T) (f_law : Integrates T f f')
    (g_law : Integrates T g g') :
    Integrates T (fun t => f t * g t) fun t => f' t * g t + f t * g' t := by
  have f_cont := f_law.continuousOn T_nonneg
  have g_cont := g_law.continuousOn T_nonneg
  rw [← uIcc_of_le T_nonneg] at f_cont g_cont
  refine ⟨(f_law.integrable.mul_continuousOn g_cont).add
    (g_law.integrable.continuousOn_mul f_cont), fun t t_mem => ?_⟩
  obtain ⟨F, F_eq, F_ac, F_deriv⟩ := exists_primitive T_nonneg f_law
  obtain ⟨G, G_eq, G_ac, G_deriv⟩ := exists_primitive T_nonneg g_law
  have inside : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
  have product := (F_ac.mono inside).integral_deriv_mul_eq_sub (G_ac.mono inside)
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  rw [F_eq t t_mem, G_eq t t_mem, F_eq 0 zero_mem, G_eq 0 zero_mem] at product
  have same : ∫ s in 0..t, deriv F s * G s + F s * deriv G s =
      ∫ s in 0..t, f' s * g s + f s * g' s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [F_deriv, G_deriv] with s F_at G_at s_mem
    rw [uIoc_of_le t_mem.1] at s_mem
    have s_in : s ∈ Icc 0 T := ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩
    rw [F_at s_in, G_at s_in, F_eq s s_in, G_eq s s_in]
  rw [← same, product]
  ring

/-- An exponential integrates its rate. -/
theorem integrates_exp (T r : ℝ) :
    Integrates T (fun t => Real.exp (r * t)) fun t => r * Real.exp (r * t) := by
  have continuous : Continuous fun t => r * Real.exp (r * t) := by fun_prop
  refine ⟨continuous.intervalIntegrable _ _, fun t _ => ?_⟩
  have derivative (s : ℝ) : HasDerivAt (fun t => Real.exp (r * t)) (r * Real.exp (r * s)) s := by
    refine (((hasDerivAt_id s).const_mul r).exp).congr_deriv ?_
    simp [mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => derivative s)
    (continuous.intervalIntegrable _ _)]
  ring

/-- **A quantity that decays and is fed.** That `f` changes at the rate `g - r f` is the same as
that it is what is left of the start and of all that was fed since,
`f(t) = exp(-r t) f(0) + ∫₀ᵗ exp(-r (t - s)) g(s) ds`. -/
theorem integrates_decay_iff {T r : ℝ} {f g : ℝ → ℝ} (T_nonneg : 0 ≤ T)
    (integrable : IntervalIntegrable g volume 0 T) :
    Integrates T f (fun t => -(r * f t) + g t) ↔ ∀ t ∈ Icc 0 T,
      f t = Real.exp (-(r * t)) * f 0 + ∫ s in 0..t, Real.exp (-(r * (t - s))) * g s := by
  have split (t s : ℝ) : Real.exp (-(r * (t - s))) = Real.exp (-(r * t)) * Real.exp (r * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have cancel (t : ℝ) : Real.exp (-(r * t)) * Real.exp (r * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have grown : IntervalIntegrable (fun t => Real.exp (r * t) * g t) volume 0 T :=
    integrable.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  simp only [split, mul_assoc, intervalIntegral.integral_const_mul]
  constructor
  · intro law t t_mem
    have product := ((integrates_exp T r).mul T_nonneg law).eq t t_mem
    have rate (s : ℝ) : r * Real.exp (r * s) * f s + Real.exp (r * s) * (-(r * f s) + g s) =
        Real.exp (r * s) * g s := by ring
    simp only [rate, mul_zero, Real.exp_zero, one_mul] at product
    rw [← mul_add, ← product, ← mul_assoc, cancel, one_mul]
  · intro formula
    have fed : Integrates T (fun t => f 0 + ∫ s in 0..t, Real.exp (r * s) * g s)
        fun t => Real.exp (r * t) * g t := ⟨grown, fun t _ => by simp⟩
    have product := (integrates_exp T (-r)).mul T_nonneg fed
    have value : ∀ t ∈ Icc 0 T, f t = Real.exp (-r * t) *
        (f 0 + ∫ s in 0..t, Real.exp (r * s) * g s) := by
      intro t t_mem
      rw [formula t t_mem, neg_mul]
      ring
    have rate : ∀ t ∈ Icc 0 T, -r * Real.exp (-r * t) *
        (f 0 + ∫ s in 0..t, Real.exp (r * s) * g s) +
          Real.exp (-r * t) * (Real.exp (r * t) * g t) = -(r * f t) + g t := by
      intro t t_mem
      rw [value t t_mem, ← mul_assoc (Real.exp (-r * t)) (Real.exp (r * t)), neg_mul r t, cancel]
      ring
    refine ⟨product.integrable.congr fun t t_mem => ?_, fun t t_mem => ?_⟩
    · rw [uIoc_of_le T_nonneg] at t_mem
      exact rate t ⟨t_mem.1.le, t_mem.2⟩
    · refine (value t t_mem).trans ((product.eq t t_mem).trans (congrArg₂ (· + ·)
        (value 0 ⟨le_rfl, T_nonneg⟩).symm (intervalIntegral.integral_congr fun s s_mem => ?_)))
      rw [uIcc_of_le t_mem.1] at s_mem
      exact rate s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩

/-! ### Grönwall's inequality -/

/-- **Grönwall's inequality** for a function that need not be continuous. -/
theorem le_mul_exp_of_le_integral {S : ℝ → ℝ} {a b T : ℝ} (b_nonneg : 0 ≤ b)
    (integrable : IntervalIntegrable S volume 0 T)
    (bound : ∀ t ∈ Icc 0 T, S t ≤ a + b * ∫ s in 0..t, S s) :
    ∀ t ∈ Icc 0 T, S t ≤ a * Real.exp (b * t) := by
  intro t₀ t₀_mem
  have T_nonneg : 0 ≤ T := t₀_mem.1.trans t₀_mem.2
  have on : ∀ t ∈ Icc 0 T, IntervalIntegrable S volume 0 t := fun t t_mem =>
    integrable.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))
  -- a continuous bound of `S`
  let M : ℝ → ℝ := fun t => a + b * ∫ s in 0..t, S s
  have M_cont : ContinuousOn M (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mp integrable |>.mono_set
        (by rw [uIcc_of_le T_nonneg]))
    rw [uIcc_of_le T_nonneg] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have M_int : ∀ t ∈ Icc 0 T, IntervalIntegrable M volume 0 t := fun t t_mem =>
    (M_cont.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  let H : ℝ → ℝ := fun t => a + b * ∫ s in 0..t, M s
  have M_le : ∀ t ∈ Icc 0 T, M t ≤ H t := fun t t_mem =>
    add_le_add_right (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on t_mem.1
      (on t t_mem) (M_int t t_mem)
      fun s s_mem => bound s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩) b_nonneg) a
  have H_cont : ContinuousOn H (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := M) (a := 0)
      (b := T) (by rw [uIcc_of_le T_nonneg]; exact M_cont.integrableOn_Icc)
    rw [uIcc_of_le T_nonneg] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have derivative : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (b * M t) (Ici t) t := by
    intro t t_mem
    have near : Icc 0 T ∈ nhdsWithin t (Ioi t) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT t_mem.2)
        fun s s_mem => ⟨t_mem.1.trans s_mem.1.le, s_mem.2⟩
    have right : ContinuousWithinAt M (Ioi t) t :=
      (M_cont t ⟨t_mem.1, t_mem.2.le⟩).mono_of_mem_nhdsWithin near
    have measurable : StronglyMeasurableAtFilter M (nhdsWithin t (Ioi t)) volume :=
      ⟨Icc 0 T, near, (M_cont.aestronglyMeasurable measurableSet_Icc)⟩
    exact ((intervalIntegral.integral_hasDerivWithinAt_right
      (M_int t ⟨t_mem.1, t_mem.2.le⟩) measurable right).const_mul b).const_add a
  have H_le := le_gronwallBound_of_liminf_deriv_right_le (f := H) (f' := fun t => b * M t)
    (δ := a) (K := b) (ε := 0) H_cont
    (fun t t_mem r r_gt => (derivative t t_mem).liminf_right_slope_le r_gt)
    (by simp [H])
    (fun t t_mem => by
      simpa using mul_le_mul_of_nonneg_left (M_le t ⟨t_mem.1, t_mem.2.le⟩) b_nonneg) t₀ t₀_mem
  rw [gronwallBound_ε0, sub_zero] at H_le
  exact ((bound t₀ t₀_mem).trans (M_le t₀ t₀_mem)).trans H_le

/-- **The square of an integral of a product** is at most the integral of one square times that of
the other. -/
theorem sq_integral_mul_le {T : ℝ} {f g : ℝ → ℝ} (T_nonneg : 0 ≤ T)
    (f_square : MemLp f 2 (volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (volume.restrict (Icc 0 T))) :
    (∫ s in 0..T, f s * g s) ^ 2 ≤ (∫ s in 0..T, f s ^ 2) * ∫ s in 0..T, g s ^ 2 := by
  rw [intervalIntegral.integral_of_le T_nonneg, intervalIntegral.integral_of_le T_nonneg,
    intervalIntegral.integral_of_le T_nonneg, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have ff := f_square.integrable_sq
  have gg := g_square.integrable_sq
  have fg : Integrable (fun s => f s * g s) (volume.restrict (Icc 0 T)) :=
    f_square.integrable_mul g_square
  -- the square of `f + x g` is not negative, for any number `x`
  have whole (x : ℝ) : 0 ≤ (∫ s in Icc 0 T, g s ^ 2) * (x * x) +
      (2 * ∫ s in Icc 0 T, f s * g s) * x + ∫ s in Icc 0 T, f s ^ 2 := by
    have expand : ∫ s in Icc 0 T, (f s + x * g s) ^ 2 = (∫ s in Icc 0 T, g s ^ 2) * (x * x) +
        (2 * ∫ s in Icc 0 T, f s * g s) * x + ∫ s in Icc 0 T, f s ^ 2 := by
      have each (s : ℝ) : (f s + x * g s) ^ 2 =
          x * x * g s ^ 2 + 2 * x * (f s * g s) + f s ^ 2 := by ring
      simp only [each]
      have first := gg.const_mul (x * x)
      have second := fg.const_mul (2 * x)
      rw [integral_add (f := fun s => x * x * g s ^ 2 + 2 * x * (f s * g s)) (first.add second) ff,
        integral_add first second, integral_const_mul, integral_const_mul]
      ring
    rw [← expand]
    exact integral_nonneg fun _ => sq_nonneg _
  have := discrim_le_zero whole
  rw [discrim] at this
  linarith

/-- **Grönwall's inequality with a rate that varies.** The factor `h` need only be square-integrable
in time, as the gradient of a signal is. -/
theorem sq_le_mul_exp_of_le_integral {S h : ℝ → ℝ} {a H T : ℝ} (S_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ S t)
    (continuous : ContinuousOn S (Icc 0 T)) (h_square : MemLp h 2 (volume.restrict (Icc 0 T)))
    (h_le : ∫ s in 0..T, h s ^ 2 ≤ H)
    (bound : ∀ t ∈ Icc 0 T, S t ≤ a + ∫ s in 0..t, h s * S s) :
    ∀ t ∈ Icc 0 T, S t ^ 2 ≤ 2 * a ^ 2 * Real.exp (2 * H * t) := by
  intro t₀ t₀_mem
  have T_nonneg : 0 ≤ T := t₀_mem.1.trans t₀_mem.2
  have H_nonneg : 0 ≤ H :=
    (intervalIntegral.integral_nonneg T_nonneg fun _ _ => sq_nonneg _).trans h_le
  refine le_mul_exp_of_le_integral (S := fun t => S t ^ 2) (by positivity)
    ((continuous.pow 2).intervalIntegrable_of_Icc T_nonneg) (fun t t_mem => ?_) t₀ t₀_mem
  have less : volume.restrict (Icc 0 t) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
  obtain ⟨C, C_le⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  have S_square : MemLp S 2 (volume.restrict (Icc 0 T)) :=
    .of_bound (continuous.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall C_le))
  have product := sq_integral_mul_le t_mem.1 (h_square.mono_measure less)
    (S_square.mono_measure less)
  have part : ∫ s in 0..t, h s ^ 2 ≤ H := by
    refine le_trans ?_ h_le
    exact intervalIntegral.integral_mono_interval le_rfl t_mem.1 t_mem.2
      (.of_forall fun _ => sq_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr h_square.integrable_sq)
  have rest_nonneg : 0 ≤ ∫ s in 0..t, S s ^ 2 :=
    intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _
  have square := pow_le_pow_left₀ (S_nonneg t t_mem) (bound t t_mem) 2
  have split := add_sq_le (a := a) (b := ∫ s in 0..t, h s * S s)
  have most := mul_le_mul_of_nonneg_right part rest_nonneg
  linarith

/-- **A unit vector stays one**, if its length would only change where it is not of length one. -/
theorem Integrates.norm_eq_one {ι : Type*} [Fintype ι] {T : ℝ} {f rate : ℝ → EuclideanSpace ℝ ι}
    (integrates : Integrates T f rate) (start : ‖f 0‖ = 1) {A : ℝ} (A_nonneg : 0 ≤ A)
    (near : ∀ t ∈ Icc 0 T, |inner ℝ (f t) (rate t)| ≤ A * |1 - ‖f t‖ ^ 2|) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) : ‖f t‖ = 1 := by
  have T_nonneg := t_mem.1.trans t_mem.2
  -- how far the square of the length is from one
  have law : Integrates T (fun t => 1 - ‖f t‖ ^ 2) fun t => -(2 * inner ℝ (f t) (rate t)) := by
    have squares := Integrates.sum Finset.univ fun i _ =>
      (integrates_coordinates.mp integrates i).mul T_nonneg (integrates_coordinates.mp integrates i)
    have whole := (integrates_const T (1 : ℝ)).add
      (squares.map (-ContinuousLinearMap.id ℝ ℝ))
    refine (whole.congr_ae T_nonneg (fun t _ => ?_) (.of_forall fun t _ => ?_))
    · rw [EuclideanSpace.real_norm_sq_eq]
      simp [sq, sub_eq_add_neg]
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum, zero_add,
        neg_apply, ContinuousLinearMap.id_apply]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring)
  have continuous := (law.continuousOn T_nonneg).abs
  have integrable : IntervalIntegrable (fun t => |1 - ‖f t‖ ^ 2|) volume 0 T :=
    continuous.intervalIntegrable_of_Icc T_nonneg
  have bound := le_mul_exp_of_le_integral (a := 0) (b := 2 * A) (by positivity) integrable
    (fun s s_mem => ?_) t t_mem
  · rw [zero_mul] at bound
    have square : ‖f t‖ ^ 2 = 1 := by linarith [abs_nonpos_iff.mp bound]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp square
  · rw [law.eq s s_mem, start, one_pow, sub_self, zero_add, zero_add,
      ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le s_mem.1 (.of_forall fun u u_mem => ?_)
      ((integrable.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))).const_mul _)
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (near u ⟨u_mem.1.le, u_mem.2.trans s_mem.2⟩) zero_le_two

end MicroSimulator

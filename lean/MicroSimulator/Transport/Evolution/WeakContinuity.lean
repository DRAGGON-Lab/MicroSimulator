module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Average /- a value at most the mean -/
public import Mathlib.MeasureTheory.Measure.Haar.Unique /- time backward keeps volume -/
public import Mathlib.Topology.ExtendFrom /- extendFrom -/
public import Mathlib.Topology.Order.DenselyOrdered /- closures of intervals -/
public import MicroSimulator.Transport.Evolution.WeakLaw /- IsWeakLaw -/

/-!
# What changes weakly is continuous

A solution that is found by a theorem of functional analysis comes as a square-integrable function
of time, which has values at almost every time only. If it changes weakly, by a square-integrable
rate, then it is a continuous function of time after all, as `IsWeakPath.exists_isWeakLaw` proves.

The square of its norm rises between two times by twice what the rate makes of the state,
`IsWeakPath.exists_energy`. The same holds backward in time, so the two are equal. The distance of
the states at two times is then at most what the rate and the state amount to between them, and that
is small where the times are close.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- **Weak laws at almost every time**: at the times `G`, a state `u` changes by the integral of the
rate `ℓ`, against each test field. -/
structure IsWeakPath (j : V →L[ℝ] H) (T : ℝ) (G : Set ℝ) (u : ℝ → V) (ℓ : ℝ → V →L[ℝ] ℝ) :
    Prop where
  /-- the times are those of the law -/
  subset : G ⊆ Icc 0 T
  /-- almost all of them -/
  all : ∀ᵐ t, t ∈ Icc 0 T → t ∈ G
  /-- the state is square-integrable in time -/
  square : MemLp u 2 (volume.restrict (Icc 0 T))
  /-- so is the rate -/
  rate_square : MemLp ℓ 2 (volume.restrict (Icc 0 T))
  /-- the law -/
  change : ∀ s ∈ G, ∀ t ∈ G, ∀ φ, ⟪j φ, j (u t) - j (u s)⟫ = ∫ r in s..t, ℓ r φ

namespace IsWeakPath

variable {j : V →L[ℝ] H} {T : ℝ} {G : Set ℝ} {u : ℝ → V} {ℓ : ℝ → V →L[ℝ] ℝ}

/-- Fewer times. -/
theorem mono (path : IsWeakPath j T G u ℓ) {G' : Set ℝ} (less : G' ⊆ G)
    (all : ∀ᵐ t, t ∈ Icc 0 T → t ∈ G') : IsWeakPath j T G' u ℓ :=
  ⟨less.trans path.subset, all, path.square, path.rate_square,
    fun s s_mem t t_mem => path.change s (less s_mem) t (less t_mem)⟩

/-- **The law backward in time.** -/
theorem reverse (path : IsWeakPath j T G u ℓ) :
    IsWeakPath j T ((fun t => T - t) ⁻¹' G) (fun t => u (T - t)) fun t => -ℓ (T - t) := by
  have turned : (fun t => T - t) ⁻¹' Icc 0 T = Icc 0 T := by simp
  have preserving : MeasurePreserving (fun t => T - t) (volume.restrict (Icc 0 T))
      (volume.restrict (Icc 0 T)) := by
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).restrict_preimage
      (measurableSet_Icc (a := 0) (b := T))
    rwa [turned] at this
  refine ⟨fun t t_mem => ?_, ?_, path.square.comp_measurePreserving preserving,
    (path.rate_square.comp_measurePreserving preserving).neg, fun s s_mem t t_mem φ => ?_⟩
  · rw [← turned]
    exact path.subset t_mem
  · filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ)
      T).quasiMeasurePreserving.ae path.all] with t t_all t_mem
    exact t_all (by rwa [← turned] at t_mem)
  · rw [path.change _ s_mem _ t_mem φ]
    simp only [neg_apply, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun r => ℓ r φ) T, intervalIntegral.integral_symm]

/-- The square of the norm of the state can be integrated. -/
theorem integrable_norm_sq (path : IsWeakPath j T G u ℓ) :
    Integrable ((Icc 0 T).indicator fun t => ‖j (u t)‖ ^ 2) volume := by
  rw [integrable_indicator_iff measurableSet_Icc]
  exact (j.comp_memLp' path.square).integrable_norm_pow two_ne_zero

/-- **The balance of energy** at almost every time. -/
theorem exists_energy (path : IsWeakPath j T G u ℓ) : ∃ G' ⊆ G, IsWeakPath j T G' u ℓ ∧
    ∀ a ∈ G', ∀ b ∈ G', a ≤ b →
      ‖j (u b)‖ ^ 2 - ‖j (u a)‖ ^ 2 ≤ 2 * ∫ t in a..b, ℓ t (u t) := by
  let E : ℝ → ℝ := (Icc 0 T).indicator fun t => ‖j (u t)‖ ^ 2
  have E_whole : Integrable E volume := path.integrable_norm_sq
  have E_integrable (s t : ℝ) : IntervalIntegrable E volume s t := E_whole.intervalIntegrable
  let G' : Set ℝ := {t ∈ G | 0 < t ∧ HasDerivAt (fun t => ∫ s in 0..t, E s) (E t) t}
  have almost : ∀ᵐ t, t ∈ Icc 0 T → t ∈ G' := by
    filter_upwards [path.all, LocallyIntegrable.ae_hasDerivAt_integral E_whole.locallyIntegrable,
      Measure.ae_ne volume 0] with t t_all derivative ne t_mem
    exact ⟨t_all t_mem, lt_of_le_of_ne t_mem.1 ne.symm, derivative 0⟩
  refine ⟨G', fun t t_mem => t_mem.1, path.mono (fun t t_mem => t_mem.1) almost,
    fun a a_mem b b_mem a_le => ?_⟩
  have a_in := path.subset a_mem.1
  have b_in := path.subset b_mem.1
  have inside : Ioc a b ⊆ Icc 0 T := fun t t_mem =>
    ⟨a_in.1.trans t_mem.1.le, t_mem.2.trans b_in.2⟩
  have E_eq (t) (t_mem : t ∈ Icc 0 T) : E t = ‖j (u t)‖ ^ 2 := indicator_of_mem t_mem _
  let L : ℝ → V →L[ℝ] ℝ := (Icc 0 T).indicator ℓ
  have L_square : MemLp L 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    exact path.rate_square
  have W_square : MemLp ((Ioc a b).indicator fun t => (2 : ℝ) • u t) 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
    exact (path.square.mono_measure (Measure.restrict_mono_set _ inside)).const_smul 2
  have limit := sub_le_of_integral_change_le E_integrable
    (continuous_integral_shift L_square W_square) a_mem.2.1 a_mem.2.2 b_mem.2.2 fun h h_mem =>
      integral_change_le L_square a_le h_mem.1 W_square E_integrable (by
        filter_upwards [path.all, (measurePreserving_sub_right (volume : Measure ℝ)
          h).quasiMeasurePreserving.ae path.all] with r r_all before_all r_mem
        have r_in := inside r_mem
        have before : r - h ∈ Icc 0 T :=
          ⟨by linarith [h_mem.2, r_mem.1], by linarith [h_mem.1, r_in.2]⟩
        rw [E_eq r r_in, E_eq _ before]
        have energy : ‖j (u r)‖ ^ 2 - ‖j (u (r - h))‖ ^ 2 ≤
            ⟪j ((2 : ℝ) • u r), j (u r) - j (u (r - h))⟫ := by
          have expand := norm_sub_sq_real (j (u r)) (j (u (r - h)))
          have square := sq_nonneg ‖j (u r) - j (u (r - h))‖
          rw [map_smul, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
          linarith
        refine energy.trans_eq ?_
        rw [path.change _ (before_all before) _ (r_all r_in)]
        have shifted := intervalIntegral.integral_comp_sub_left
          (fun s => ℓ s ((2 : ℝ) • u r)) (a := 0) (b := h) r
        rw [sub_zero] at shifted
        rw [← shifted]
        refine intervalIntegral.integral_congr fun s s_mem => ?_
        rw [uIcc_of_le h_mem.1] at s_mem
        exact congrArg (fun a : V →L[ℝ] ℝ => a ((2 : ℝ) • u r)) (indicator_of_mem (s := Icc 0 T)
          ⟨by linarith [s_mem.2, before.1], by linarith [s_mem.1, r_in.2]⟩ ℓ).symm)
  rw [E_eq b b_in, E_eq a a_in] at limit
  refine limit.trans_eq ?_
  rw [intervalIntegral.integral_of_le a_le, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases t_mem : t ∈ Ioc a b
  · simp only [sub_zero, L, indicator_of_mem t_mem, indicator_of_mem (inside t_mem), map_smul,
      smul_eq_mul]
  · simp only [indicator_of_notMem t_mem, map_zero]

/-- **The balance of energy is an equality**, at almost every time. -/
theorem exists_energy_eq (path : IsWeakPath j T G u ℓ) : ∃ G' ⊆ G, IsWeakPath j T G' u ℓ ∧
    ∀ a ∈ G', ∀ b ∈ G',
      ‖j (u b)‖ ^ 2 - ‖j (u a)‖ ^ 2 = 2 * ∫ t in a..b, ℓ t (u t) := by
  obtain ⟨G₁, less₁, path₁, forward⟩ := path.exists_energy
  obtain ⟨G₂, less₂, path₂, backward⟩ := path₁.reverse.exists_energy
  refine ⟨(fun t => T - t) ⁻¹' G₂, fun t t_mem => ?_, ?_, ?_⟩
  · have := less₂ t_mem
    simp only [mem_preimage, sub_sub_cancel] at this
    exact less₁ this
  · have := path₂.reverse
    simpa only [sub_sub_cancel, neg_neg] using this
  have one (a) (a_mem : T - a ∈ G₂) (b) (b_mem : T - b ∈ G₂) (a_le : a ≤ b) :
      ‖j (u b)‖ ^ 2 - ‖j (u a)‖ ^ 2 = 2 * ∫ t in a..b, ℓ t (u t) := by
    have a_in : a ∈ G₁ := by simpa using less₂ a_mem
    have b_in : b ∈ G₁ := by simpa using less₂ b_mem
    refine (forward a a_in b b_in a_le).antisymm ?_
    have := backward _ b_mem _ a_mem (by linarith)
    simp only [sub_sub_cancel, neg_apply, intervalIntegral.integral_neg] at this
    rw [intervalIntegral.integral_comp_sub_left (fun r => ℓ r (u r)) T, sub_sub_cancel,
      sub_sub_cancel] at this
    linarith
  intro a a_mem b b_mem
  rcases le_total a b with a_le | b_le
  · exact one a a_mem b b_mem a_le
  · have := one b b_mem a a_mem b_le
    rw [intervalIntegral.integral_symm]
    linarith

/-- **States at near times are near**: their distance is at most what the rate and the state
amount to over an interval that holds both times. -/
theorem norm_sub_sq_le (path : IsWeakPath j T G u ℓ)
    (energy : ∀ a ∈ G, ∀ b ∈ G, ‖j (u b)‖ ^ 2 - ‖j (u a)‖ ^ 2 = 2 * ∫ t in a..b, ℓ t (u t))
    {p q : ℝ} (p_lt : p < q) (inside : Icc p q ⊆ Icc 0 T) :
    ∀ s ∈ G ∩ Icc p q, ∀ t ∈ G ∩ Icc p q,
      ‖j (u t) - j (u s)‖ ^ 2 ≤ 8 * ∫ r in Icc p q, (‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2) := by
  have ℓ_part : IntegrableOn (fun r => ‖ℓ r‖ ^ 2) (Icc p q) :=
    IntegrableOn.mono_set (path.rate_square.integrable_norm_pow two_ne_zero) inside
  have u_part : IntegrableOn (fun r => ‖u r‖ ^ 2) (Icc p q) :=
    IntegrableOn.mono_set (path.square.integrable_norm_pow two_ne_zero) inside
  have length : volume.real (Icc p q) = q - p := by simp [p_lt.le]
  -- a time at which the gradient is at most its mean
  obtain ⟨m, m_mem, m_le⟩ : ∃ m ∈ G ∩ Icc p q,
      (q - p) * ‖u m‖ ^ 2 ≤ ∫ r in Icc p q, ‖u r‖ ^ 2 := by
    have positive : (volume.restrict (Icc p q)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    have others : volume.restrict (Icc p q) (G ∩ Icc p q)ᶜ = 0 := by
      refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
      filter_upwards [path.all] with r r_all r_mem
      exact ⟨r_all (inside r_mem), r_mem⟩
    obtain ⟨m, m_mem, m_le⟩ := exists_notMem_null_le_average positive u_part others
    refine ⟨m, not_not.mp m_mem, ?_⟩
    rw [setAverage_eq, length, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ (by linarith)] at m_le
    rwa [mul_comm]
  -- the distance from the state at that time
  have near (t) (t_mem : t ∈ G ∩ Icc p q) :
      ‖j (u t) - j (u m)‖ ^ 2 ≤ 2 * ∫ r in Icc p q, (‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2) := by
    have between : uIoc m t ⊆ Icc p q :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc m_mem.2 t_mem.2)
    have at_m : MemLp (fun _ : ℝ => u m) 2 (volume.restrict (Icc p q)) := memLp_const _
    have measure_le : volume.restrict (uIoc m t) ≤ volume.restrict (Icc p q) :=
      Measure.restrict_mono_set _ between
    have ℓ_near := path.rate_square.mono_measure (Measure.restrict_mono_set _ inside)
    have u_near := path.square.mono_measure (Measure.restrict_mono_set _ inside)
    have part {w : ℝ → V} (w_square : MemLp w 2 (volume.restrict (Icc p q))) :
        IntervalIntegrable (fun r => ℓ r (w r)) volume m t := by
      rw [intervalIntegrable_iff]
      refine (((ℓ_near.integrable_norm_pow two_ne_zero).add
        (w_square.integrable_norm_pow two_ne_zero)).mono_measure measure_le).mono'
        ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (ℓ_near.aestronglyMeasurable.prodMk w_square.aestronglyMeasurable)).mono_measure
            measure_le) (.of_forall fun r => ((ℓ r).le_opNorm _).trans ?_)
      change _ ≤ ‖ℓ r‖ ^ 2 + ‖w r‖ ^ 2
      nlinarith [sq_nonneg (‖ℓ r‖ - ‖w r‖), sq_nonneg ‖ℓ r‖, sq_nonneg ‖w r‖]
    have distance : ‖j (u t) - j (u m)‖ ^ 2 = ∫ r in m..t, 2 * (ℓ r (u r) - ℓ r (u m)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (part u_near)
        (part at_m), ← path.change m m_mem.1 t t_mem.1, mul_sub, ← energy m m_mem.1 t t_mem.1,
        norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      ring
    have bound : IntegrableOn (fun r => 2 * ‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2 + ‖u m‖ ^ 2) (Icc p q) :=
      ((ℓ_part.const_mul 2).add u_part).add (integrable_const _)
    rw [distance]
    calc ∫ r in m..t, 2 * (ℓ r (u r) - ℓ r (u m))
        ≤ ∫ r in uIoc m t, ‖2 * (ℓ r (u r) - ℓ r (u m))‖ :=
          (Real.le_norm_self _).trans intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ r in uIoc m t, (2 * ‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2 + ‖u m‖ ^ 2) := by
          refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
            (bound.mono_set between) (.of_forall fun r => ?_)
          beta_reduce
          rw [norm_mul, Real.norm_of_nonneg zero_le_two]
          have first := (ℓ r).le_opNorm (u r)
          have second := (ℓ r).le_opNorm (u m)
          have both := norm_sub_le (ℓ r (u r)) (ℓ r (u m))
          nlinarith [sq_nonneg (‖ℓ r‖ - ‖u r‖), sq_nonneg (‖ℓ r‖ - ‖u m‖)]
      _ ≤ ∫ r in Icc p q, (2 * ‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2 + ‖u m‖ ^ 2) :=
          setIntegral_mono_set bound (.of_forall fun _ => by positivity)
            (Filter.Eventually.of_forall between)
      _ = 2 * (∫ r in Icc p q, ‖ℓ r‖ ^ 2) + (∫ r in Icc p q, ‖u r‖ ^ 2) +
            (q - p) * ‖u m‖ ^ 2 := by
          have two := ℓ_part.const_mul 2
          refine (integral_add (two.add u_part) (integrable_const _)).trans ?_
          rw [setIntegral_const, length, smul_eq_mul]
          refine congrArg (· + _) ((integral_add two u_part).trans ?_)
          rw [integral_const_mul]
      _ ≤ 2 * ∫ r in Icc p q, (‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2) := by
          rw [integral_add ℓ_part u_part]
          linarith
  intro s s_mem t t_mem
  have first := near s s_mem
  have second := near t t_mem
  have triangle := norm_sub_le_norm_sub_add_norm_sub (j (u t)) (j (u m)) (j (u s))
  rw [norm_sub_rev (j (u m))] at triangle
  have squares : ‖j (u t) - j (u s)‖ ^ 2 ≤
      (‖j (u t) - j (u m)‖ + ‖j (u s) - j (u m)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) triangle 2
  nlinarith [sq_nonneg (‖j (u t) - j (u m)‖ - ‖j (u s) - j (u m)‖)]

variable [CompleteSpace H]

/-- **What changes weakly is continuous.** A state that changes weakly by a square-integrable rate
is that of a weak law, and at zero it is what the law says. -/
theorem exists_isWeakLaw (path : IsWeakPath j T G u ℓ) (T_pos : 0 < T) {start : V → ℝ}
    (law : ∀ t ∈ G, ∀ φ, ⟪j (u t), j φ⟫ = start φ + ∫ s in 0..t, ℓ s φ) :
    ∃ c, IsWeakLaw j T c ℓ ∧ (∀ᵐ t, t ∈ Icc 0 T → j (u t) = c t) ∧
      ∀ φ, ⟪c 0, j φ⟫ = start φ := by
  obtain ⟨G', less, path', energy⟩ := path.exists_energy_eq
  have dense : Icc 0 T ⊆ closure G' := by
    rw [← closure_Ioo T_pos.ne]
    refine closure_minimal (fun t t_mem => ?_) isClosed_closure
    have often : Dense {t | t ∈ Icc 0 T → t ∈ G'} := Measure.dense_of_ae path'.all
    exact closure_mono (fun s s_mem => s_mem.2 (Ioo_subset_Icc_self s_mem.1))
      (often.open_subset_closure_inter isOpen_Ioo t_mem)
  -- what the rate and the state amount to, up to a time
  have whole : Integrable ((Icc 0 T).indicator fun r => ‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (path.rate_square.integrable_norm_pow two_ne_zero).add
      (path.square.integrable_norm_pow two_ne_zero)
  let P (t : ℝ) : ℝ := ∫ r in 0..t, (Icc 0 T).indicator (fun r => ‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2) r
  have P_continuous : Continuous P :=
    intervalIntegral.continuous_primitive (fun _ _ => whole.intervalIntegrable) 0
  have converges : ∀ t ∈ Icc 0 T, ∃ y, Tendsto (fun t => j (u t)) (𝓝[G'] t) (𝓝 y) := by
    intro t t_mem
    have nonempty : (𝓝[G'] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense t_mem)
    refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨nonempty.map _, fun ε ε_pos => ?_⟩)
    have small : Tendsto (fun δ => 8 * (P (min T (t + δ)) - P (max 0 (t - δ)))) (𝓝[>] 0) (𝓝 0) := by
      have continuous : Continuous fun δ => 8 * (P (min T (t + δ)) - P (max 0 (t - δ))) := by
        fun_prop
      have := continuous.tendsto 0
      simp only [add_zero, sub_zero, min_eq_right t_mem.2, max_eq_right t_mem.1, sub_self,
        mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, δ_small, δ_pos⟩ := ((small.eventually_lt_const (sq_pos_of_pos ε_pos)).and
      self_mem_nhdsWithin).exists
    have δ_pos : 0 < δ := δ_pos
    set p := max 0 (t - δ)
    set q := min T (t + δ)
    have p_le : p ≤ t := max_le t_mem.1 (by linarith)
    have le_q : t ≤ q := le_min t_mem.2 (by linarith)
    have p_lt : p < q := max_lt (lt_min T_pos (by linarith [t_mem.1]))
      (lt_min (by linarith [t_mem.2]) (by linarith))
    have inside : Icc p q ⊆ Icc 0 T := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have amount : ∫ r in Icc p q, (‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2) = P q - P p := by
      rw [intervalIntegral.integral_interval_sub_left whole.intervalIntegrable
        whole.intervalIntegrable, intervalIntegral.integral_of_le p_lt.le,
        ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun r r_mem =>
        (indicator_of_mem (inside r_mem) fun r => ‖ℓ r‖ ^ 2 + ‖u r‖ ^ 2).symm
    have near := path'.norm_sub_sq_le energy p_lt inside
    rw [amount] at near
    refine ⟨(fun t => j (u t)) '' (G' ∩ Icc p q), image_mem_map ?_, ?_⟩
    · have around : Ioo (t - δ) (t + δ) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds around] with r r_mem r_near
      have r_in := path'.subset r_mem
      exact ⟨r_mem, max_le r_in.1 r_near.1.le, le_min r_in.2 r_near.2.le⟩
    · rintro _ ⟨r, r_mem, rfl⟩ _ ⟨s, s_mem, rfl⟩
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 ε_pos.le ((near s s_mem r r_mem).trans_lt δ_small)
  let c := extendFrom G' fun t => j (u t)
  have c_eq (t) (t_mem : t ∈ G') : c t = j (u t) := by
    obtain ⟨y, tendsto⟩ := converges t (path'.subset t_mem)
    have same : y = j (u t) := tendsto_nhds_unique
      (tendsto.mono_left (pure_le_nhdsWithin t_mem)) (tendsto_pure_nhds _ _)
    exact extendFrom_eq (subset_closure t_mem) (same ▸ tendsto)
  have c_continuous : ContinuousOn c (Icc 0 T) := continuousOn_extendFrom dense converges
  have rate (φ : V) : IntervalIntegrable (fun t => ℓ t φ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le T_pos.le]
    exact ((ContinuousLinearMap.apply ℝ ℝ φ).comp_memLp' path.rate_square).integrable one_le_two
  have eq (φ : V) :
      EqOn (fun t => ⟪c t, j φ⟫) (fun t => start φ + ∫ s in 0..t, ℓ s φ) (Icc 0 T) := by
    have primitive := intervalIntegral.continuousOn_primitive_interval' (rate φ) left_mem_uIcc
    rw [uIcc_of_le T_pos.le] at primitive
    refine Set.EqOn.of_subset_closure (fun t t_mem => ?_) (c_continuous.inner continuousOn_const)
      (continuousOn_const.add primitive) path'.subset dense
    rw [c_eq t t_mem]
    exact law t (less t_mem) φ
  have at_zero (φ : V) : ⟪c 0, j φ⟫ = start φ := by
    simpa using eq φ ⟨le_rfl, T_pos.le⟩
  refine ⟨c, ⟨c_continuous, path.rate_square, fun φ => ⟨rate φ, fun t t_mem => ?_⟩⟩, ?_, at_zero⟩
  · rw [at_zero]
    exact eq φ t_mem
  · filter_upwards [path'.all] with t t_all t_mem
    exact (c_eq t (t_all t_mem)).symm

end IsWeakPath

end MicroSimulator

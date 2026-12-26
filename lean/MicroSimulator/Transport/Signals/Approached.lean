module

public import MicroSimulator.Transport.Evolution.Limits /- limits of courses -/
public import MicroSimulator.Transport.Signals.Begun /- exists_isCarried_simple -/

/-!
# Signals in a flow of finite energy

A flow of finite energy may be as fast as is asked somewhere, and then the rate at which it carries
a signal is no bounded form. But it is a limit of bounded flows. If the flow leaves no reservoir to
run dry, neither do these, `mem_closure_supplied`: the draws are finitely many numbers, so a small
bounded flow sets them right. Signals in near flows that start alike are near,
`IsCarried.near_of_flow`, by a bound on one of the signals that knows nothing of the flow. So the
signals in the bounded flows have a limit, with their gradients, and the limit is a signal in the
limit of the flows, `exists_isCarried_moving`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

/-! ### Limits of integrals over time -/

/-- A product of two square-integrable courses can be integrated. -/
theorem integrable_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X →L[ℝ] Y →L[ℝ] ℝ) {ν : Measure ℝ} {a : ℝ → X}
    {b : ℝ → Y} (a_square : MemLp a 2 ν) (b_square : MemLp b 2 ν) :
    Integrable (fun t => B (a t) (b t)) ν := by
  refine (((a_square.integrable_norm_pow two_ne_zero).add
    (b_square.integrable_norm_pow two_ne_zero)).const_mul ‖B‖).mono'
      (B.continuous₂.comp_aestronglyMeasurable
        (a_square.aestronglyMeasurable.prodMk b_square.aestronglyMeasurable))
      (.of_forall fun t => (B.le_opNorm₂ _ _).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
  change _ ≤ ‖a t‖ ^ 2 + ‖b t‖ ^ 2
  nlinarith [sq_nonneg (‖a t‖ - ‖b t‖), sq_nonneg ‖a t‖, sq_nonneg ‖b t‖]

/-- What is near over a time is near over a part of it. -/
private theorem tendsto_part {Z : Type*} [NormedAddCommGroup Z] {ν ν' : Measure ℝ} (less : ν ≤ ν')
    {h : ℕ → ℝ → Z} {h₀ : ℝ → Z} (h_square : ∀ n, MemLp (h n) 2 ν') (h₀_square : MemLp h₀ 2 ν')
    (near : Tendsto (fun n => eLpNorm (h n - h₀) 2 ν') atTop (𝓝 0)) :
    Tendsto (fun n => ((h_square n).mono_measure less).toLp) atTop
      (𝓝 (h₀_square.mono_measure less).toLp) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds near (fun _ => bot_le) fun _ => eLpNorm_mono_measure _ less)

/-- The square of the distance of two courses. -/
private theorem norm_sub_toLp_sq {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {T : ℝ}
    {h h' : ℝ → Z} (square : MemLp h 2 (volume.restrict (Icc 0 T)))
    (square' : MemLp h' 2 (volume.restrict (Icc 0 T))) :
    ‖square.toLp - square'.toLp‖ ^ 2 = ∫ t in Icc 0 T, ‖h t - h' t‖ ^ 2 := by
  rw [← MemLp.toLp_sub, IsWeakForm.norm_toLp_sq]
  rfl

/-- **The integral of a product** of two courses varies continuously with both, in the square
mean. -/
theorem tendsto_integral_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X →L[ℝ] Y →L[ℝ] ℝ) {T : ℝ} {a : ℕ → ℝ → X}
    {a₀ : ℝ → X} {b : ℕ → ℝ → Y} {b₀ : ℝ → Y}
    (a_square : ∀ n, MemLp (a n) 2 (volume.restrict (Icc 0 T)))
    (a₀_square : MemLp a₀ 2 (volume.restrict (Icc 0 T)))
    (b_square : ∀ n, MemLp (b n) 2 (volume.restrict (Icc 0 T)))
    (b₀_square : MemLp b₀ 2 (volume.restrict (Icc 0 T)))
    (a_near : Tendsto (fun n => eLpNorm (a n - a₀) 2 (volume.restrict (Icc 0 T))) atTop (𝓝 0))
    (b_near : Tendsto (fun n => eLpNorm (b n - b₀) 2 (volume.restrict (Icc 0 T))) atTop (𝓝 0))
    {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s in 0..t, B (a n s) (b n s)) atTop (𝓝 (∫ s in 0..t, B (a₀ s) (b₀ s))) := by
  have less : volume.restrict (Ioc 0 t) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t_mem.2)) le_rfl
  have value {h : ℝ → X} {k : ℝ → Y} (h_square : MemLp h 2 (volume.restrict (Ioc 0 t)))
      (k_square : MemLp k 2 (volume.restrict (Ioc 0 t))) :
      B.lpPairing (volume.restrict (Ioc 0 t)) 2 2 h_square.toLp k_square.toLp =
        ∫ s in 0..t, B (h s) (k s) := by
    rw [ContinuousLinearMap.lpPairing_eq_integral, intervalIntegral.integral_of_le t_mem.1]
    refine integral_congr_ae ?_
    filter_upwards [h_square.coeFn_toLp, k_square.coeFn_toLp] with s first second
    rw [first, second]
  have both := ((B.lpPairing (volume.restrict (Ioc 0 t)) 2 2).continuous₂.tendsto _).comp
    ((tendsto_part less a_square a₀_square a_near).prodMk_nhds
      (tendsto_part less b_square b₀_square b_near))
  refine (both.congr fun n => ?_).trans_eq ?_
  · exact value ((a_square n).mono_measure less) ((b_square n).mono_measure less)
  · exact congrArg 𝓝 (value (a₀_square.mono_measure less) (b₀_square.mono_measure less))

/-- **Courses that get near each other have a limit**, if they do so at every time, as `j` maps
them, and in the square mean. -/
theorem exists_course_limit {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (j : V →L[ℝ] H)
    {T : ℝ} {p : ℕ → ℝ → V} (square : ∀ n, MemLp (p n) 2 (volume.restrict (Icc 0 T)))
    (continuous : ∀ n, ContinuousOn (fun t => j (p n t)) (Icc 0 T))
    (near : ∀ ε > 0, ∃ k, ∀ n ≥ k, ∀ m ≥ k, (∀ t ∈ Icc 0 T, ‖j (p n t) - j (p m t)‖ ≤ ε) ∧
      ∫ t in Icc 0 T, ‖p n t - p m t‖ ^ 2 ≤ ε ^ 2) :
    ∃ (c : ℝ → H) (q : ℝ → V), ContinuousOn c (Icc 0 T) ∧
      MemLp q 2 (volume.restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun n => j (p n t)) atTop (𝓝 (c t))) ∧
      Tendsto (fun n => eLpNorm (p n - q) 2 (volume.restrict (Icc 0 T))) atTop (𝓝 0) ∧
      ∀ᵐ t, t ∈ Icc 0 T → j (q t) = c t ∧
        ∃ ns : ℕ → ℕ, Tendsto (fun k => p (ns k) t) atTop (𝓝 (q t)) := by
  let P (n : ℕ) : Lp V 2 (volume.restrict (Icc 0 T)) := (square n).toLp
  obtain ⟨P₀, P_tendsto⟩ : ∃ P₀, Tendsto P atTop (𝓝 P₀) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε ε_pos => ?_)
    obtain ⟨k, near⟩ := near (ε / 2) (by positivity)
    refine ⟨k, fun n n_ge m m_ge => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (abs_le_of_sq_le_sq' ?_ (by positivity) |>.2) (half_lt_self ε_pos)
    exact (norm_sub_toLp_sq (square n) (square m)).trans_le (near n n_ge m m_ge).2
  have uniform : UniformCauchySeqOn (fun n t => j (p n t)) atTop (Icc 0 T) := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε ε_pos => ?_
    obtain ⟨k, near⟩ := near (ε / 2) (by positivity)
    refine ⟨k, fun n n_ge m m_ge t t_mem => ?_⟩
    rw [dist_eq_norm]
    exact ((near n n_ge m m_ge).1 t t_mem).trans_lt (half_lt_self ε_pos)
  have limit (t : ℝ) (t_mem : t ∈ Icc 0 T) :
      ∃ y, Tendsto (fun n => j (p n t)) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (uniform.cauchySeq t_mem)
  choose! c c_limit using limit
  obtain ⟨ns, ns_mono, ae⟩ := (tendstoInMeasure_of_tendsto_Lp P_tendsto).exists_seq_tendsto_ae
  refine ⟨c, P₀, (uniform.tendstoUniformlyOn_of_tendsto c_limit).continuousOn
    (.of_forall continuous), Lp.memLp P₀, c_limit, ?_, ?_⟩
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp P_tendsto).congr fun n => ?_
    exact eLpNorm_congr_ae ((square n).coeFn_toLp.sub .rfl)
  · rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae, ae_all_iff.mpr fun k => (square (ns k)).coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with t tendsto same t_mem
    have reached : Tendsto (fun k => p (ns k) t) atTop (𝓝 (P₀ t)) := tendsto.congr same
    exact ⟨tendsto_nhds_unique ((j.continuous.tendsto _).comp reached)
      ((c_limit t t_mem).comp ns_mono.tendsto_atTop), ns, reached⟩

namespace Device

variable {σ : Type*} {device : Device σ} {level : ℝ → σ → ℝ}
  {D : ℝ → Lp ℝ ⊤ device.volume} {v T α β : ℝ} {u u' : ℝ → device.Flow}
  {p p' : ℝ → device.SoluteField} {g : ℝ → Lp ℝ 2 device.volume}

/-! ### Near flows -/

/-- **Signals in near flows are near**, with their gradients, if they start alike and the same is
made of them. -/
theorem IsCarried.near_of_flow (signal : device.IsCarried level D v u T p g)
    (signal' : device.IsCarried level D v u' T p' g) (diffuses : device.Diffuses (Icc 0 T) D α β)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (start : (p 0).fst = (p' 0).fst) {M : ℝ} (M_nonneg : 0 ≤ M)
    (p'_le : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p' t).fst x| ≤ M) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    ‖(p t).fst - (p' t).fst‖ ^ 2 + α * ∫ s in 0..t, ‖p s - p' s‖ ^ 2 ≤
      (M * ‖device.stir‖) ^ 2 / α * Real.exp (2 * α * T) *
        ∫ s in Icc 0 T, ‖u s - u' s‖ ^ 2 := by
  have near := signal.sq_norm_sub_le signal' diffuses diffuses v_nonneg u_square u'_square
    g_square g_square M_nonneg p'_le t t_mem
  simp only [start, sub_self, norm_zero, zero_add, zero_mul, add_zero, ← mul_assoc,
    mul_pow _ ‖_‖] at near
  rw [integral_const_mul, zero_pow two_ne_zero, zero_add] at near
  refine near.trans ?_
  have α_pos := diffuses.pos
  have : 0 ≤ ∫ s in Icc 0 T, ‖u s - u' s‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left t_mem.2 (by positivity))) (by positivity)).trans_eq ?_
  ring

/-! ### The limit -/

variable [IsFiniteMeasure device.volume]

omit [IsFiniteMeasure device.volume] in
/-- **The limit of the courses.** Signals in flows that get near each other have a limit `q`, which
is continuous, and to which they come near at each time and with their gradients. -/
private theorem exists_limit {u : ℕ → ℝ → device.Flow} {u₀ : ℝ → device.Flow}
    {p : ℕ → ℝ → device.SoluteField} (T_pos : 0 < T) (diffuses : device.Diffuses (Icc 0 T) D α β)
    (v_nonneg : 0 ≤ v) (signal : ∀ n, device.IsCarried level D v (u n) T (p n) g)
    (u_square : ∀ n, MemLp (u n) 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u₀_square : MemLp u₀ 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_near : Tendsto (fun n => eLpNorm (u n - u₀) 2 (MeasureTheory.volume.restrict (Icc 0 T)))
      atTop (𝓝 0))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {x : Lp ℝ 2 device.volume}
    (start : ∀ n, (p n 0).fst = x) {M : ℝ} (M_nonneg : 0 ≤ M)
    (p_le : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂device.volume, |(p n t).fst y| ≤ M) :
    ∃ q : ℝ → device.SoluteField, ContinuousOn (fun t => (q t).fst) (Icc 0 T) ∧
      MemLp q 2 (MeasureTheory.volume.restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun n => (p n t).fst) atTop (𝓝 (q t).fst)) ∧
      Tendsto (fun n => eLpNorm (p n - q) 2 (MeasureTheory.volume.restrict (Icc 0 T))) atTop
        (𝓝 0) ∧
      ∀ᵐ t, t ∈ Icc 0 T → q t ∈ device.solutes (level t) := by
  -- how near they are to each other
  have α_pos := diffuses.pos
  let C : ℝ := (M * ‖device.stir‖) ^ 2 / α * Real.exp (2 * α * T)
  have C_nonneg : 0 ≤ C := by positivity
  have flows (ε : ℝ) (ε_pos : 0 < ε) : ∃ k, ∀ n ≥ k, ∀ m ≥ k,
      C * ∫ s in Icc 0 T, ‖u n s - u m s‖ ^ 2 ≤ ε := by
    have tendsto : Tendsto (fun n => (u_square n).toLp) atTop (𝓝 u₀_square.toLp) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr u_near
    obtain ⟨k, near⟩ := Metric.cauchySeq_iff.mp tendsto.cauchySeq √(ε / (C + 1)) (by positivity)
    refine ⟨k, fun n n_ge m m_ge => ?_⟩
    have less := near n n_ge m m_ge
    rw [dist_eq_norm, Real.lt_sqrt (norm_nonneg _), norm_sub_toLp_sq,
      lt_div_iff₀ (by positivity)] at less
    have := integral_nonneg (μ := MeasureTheory.volume.restrict (Icc 0 T))
      fun s => sq_nonneg ‖u n s - u m s‖
    linarith
  obtain ⟨c, q, c_continuous, q_square, c_limit, p_near, both⟩ := exists_course_limit
    device.fieldValue (fun n => (signal n).square_integrable) (fun n => (signal n).continuousOn)
    fun ε ε_pos => by
      obtain ⟨k, near⟩ := flows (min 1 α * ε ^ 2) (by positivity)
      refine ⟨k, fun n n_ge m m_ge => ?_⟩
      have apart (t : ℝ) (t_mem : t ∈ Icc 0 T) :=
        ((signal n).near_of_flow (signal m) diffuses v_nonneg (u_square n) (u_square m) g_square
          ((start n).trans (start m).symm) M_nonneg (p_le m) t_mem).trans (near n n_ge m m_ge)
      refine ⟨fun t t_mem => ?_, ?_⟩
      · have steep := mul_nonneg α_pos.le (intervalIntegral.integral_nonneg (f := fun s =>
          ‖p n s - p m s‖ ^ 2) (μ := MeasureTheory.volume) t_mem.1 fun _ _ => sq_nonneg _)
        have less := mul_le_mul_of_nonneg_right (min_le_left 1 α) (sq_nonneg ε)
        refine abs_le_of_sq_le_sq' (a := ‖(p n t).fst - (p m t).fst‖) ?_ ε_pos.le |>.2
        linarith [apart t t_mem]
      · have last := apart T ⟨T_pos.le, le_rfl⟩
        have less := mul_le_mul_of_nonneg_right (min_le_right 1 α) (sq_nonneg ε)
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le T_pos.le]
        refine le_of_mul_le_mul_left ?_ α_pos
        linarith [sq_nonneg ‖(p n T).fst - (p m T).fst‖]
  let q' (t : ℝ) : device.SoluteField := WithLp.toLp 2 (c t, (q t).snd)
  have q_eq : ∀ᵐ t, t ∈ Icc 0 T → q t = q' t := by
    filter_upwards [both] with t both t_mem
    exact (WithLp.equiv 2 _).injective (Prod.ext (both t_mem).1 rfl)
  have q_same : q =ᵐ[MeasureTheory.volume.restrict (Icc 0 T)] q' :=
    (ae_restrict_iff' measurableSet_Icc).mpr q_eq
  refine ⟨q', c_continuous, q_square.ae_eq q_same, c_limit, p_near.congr fun n =>
    eLpNorm_congr_ae (.sub .rfl q_same), ?_⟩
  filter_upwards [both, q_eq, ae_all_iff.mpr fun n => (signal n).mem] with t both same inside t_mem
  obtain ⟨-, ns, tendsto⟩ := both t_mem
  rw [← same t_mem]
  exact isClosed_closure.mem_of_tendsto tendsto (.of_forall fun k => inside (ns k) t_mem)

omit [IsFiniteMeasure device.volume] in
/-- **What a flow and diffusion do to a signal**, tested with a smooth field, is a product of the
flow and the signal, and one of the diffusivity and the signal. -/
private theorem exists_rate_eq (v : ℝ) {φ : ℝ³ → ℝ} (test : device.IsTestSolute 0 φ) :
    ∃ (carried : device.Flow →L[ℝ] device.SoluteField →L[ℝ] ℝ)
      (rest : Lp ℝ ⊤ device.volume × ℝ →L[ℝ] device.SoluteField →L[ℝ] ℝ),
      ∀ (u : device.Flow) (D : Lp ℝ ⊤ device.volume) (c : device.SoluteField),
        (∫ x, ⟪c.fst x • u.1 x - D x • c.snd x, ∇ φ x⟫ ∂device.volume) -
          v * (∫ x, c.fst x * φ x ∂device.volume) -
            (∫ x, device.overflow u.1 x * (c.fst x * φ x) ∂device.volume) =
              carried u c + rest (D, 1) c := by
  have steep : MemLp (∇ φ) ⊤ device.volume := by
    obtain ⟨S, le⟩ := ((test.compact.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (map_zero _)).exists_bound_of_continuous
        (contDiff_gradient test.smooth).continuous
    exact memLp_top_of_bound (contDiff_gradient test.smooth).continuous.aestronglyMeasurable S
      (.of_forall le)
  have limited : MemLp φ ⊤ device.volume := by
    obtain ⟨B, le⟩ := test.compact.exists_bound_of_continuous test.smooth.continuous
    exact memLp_top_of_bound test.smooth.continuous.aestronglyMeasurable B (.of_forall le)
  let scaled := device.carry limited.toLp
  have scaled_eq (f : Lp ℝ 2 device.volume) (c : device.SoluteField) :
      ⟪f, scaled c.fst⟫ = ∫ x, f x * (c.fst x * φ x) ∂device.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [device.coeFn_carry limited.toLp c.fst, limited.coeFn_toLp] with x one two
    rw [one, two]
    exact mul_comm _ _
  let carried : device.Flow →L[ℝ] device.SoluteField →L[ℝ] ℝ :=
    (pairing _).bilinearComp (Submodule.subtypeL _)
      ((device.carry steep.toLp).comp device.fieldValue) +
        (pairing _).bilinearComp (device.draw.comp (Submodule.subtypeL _))
          (scaled.comp device.fieldValue)
  let spreading : Lp ℝ ⊤ device.volume →L[ℝ] device.SoluteField →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ (pairing _ test.pair.snd)).comp
      (device.dim.bilinearComp (.id ℝ _) device.fieldSlope)
  let lost : ℝ →L[ℝ] device.SoluteField →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight
    (v • (pairing _ test.pair.fst).comp device.fieldValue +
      (pairing _ device.renewal).comp (scaled.comp device.fieldValue))
  let rest := -(spreading.comp (.fst ℝ _ _) + lost.comp (.snd ℝ _ _))
  refine ⟨carried, rest, fun u D c => ?_⟩
  have product : ⟪u.1, device.carry steep.toLp c.fst⟫ =
      ∫ x, ⟪c.fst x • u.1 x, ∇ φ x⟫ ∂device.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [device.coeFn_carry steep.toLp c.fst, steep.coeFn_toLp] with x first second
    rw [first, second, real_inner_smul_left, real_inner_smul_right]
  have integrable : Integrable (fun x => ⟪c.fst x • u.1 x, ∇ φ x⟫) device.volume := by
    refine (L2.integrable_inner u.1 (device.carry steep.toLp c.fst)).congr ?_
    filter_upwards [device.coeFn_carry steep.toLp c.fst, steep.coeFn_toLp] with x first second
    rw [first, second, real_inner_smul_left, real_inner_smul_right]
  have slowed : (fun x => ⟪device.dim D c.snd x, test.pair.snd x⟫) =ᵐ[device.volume]
      fun x => ⟪D x • c.snd x, ∇ φ x⟫ := by
    filter_upwards [test.memLp_gradient.coeFn_toLp, coeFn_dim D c.snd] with x same product
    rw [product]
    exact congrArg (⟪D x • c.snd x, ·⟫) same
  have integrable' : Integrable (fun x => ⟪D x • c.snd x, ∇ φ x⟫) device.volume :=
    (L2.integrable_inner _ _).congr slowed
  have spreads : ∫ x, ⟪D x • c.snd x, ∇ φ x⟫ ∂device.volume = ⟪device.dim D c.snd, test.pair.snd⟫ :=
    (integral_congr_ae slowed).symm.trans (L2.inner_def _ _).symm
  simp only [inner_sub_left]
  rw [integral_sub integrable integrable', ← product, spreads, ← test.inner_pair, ← scaled_eq,
    overflow, inner_sub_left]
  change _ = ⟪u.1, device.carry steep.toLp c.fst⟫ + ⟪device.draw u.1, scaled c.fst⟫ +
    -(⟪test.pair.snd, device.dim D c.snd⟫ + (1 : ℝ) * (v * ⟪test.pair.fst, c.fst⟫ +
      ⟪device.renewal, scaled c.fst⟫))
  rw [real_inner_comm test.pair.snd, real_inner_comm test.pair.fst]
  ring

/-- **The limit of signals in near flows is a signal in the limit of the flows.** -/
theorem exists_isCarried_of_tendsto {u : ℕ → ℝ → device.Flow} {u₀ : ℝ → device.Flow}
    {p : ℕ → ℝ → device.SoluteField} (T_pos : 0 < T) (diffuses : device.Diffuses (Icc 0 T) D α β)
    (v_nonneg : 0 ≤ v) (signal : ∀ n, device.IsCarried level D v (u n) T (p n) g)
    (u_square : ∀ n, MemLp (u n) 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u₀_square : MemLp u₀ 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_near : Tendsto (fun n => eLpNorm (u n - u₀) 2 (MeasureTheory.volume.restrict (Icc 0 T)))
      atTop (𝓝 0))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {x : Lp ℝ 2 device.volume}
    (start : ∀ n, (p n 0).fst = x) {M : ℝ} (M_nonneg : 0 ≤ M)
    (p_le : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂device.volume, |(p n t).fst y| ≤ M)
    (supplies : ∀ t ∈ Icc 0 T, device.Supplies (u₀ t).1) :
    ∃ q, device.IsCarried level D v u₀ T q g ∧ (q 0).fst = x := by
  obtain ⟨q, q_continuous, q_square, q_limit, p_near, q_mem⟩ := exists_limit T_pos diffuses v_nonneg
    signal u_square u₀_square u_near g_square start M_nonneg p_le
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_pos.le⟩
  have start_eq : (q 0).fst = x :=
    tendsto_nhds_unique (q_limit 0 zero_mem) (by simp only [start]; exact tendsto_const_nhds)
  refine ⟨q, ⟨q_continuous, ⟨M, fun t t_mem => (isClosed_abs_le M).mem_of_tendsto
    (q_limit t t_mem) (.of_forall fun n => p_le n t t_mem)⟩, q_square, q_mem, supplies,
    fun φ test => ?_⟩, start_eq⟩
  obtain ⟨carried, rest, rate_eq⟩ := exists_rate_eq (device := device) v test
  have g_integrable : IntervalIntegrable (fun t => ∫ x, g t x * φ x ∂device.volume)
      MeasureTheory.volume 0 T := by
    simp only [← test.inner_pair]
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le T_pos.le).mpr ?_
    exact ((((innerSL ℝ).flip test.pair.fst)).comp_memLp' g_square).integrable one_le_two
  let clock := MeasureTheory.volume.restrict (Icc 0 T)
  have product {X : Type _} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (B : X →L[ℝ] device.SoluteField →L[ℝ] ℝ) {a : ℝ → X} {c : ℝ → device.SoluteField}
      (a_square : MemLp a 2 clock) (c_square : MemLp c 2 clock) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      IntervalIntegrable (fun t => B (a t) (c t)) MeasureTheory.volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le T_pos.le).mpr
      (integrable_apply B a_square c_square)).mono_set
        (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_pos.le]))
  have one : MemLp (fun t => (D t, (1 : ℝ))) 2 clock :=
    .of_bound (diffuses.measurable.prodMk aestronglyMeasurable_const) (max β ‖(1 : ℝ)‖)
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t t_mem =>
        max_le_max_right _ (diffuses.le t t_mem)))
  have whole : T ∈ Icc 0 T := ⟨T_pos.le, le_rfl⟩
  have total {u : ℝ → device.Flow} {c : ℝ → device.SoluteField} (u_square : MemLp u 2 clock)
      (c_square : MemLp c 2 clock) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      ∫ s in 0..t, (carried (u s) (c s) + rest (D s, 1) (c s) + ∫ x, g s x * φ x ∂device.volume) =
        (∫ s in 0..t, carried (u s) (c s)) + (∫ s in 0..t, rest (D s, 1) (c s)) +
          ∫ s in 0..t, ∫ x, g s x * φ x ∂device.volume := by
    rw [intervalIntegral.integral_add ((product carried u_square c_square t_mem).add
      (product rest one c_square t_mem)) (g_integrable.mono_set
        (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_pos.le]))),
      intervalIntegral.integral_add (product carried u_square c_square t_mem)
        (product rest one c_square t_mem)]
  simp only [rate_eq]
  refine ⟨((product carried u₀_square q_square whole).add
    (product rest one q_square whole)).add g_integrable, fun t t_mem => ?_⟩
  have value (s : ℝ) (s_mem : s ∈ Icc 0 T) : Tendsto
      (fun n => ∫ x, (p n s).fst x * φ x ∂device.volume) atTop
        (𝓝 (∫ x, (q s).fst x * φ x ∂device.volume)) := by
    simp only [← test.inner_pair]
    exact (q_limit s s_mem).inner tendsto_const_nhds
  refine tendsto_nhds_unique (value t t_mem) ?_
  have made := (value 0 zero_mem).add (((tendsto_integral_apply carried u_square u₀_square
    (fun n => (signal n).square_integrable) q_square u_near p_near t_mem).add
      (tendsto_integral_apply rest (a := fun _ t => (D t, 1)) (fun _ => one) one
        (fun n => (signal n).square_integrable) q_square (by simp) p_near t_mem)).add_const
          (∫ s in 0..t, ∫ x, g s x * φ x ∂device.volume))
  rw [total u₀_square q_square t_mem]
  refine made.congr fun n => ?_
  have law := ((signal n).weak φ test).eq t t_mem
  simp only [rate_eq] at law
  rw [law, total (u_square n) (signal n).square_integrable t_mem]

/-! ### Flows that leave no reservoir to run dry -/

omit [IsFiniteMeasure device.volume] in
/-- **Every flow that leaves no reservoir to run dry is a limit** of bounded flows that do the
same. -/
theorem mem_closure_supplied {u : device.Flow} (supplies : device.Supplies u.1) :
    u ∈ closure (device.toFlow '' {b | device.Supplies b.1}) := by
  -- what the ports of each reservoir take in a flow, as finitely many numbers
  let taken : Lp ℝ³ 2 device.volume →L[ℝ] device.reservoirs.held → ℝ :=
    .pi fun j => innerSL ℝ (device.plug j).snd
  have draw_congr {a b : Lp ℝ³ 2 device.volume} (same : taken a = taken b) :
      device.draw a = device.draw b := by
    rw [draw_eq, draw_eq]
    refine Finset.sum_congr rfl fun j j_mem => ?_
    have : ⟪(device.plug j).snd, a⟫ = ⟪(device.plug j).snd, b⟫ := congrFun same ⟨j, j_mem⟩
    rw [drawnFrom, drawnFrom, this]
  let some := taken.comp device.boundedFlows.subtypeL
  obtain ⟨b, b_mem, b_near⟩ := mem_closure_iff_seq_limit.mp u.2
  -- bounded flows take whatever this one takes
  have inside : taken u.1 ∈ some.toLinearMap.range := by
    refine (Submodule.closed_of_finiteDimensional _).mem_of_tendsto
      ((taken.continuous.tendsto _).comp b_near) (.of_forall fun n => ⟨⟨b n, b_mem n⟩, rfl⟩)
  obtain ⟨back, back_eq⟩ := some.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    some.toLinearMap.range_rangeRestrict
  have back_continuous : Continuous back := back.continuous_of_finiteDimensional
  -- so a bounded flow sets right what one that is near takes too much or too little
  let gap (n : ℕ) : some.toLinearMap.range :=
    ⟨taken u.1, inside⟩ - some.toLinearMap.rangeRestrict ⟨b n, b_mem n⟩
  let b' (n : ℕ) : device.boundedFlows := ⟨b n, b_mem n⟩ + back (gap n)
  have b'_taken (n : ℕ) : taken (b' n).1 = taken u.1 := by
    have right : some.toLinearMap.rangeRestrict (back (gap n)) = gap n :=
      LinearMap.congr_fun back_eq (gap n)
    have right : taken (back (gap n)).1 = taken u.1 - taken (b n) := congrArg Subtype.val right
    change taken (b n + (back (gap n)).1) = _
    rw [map_add, right, add_sub_cancel]
  have gap_near : Tendsto gap atTop (𝓝 0) := by
    refine tendsto_subtype_rng.mpr ?_
    have near := ((taken.continuous.tendsto _).comp b_near).const_sub (taken u.1)
    rw [sub_self] at near
    exact near
  have b'_near : Tendsto (fun n => device.toFlow (b' n)) atTop (𝓝 u) := by
    refine tendsto_subtype_rng.mpr ?_
    have small := (continuous_subtype_val.tendsto _).comp
      ((back_continuous.tendsto _).comp gap_near)
    rw [map_zero] at small
    have both := b_near.add small
    rw [ZeroMemClass.coe_zero, add_zero] at both
    exact both
  refine mem_closure_of_tendsto b'_near (.of_forall fun n => ⟨b' n, ⟨supplies.apart, ?_⟩, rfl⟩)
  rw [overflow, draw_congr (b'_taken n)]
  exact supplies.overflow_nonneg

omit [IsFiniteMeasure device.volume] in
/-- **So is every course of such flows**, in the square mean, of courses that take finitely many
values. -/
theorem exists_simple_supplied {u : ℝ → device.Flow} (T_nonneg : 0 ≤ T)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (supplies : ∀ t ∈ Icc 0 T, device.Supplies (u t).1) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ b : SimpleFunc ℝ device.boundedFlows, (∀ t, device.Supplies (b t).1) ∧
      eLpNorm (fun s => device.toFlow (b s) - u s) 2 (MeasureTheory.volume.restrict (Icc 0 T)) ≤
        .ofReal ε := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have fields : SecondCountableTopology (Lp ℝ³ 2 device.volume) := inferInstance
  have flows : SecondCountableTopology device.Flow := inferInstance
  borelize ↥device.Flow
  let s : Set device.Flow := device.toFlow '' {b | device.Supplies b.1}
  have zero_mem : (0 : device.Flow) ∈ s := by
    refine ⟨0, ⟨(supplies 0 ⟨le_rfl, T_nonneg⟩).apart, ?_⟩, map_zero _⟩
    change 0 ≤ device.renewal - device.draw 0
    rw [map_zero, sub_zero]
    exact renewal_nonneg
  let f := u_square.aestronglyMeasurable.mk u
  have f_eq : u =ᵐ[MeasureTheory.volume.restrict (Icc 0 T)] f :=
    u_square.aestronglyMeasurable.ae_eq_mk
  have f_measurable : Measurable f := u_square.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have near := SimpleFunc.tendsto_approxOn_Lp_eLpNorm f_measurable zero_mem
    ENNReal.ofNat_ne_top (μ := MeasureTheory.volume.restrict (Icc 0 T)) (p := 2) (by
      filter_upwards [f_eq, ae_restrict_mem measurableSet_Icc] with t same t_mem
      exact same ▸ mem_closure_supplied (supplies t t_mem)) (by
      simpa using (u_square.ae_eq f_eq).eLpNorm_lt_top)
  obtain ⟨n, le⟩ := (near.eventually_le_const (ENNReal.ofReal_pos.mpr ε_pos)).exists
  let a := SimpleFunc.approxOn f f_measurable s 0 zero_mem n
  have each (x : device.Flow) : ∃ b : device.boundedFlows, x ∈ s →
      device.Supplies b.1 ∧ device.toFlow b = x := by
    by_cases x_mem : x ∈ s
    · obtain ⟨b, b_mem, same⟩ := x_mem
      exact ⟨b, fun _ => ⟨b_mem, same⟩⟩
    · exact ⟨0, fun mem => absurd mem x_mem⟩
  choose pick picked using each
  have a_mem (t : ℝ) : a t ∈ s := SimpleFunc.approxOn_mem f_measurable zero_mem n t
  refine ⟨a.map pick, fun t => (picked _ (a_mem t)).1, le_of_eq_of_le (eLpNorm_congr_ae ?_) le⟩
  filter_upwards [f_eq] with t same
  rw [SimpleFunc.map_apply, (picked _ (a_mem t)).2, same]
  rfl

/-- **There is a signal from every bounded start**, in every flow of finite energy that leaves no
reservoir to run dry, where a field moves with the levels of the ports. -/
theorem exists_isCarried_moving {u : ℝ → device.Flow} {held : ℝ → device.SoluteField}
    {rate : ℝ → Lp ℝ 2 device.volume} {K : ℝ} (moving : device.IsMoving level held rate K)
    (T_pos : 0 < T)
    (bounded : Bornology.IsBounded device.Ω) (diffuses : device.Diffuses (Icc 0 T) D α β)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (supplies : ∀ t ∈ Icc 0 T, device.Supplies (u t).1)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {x : Lp ℝ 2 device.volume}
    {N G : ℝ} (level_le : ∀ t ∈ Ioo 0 T, ∀ i, |level t i| ≤ N)
    (start_le : ∀ᵐ y ∂device.volume, |x y| ≤ N)
    (g_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ᵐ y ∂device.volume, |g t y| ≤ G) :
    ∃ p, device.IsCarried level D v u T p g ∧ (p 0).fst = x := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose b b_supplies b_near using fun n =>
    exists_simple_supplied T_pos.le u_square supplies (by positivity : 0 < ε n)
  choose p signal start p_le using fun n => exists_isCarried_simple moving T_pos bounded diffuses
    v_nonneg (b n) (b_supplies n) g_square (abs_nonneg N) (abs_nonneg G)
    (fun t t_mem i => (level_le t t_mem i).trans (le_abs_self N))
    (start_le.mono fun _ le => le.trans (le_abs_self N))
    (g_le.mono fun _ le t_mem => (le t_mem).mono fun _ le => le.trans (le_abs_self G))
  refine exists_isCarried_of_tendsto T_pos diffuses v_nonneg signal
    (fun n => ((b n).map device.toFlow).memLp_of_isFiniteMeasure 2 _) u_square ?_ g_square start
      (by positivity) p_le supplies
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) b_near
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat

end Device

end MicroSimulator

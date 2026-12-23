module

public import MicroSimulator.Integrates /- le_mul_exp_of_le_integral -/
public import Mathlib.MeasureTheory.Integral.DominatedConvergence /- continuity of integrals -/
public import Mathlib.Topology.ContinuousMap.Compact /- the norm of C([0, T], E) -/
public import Mathlib.Topology.MetricSpace.Contracting /- fixed points of contractions -/

/-!
# What spreads and reacts

Let `S t` be what spreading alone makes of a state after the time `t`, and let `F t y` be the rate
at which the state `y` reacts at the time `t`. What reacted at the time `s` has spread for the time
`t - s` since, so the state at the time `t` is

  `y(t) = S(t) y₀ + ∫₀ᵗ S(t - s) F(s, y(s)) ds`.

`IsMild` states this equation, which is due to Duhamel. It asks for no derivative in space, and the
states can be the members of any complete normed space.

If spreading increases no norm and `F` is Lipschitz in the state, the equation has a solution for
every start, `exists_isMild`, for as long as one likes. Two solutions move apart no faster than
`exp(K t)`, `IsMild.norm_sub_le`, so that there is one solution for each start, and it depends
continuously on the start. The rate may jump in time, as it does when it depends on other cells.

The solution is found as the limit of iteration. In the norm `sup exp(-μ t) ‖y(t)‖` with `μ` larger
than twice the Lipschitz constant, putting one guess into the right-hand side halves the distance to
the solution.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Spreading**: a family of linear operators that increases no norm and is continuous in time. -/
structure IsSpreading (S : ℝ → E →L[ℝ] E) : Prop where
  /-- no norm increases -/
  norm_le : ∀ t x, ‖S t x‖ ≤ ‖x‖
  /-- what becomes of a state is continuous in time -/
  continuous : ∀ x, Continuous fun t => S t x

/-- **A reaction**: a rate that is Lipschitz in the state, and bounded in time where the state is
zero. -/
structure IsReaction (F : ℝ → E → E) (K C : ℝ) : Prop where
  /-- states that are near react at near rates -/
  lipschitz : ∀ t x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖
  /-- the rate along a continuous state can be integrated -/
  measurable : ∀ y : ℝ → E, Continuous y → AEStronglyMeasurable (fun t => F t (y t)) volume
  /-- the rate at zero is bounded -/
  bounded : ∀ t, ‖F t 0‖ ≤ C

/-- **Duhamel's equation** over the times from zero to `T`: `y` starts from `y₀`, spreads by `S`,
and reacts at the rate `F`. -/
structure IsMild (S : ℝ → E →L[ℝ] E) (F : ℝ → E → E) (T : ℝ) (y₀ : E) (y : ℝ → E) : Prop where
  /-- the state is continuous in time -/
  continuousOn : ContinuousOn y (Icc 0 T)
  /-- the state is what is left of the start and of all that reacted since -/
  eq : ∀ t ∈ Icc 0 T, y t = S t y₀ + ∫ s in 0..t, S (t - s) (F s (y s))

namespace IsSpreading

variable {S : ℝ → E →L[ℝ] E} (spreading : IsSpreading S)

include spreading

/-- What becomes of a state is continuous in the time and the state together. -/
theorem continuous_pair : Continuous fun p : ℝ × E => S p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨t, x⟩ => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have bound : Tendsto (fun p : ℝ × E => ‖p.2 - x‖ + ‖S p.1 x - S t x‖) (𝓝 (t, x)) (𝓝 0) := by
    have continuous : Continuous fun p : ℝ × E => ‖p.2 - x‖ + ‖S p.1 x - S t x‖ :=
      (continuous_snd.sub continuous_const).norm.add
        (((spreading.continuous x).comp continuous_fst).sub continuous_const).norm
    simpa using continuous.tendsto (t, x)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) bound
  have split : S p.1 p.2 - S t x = S p.1 (p.2 - x) + (S p.1 x - S t x) := by
    rw [map_sub]
    abel
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add_left (spreading.norm_le _ _) _)

/-- What has spread since it reacted can be integrated. -/
theorem aestronglyMeasurable {g : ℝ → E} {μ : Measure ℝ} (measurable : AEStronglyMeasurable g μ)
    (t : ℝ) : AEStronglyMeasurable (fun s => S (t - s) (g s)) μ :=
  spreading.continuous_pair.comp_aestronglyMeasurable
    ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk measurable)

/-- What has spread since it reacted can be integrated over time. -/
theorem intervalIntegrable {g : ℝ → E} {a b : ℝ} (integrable : IntervalIntegrable g volume a b)
    (t : ℝ) : IntervalIntegrable (fun s => S (t - s) (g s)) volume a b :=
  integrable.mono_fun (spreading.aestronglyMeasurable integrable.def'.aestronglyMeasurable t)
    (.of_forall fun _ => spreading.norm_le _ _)

/-- **What reacted and has spread since is continuous in time.** -/
theorem continuousOn_integral {g : ℝ → E} {T : ℝ} (integrable : IntervalIntegrable g volume 0 T) :
    ContinuousOn (fun t => ∫ s in 0..t, S (t - s) (g s)) (Icc 0 T) := by
  intro t₀ t₀_mem
  have T_nonneg : 0 ≤ T := t₀_mem.1.trans t₀_mem.2
  -- over all times, with what is still to come left out
  have whole : ∀ t ∈ Icc 0 T, ∫ s in 0..t, S (t - s) (g s) =
      ∫ s in 0..T, (Iic t).indicator (fun s => S (t - s) (g s)) s := by
    intro t t_mem
    rw [intervalIntegral.integral_of_le t_mem.1, intervalIntegral.integral_of_le T_nonneg,
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext s
    simp only [mem_Ioc, mem_inter_iff, mem_Iic]
    exact ⟨fun h => ⟨h.2, h.1, h.2.trans t_mem.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
  refine ContinuousWithinAt.congr ?_ whole (whole t₀ t₀_mem)
  refine ContinuousAt.continuousWithinAt ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun s => ‖g s‖)
    (.of_forall fun t => ?_) (.of_forall fun t => .of_forall fun s _ => ?_) integrable.norm ?_
  · exact (spreading.aestronglyMeasurable integrable.def'.aestronglyMeasurable t).indicator
      measurableSet_Iic
  · exact (norm_indicator_le_norm_self _ _).trans (spreading.norm_le _ _)
  · have apart : ∀ᵐ s : ℝ, s ≠ t₀ := by simp [ae_iff]
    filter_upwards [apart] with s ne _
    have moving : Continuous fun t => S (t - s) (g s) :=
      (spreading.continuous (g s)).comp (continuous_id.sub continuous_const)
    rcases lt_or_gt_of_ne ne with before | after
    · refine moving.continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds before] with t t_gt
      exact (indicator_of_mem (s := Iic t) (mem_Iic.mpr (le_of_lt t_gt))
        fun s => S (t - s) (g s)).symm
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [Iio_mem_nhds after] with t t_lt
      exact (indicator_of_notMem (s := Iic t) (by simpa using t_lt) fun s => S (t - s) (g s)).symm

/-- Spreading with a loss at the rate `μ` is spreading. -/
theorem lossy {μ : ℝ} (μ_nonneg : 0 ≤ μ) :
    IsSpreading fun t => Real.exp (-(μ * max t 0)) • S t where
  norm_le t x := by
    have small : Real.exp (-(μ * max t 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg μ_nonneg (le_max_right _ _)))
    rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_of_le_one_left (norm_nonneg _) small).trans (spreading.norm_le t x)
  continuous x := by
    have := spreading.continuous x
    simp only [_root_.smul_apply]
    fun_prop

end IsSpreading

namespace IsReaction

variable {F : ℝ → E → E} {K C : ℝ} (reaction : IsReaction F K C)

include reaction

omit [NormedSpace ℝ E] in
/-- The rate grows at most linearly with the state. -/
theorem norm_le (t : ℝ) (x : E) : ‖F t x‖ ≤ K * ‖x‖ + C := by
  have := norm_add_le (F t x - F t 0) (F t 0)
  rw [sub_add_cancel] at this
  refine this.trans (add_le_add ?_ (reaction.bounded t))
  simpa using reaction.lipschitz t x 0

omit [NormedSpace ℝ E] in
/-- The rate along a state that is continuous over a stretch of time can be integrated. -/
theorem intervalIntegrable {T : ℝ} {y : ℝ → E}
    (continuous : ContinuousOn y (Icc 0 T)) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => F s (y s)) volume 0 t := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  let extended : ℝ → E := IccExtend T_nonneg ((Icc 0 T).domRestrict y)
  have extended_continuous : Continuous extended :=
    (continuousOn_iff_continuous_domRestrict.mp continuous).Icc_extend'
  have same : ∀ s ∈ Icc 0 T, extended s = y s := fun s s_mem => IccExtend_of_mem _ _ s_mem
  have dominated : IntervalIntegrable (fun s => K * ‖extended s‖ + C) volume 0 t :=
    ((continuous_const.mul extended_continuous.norm).add continuous_const).intervalIntegrable _ _
  have integrable : IntervalIntegrable (fun s => F s (extended s)) volume 0 t := by
    refine dominated.mono_fun (reaction.measurable _ extended_continuous).restrict ?_
    exact .of_forall fun s => (reaction.norm_le s _).trans (le_abs_self _)
  refine integrable.congr fun s s_mem => ?_
  rw [uIoc_of_le t_mem.1] at s_mem
  rw [same s ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩]

end IsReaction

/-- **Two solutions move apart no faster than `exp(K t)`.** -/
theorem IsMild.norm_sub_le {S : ℝ → E →L[ℝ] E} {F : ℝ → E → E} {K C T : ℝ} {y₀ z₀ : E}
    {y z : ℝ → E} (y_mild : IsMild S F T y₀ y) (z_mild : IsMild S F T z₀ z)
    (spreading : IsSpreading S) (reaction : IsReaction F K C) (K_nonneg : 0 ≤ K) :
    ∀ t ∈ Icc 0 T, ‖y t - z t‖ ≤ ‖y₀ - z₀‖ * Real.exp (K * t) := by
  rcases lt_or_ge T 0 with none | T_nonneg
  · intro t t_mem
    exact absurd (t_mem.1.trans t_mem.2) (not_le.mpr none)
  have distance := (y_mild.continuousOn.sub z_mild.continuousOn).norm
  refine le_mul_exp_of_le_integral K_nonneg (distance.intervalIntegrable_of_Icc T_nonneg)
    fun t t_mem => ?_
  have y_rate := reaction.intervalIntegrable y_mild.continuousOn t_mem
  have z_rate := reaction.intervalIntegrable z_mild.continuousOn t_mem
  have difference : y t - z t = S t (y₀ - z₀) +
      ∫ s in 0..t, S (t - s) (F s (y s) - F s (z s)) := by
    simp only [map_sub]
    rw [intervalIntegral.integral_sub (spreading.intervalIntegrable y_rate t)
      (spreading.intervalIntegrable z_rate t), y_mild.eq t t_mem, z_mild.eq t t_mem]
    abel
  rw [difference]
  refine (norm_add_le _ _).trans (add_le_add (spreading.norm_le _ _) ?_)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le t_mem.1 (.of_forall fun s _ => ?_)
    (((distance.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1).const_mul K)
  exact (spreading.norm_le _ _).trans (reaction.lipschitz s _ _)

variable [CompleteSpace E]

/-- **What spreads and reacts has a solution** from every start and for every time. -/
theorem exists_isMild {S : ℝ → E →L[ℝ] E} {F : ℝ → E → E} {K C T : ℝ} (spreading : IsSpreading S)
    (reaction : IsReaction F K C) (K_nonneg : 0 ≤ K) (T_nonneg : 0 ≤ T) (y₀ : E) :
    ∃ y, IsMild S F T y₀ y := by
  let μ : ℝ := 2 * (K + 1)
  have μ_pos : 0 < μ := by positivity
  -- the same equation for `exp(-μ t) y(t)`
  let S' : ℝ → E →L[ℝ] E := fun t => Real.exp (-(μ * max t 0)) • S t
  let G : ℝ → E → E := fun s x => Real.exp (-(μ * max s 0)) • F s (Real.exp (μ * max s 0) • x)
  have S'_spreading : IsSpreading S' := spreading.lossy μ_pos.le
  have G_reaction : IsReaction G K C := by
    have shrinks (s : ℝ) : Real.exp (-(μ * max s 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg μ_pos.le (le_max_right _ _)))
    refine ⟨fun s x y => ?_, fun y y_continuous => ?_, fun s => ?_⟩
    · simp only [G]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      refine (mul_le_mul_of_nonneg_left (reaction.lipschitz s _ _) (Real.exp_pos _).le).trans_eq ?_
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.exp_neg]
      field_simp
    · refine AEStronglyMeasurable.smul (Continuous.aestronglyMeasurable (by fun_prop))
        (reaction.measurable (fun s => Real.exp (μ * max s 0) • y s) (by fun_prop))
    · simp only [G, smul_zero]
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (shrinks s)).trans (reaction.bounded s)
  -- one step of the iteration
  have extended (y : C(Icc 0 T, E)) : ContinuousOn (IccExtend T_nonneg y) (Icc 0 T) :=
    y.continuous.Icc_extend'.continuousOn
  have rate (y : C(Icc 0 T, E)) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => G s (IccExtend T_nonneg y s)) volume 0 t :=
    G_reaction.intervalIntegrable (extended y) t_mem
  let step (y : C(Icc 0 T, E)) : C(Icc 0 T, E) :=
    ⟨(Icc 0 T).domRestrict fun t =>
        S' t y₀ + ∫ s in 0..t, S' (t - s) (G s (IccExtend T_nonneg y s)),
      continuousOn_iff_continuous_domRestrict.mp ((S'_spreading.continuous y₀).continuousOn.add
        (S'_spreading.continuousOn_integral (rate y (right_mem_Icc.mpr T_nonneg))))⟩
  have contracts : ContractingWith (1 / 2) step := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    refine (ContinuousMap.dist_le (by positivity)).mpr fun ⟨t, t_mem⟩ => ?_
    rw [dist_eq_norm]
    change ‖S' t y₀ + _ - (S' t y₀ + _)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (S'_spreading.intervalIntegrable (rate y t_mem) t)
      (S'_spreading.intervalIntegrable (rate z t_mem) t)]
    have weight : ∫ s in 0..t, K * dist y z * Real.exp (-(μ * (t - s))) ≤ 1 / 2 * dist y z := by
      have primitive : ∫ s in 0..t, Real.exp (-(μ * (t - s))) =
          (1 - Real.exp (-(μ * t))) / μ := by
        have derivative (s : ℝ) : HasDerivAt (fun s => Real.exp (-(μ * (t - s))) / μ)
            (Real.exp (-(μ * (t - s)))) s := by
          have inner : HasDerivAt (fun s => -(μ * (t - s))) μ s := by
            refine ((((hasDerivAt_id s).const_sub t).const_mul μ).neg).congr_deriv ?_
            ring
          convert inner.exp.div_const μ using 1
          field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => derivative s)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp
        ring
      rw [intervalIntegral.integral_const_mul, primitive]
      have part : K * ((1 - Real.exp (-(μ * t))) / μ) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ μ_pos]
        have := Real.exp_pos (-(μ * t))
        simp only [μ]
        nlinarith
      calc K * dist y z * ((1 - Real.exp (-(μ * t))) / μ)
          = K * ((1 - Real.exp (-(μ * t))) / μ) * dist y z := by ring
        _ ≤ 1 / 2 * dist y z := mul_le_mul_of_nonneg_right part dist_nonneg
    refine (intervalIntegral.norm_integral_le_of_norm_le t_mem.1 (.of_forall fun s s_mem => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (weight.trans_eq (by simp))
    have inside : s ∈ Icc 0 T := ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩
    rw [← map_sub]
    simp only [S', _root_.smul_apply]
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, max_eq_left (sub_nonneg.mpr s_mem.2), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (spreading.norm_le _ _).trans ((G_reaction.lipschitz s _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ K_nonneg
    rw [IccExtend_of_mem _ _ inside, IccExtend_of_mem _ _ inside, ← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _
  have : Nonempty C(Icc 0 T, E) := ⟨0⟩
  obtain ⟨w, fixed, -⟩ := contracts.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨fun t => Real.exp (μ * max t 0) • IccExtend T_nonneg w t,
    (Continuous.continuousOn ?_), fun t t_mem => ?_⟩
  · have := w.continuous.Icc_extend' (h := T_nonneg)
    fun_prop
  have value : IccExtend T_nonneg w t =
      S' t y₀ + ∫ s in 0..t, S' (t - s) (G s (IccExtend T_nonneg w s)) := by
    rw [IccExtend_of_mem _ _ t_mem]
    exact (DFunLike.congr_fun fixed ⟨t, t_mem⟩).symm
  rw [value, smul_add, ← intervalIntegral.integral_smul, max_eq_left t_mem.1]
  congr 1
  · simp only [S', _root_.smul_apply]
    rw [smul_smul, max_eq_left t_mem.1, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  · refine intervalIntegral.integral_congr fun s s_mem => ?_
    rw [uIcc_of_le t_mem.1] at s_mem
    simp only [S', G, _root_.smul_apply, map_smul]
    rw [smul_smul, smul_smul, max_eq_left s_mem.1, max_eq_left (sub_nonneg.mpr s_mem.2),
      ← Real.exp_add, ← Real.exp_add]
    have : μ * t + -(μ * s) + -(μ * (t - s)) = 0 := by ring
    rw [this, Real.exp_zero, one_smul]

end MicroSimulator

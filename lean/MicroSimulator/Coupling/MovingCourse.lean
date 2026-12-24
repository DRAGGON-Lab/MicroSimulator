module

public import MicroSimulator.Coupling.MovingColony /- MovingColony -/
public import MicroSimulator.Transport.Cutoff /- exists_isMild_of_bound -/
public import MicroSimulator.Transport.Diffusing /- Device.IsDiffusion -/

/-!
# The course of a colony whose cells share signals

A *course* of a `MovingColony` is what its signals and numbers do over a time: each number is the
integral of its rate, and each signal solves the weak equation of diffusion, with what the cells
make and take. `MovingColony.IsCourse` states this, and it is what the coupled model demands of such
a colony.

A course is the same as a solution of one equation for the contents of the colony, Duhamel's.
`IsCourse.isMild` is one direction. The other, `exists_isCourse_of_isMild`, has to find the gradient
that a course must have. A solution for the amounts tells what the cells sense at each time, and
with that known the equation of each signal is linear and has a square-integrable solution, which
has a gradient. The two agree, since the linear equation has one solution among fields with a finite
amount.

Two theorems follow. A colony has one course from each start, `IsCourse.unique`. And it has one for
as long as its contents stay bounded, `exists_isCourse`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-! ### Spreading the contents -/

section Spreading

variable {μ : Measure ℝ³} {κ J : Type*} [Fintype κ] [Fintype J]

/-- **What the contents become with no cell at work**: each signal spreads by its own `S`, and each
number falls at the rate `v`, which the reaction gives back. -/
noncomputable def spreadContents (S : κ → ℝ → AmountField μ →L[ℝ] AmountField μ) (v t : ℝ) :
    Contents μ κ J →L[ℝ] Contents μ κ J :=
  (ContinuousLinearMap.pi fun k => (S k t).comp (ContinuousLinearMap.proj k)).prodMap
    (Real.exp (-(v * max t 0)) • ContinuousLinearMap.id ℝ (J → ℝ))

variable {S : κ → ℝ → AmountField μ →L[ℝ] AmountField μ} {v : ℝ}

/-- It is a way of spreading. -/
theorem isSpreading_spreadContents (spreading : ∀ k, IsSpreading (S k)) (v_nonneg : 0 ≤ v) :
    IsSpreading (spreadContents (J := J) S v) where
  norm_le t y := by
    refine max_le ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun k => ?_
      exact ((spreading k).norm_le t _).trans (MovingColony.norm_signal_le y k)
    · have small : Real.exp (-(v * max t 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg v_nonneg (le_max_right _ _)))
      change ‖Real.exp (-(v * max t 0)) • y.2‖ ≤ ‖y‖
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) small).trans (norm_snd_le y)
  continuous y := by
    refine Continuous.prodMk (continuous_pi fun k => (spreading k).continuous _) ?_
    change Continuous fun t => Real.exp (-(v * max t 0)) • y.2
    fun_prop

/-- **Duhamel's equation for the contents** is one for each signal and each number. -/
theorem eq_spreadContents_iff (spreading : ∀ k, IsSpreading (S k)) (v_nonneg : 0 ≤ v)
    {g : ℝ → Contents μ κ J} {t : ℝ} (t_nonneg : 0 ≤ t)
    (integrable : IntervalIntegrable g volume 0 t)
    (y₀ y : Contents μ κ J) :
    y = spreadContents S v t y₀ + ∫ s in 0..t, spreadContents S v (t - s) (g s) ↔
      (∀ k, y.1 k = S k t (y₀.1 k) + ∫ s in 0..t, S k (t - s) ((g s).1 k)) ∧
      ∀ j, y.2 j = Real.exp (-(v * t)) * y₀.2 j +
        ∫ s in 0..t, Real.exp (-(v * (t - s))) * (g s).2 j := by
  have spread := (isSpreading_spreadContents (J := J) spreading v_nonneg).intervalIntegrable
    integrable t
  have signal (k : κ) : (∫ s in 0..t, spreadContents S v (t - s) (g s)).1 k =
      ∫ s in 0..t, S k (t - s) ((g s).1 k) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => AmountField μ) k).comp
      (ContinuousLinearMap.fst ℝ (κ → AmountField μ) (J → ℝ))).intervalIntegral_comp_comm
        spread).symm
  have number (j : J) : (∫ s in 0..t, spreadContents S v (t - s) (g s)).2 j =
      ∫ s in 0..t, Real.exp (-(v * (t - s))) * (g s).2 j := by
    refine (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (κ → AmountField μ) (J → ℝ))).intervalIntegral_comp_comm
        spread).symm.trans ?_
    refine intervalIntegral.integral_congr fun s s_mem => ?_
    rw [uIcc_of_le t_nonneg] at s_mem
    change Real.exp (-(v * max (t - s) 0)) * (g s).2 j = _
    rw [max_eq_left (sub_nonneg.mpr s_mem.2)]
  have number' (j : J) : (spreadContents S v t y₀).2 j = Real.exp (-(v * t)) * y₀.2 j := by
    change Real.exp (-(v * max t 0)) * y₀.2 j = _
    rw [max_eq_left t_nonneg]
  rw [Prod.ext_iff, funext_iff, funext_iff]
  refine and_congr (forall_congr' fun k => ?_) (forall_congr' fun j => ?_)
  · rw [← signal k]
    rfl
  · rw [← number j, ← number' j]
    rfl

/-- **What starts proper and is made of what is proper** is proper. -/
theorem isProper_of_eq_spreadContents {signed : J → Prop}
    (spreading : ∀ k, IsSpreading (S k)) (v_nonneg : 0 ≤ v)
    (nonneg : ∀ k t f, 0 ≤ f → 0 ≤ S k t f)
    {g : ℝ → Contents μ κ J} {t : ℝ} (t_nonneg : 0 ≤ t)
    (integrable : IntervalIntegrable g volume 0 t)
    {y₀ y : Contents μ κ J}
    (eq : y = spreadContents S v t y₀ + ∫ s in 0..t, spreadContents S v (t - s) (g s))
    (proper : IsProper signed y₀) (g_proper : ∀ s ∈ Icc 0 t, IsProper signed (g s)) :
    IsProper signed y := by
  obtain ⟨signals, numbers⟩ :=
    (eq_spreadContents_iff spreading v_nonneg t_nonneg integrable y₀ y).mp eq
  refine ⟨fun k => ?_, fun j unsigned => ?_⟩
  · rw [signals k]
    have part : IntervalIntegrable (fun s => (g s).1 k) volume 0 t :=
      let part := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => AmountField μ) k).comp
        (ContinuousLinearMap.fst ℝ (κ → AmountField μ) (J → ℝ))
      ⟨part.integrable_comp integrable.1, part.integrable_comp integrable.2⟩
    exact add_nonneg (nonneg k t _ (proper.signals k)) (integral_field_nonneg t_nonneg
      ((spreading k).intervalIntegrable part t)
      fun s s_mem => nonneg k _ _ ((g_proper s ⟨s_mem.1.le, s_mem.2⟩).signals k))
  · rw [numbers j]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (proper.numbers j unsigned))
      (intervalIntegral.integral_nonneg t_nonneg fun s s_mem =>
        mul_nonneg (Real.exp_pos _).le ((g_proper s s_mem).numbers j unsigned))

end Spreading

section Part

variable {μ : Measure ℝ³} {κ J : Type*} [Fintype κ] [Fintype J] (signed : J → Prop)

open Classical in
/-- **The proper part** of contents: without what is negative and may not be. -/
noncomputable def properPart (y : Contents μ κ J) : Contents μ κ J :=
  (y.1⁺, fun j => if signed j then y.2 j else (y.2 j)⁺)

omit [Fintype κ] [Fintype J] in
/-- It is proper. -/
theorem isProper_properPart (y : Contents μ κ J) : IsProper signed (properPart signed y) where
  signals k := posPart_nonneg (y.1 k)
  numbers j unsigned := by
    simp only [properPart, unsigned, ite_false]
    exact posPart_nonneg _

variable {signed}

omit [Fintype κ] [Fintype J] in
/-- What is proper is its own proper part. -/
theorem IsProper.properPart_eq {y : Contents μ κ J} (proper : IsProper signed y) :
    properPart signed y = y := by
  refine Prod.ext (funext fun k => posPart_eq_self.mpr (proper.signals k)) (funext fun j => ?_)
  by_cases may : signed j
  · simp [properPart, may]
  · simpa [properPart, may] using proper.numbers j may

variable (signed)

/-- Leaving out what is negative brings no contents farther apart. -/
theorem norm_properPart_sub_le (x y : Contents μ κ J) :
    ‖properPart signed x - properPart signed y‖ ≤ ‖x - y‖ := by
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · have near := lipschitzWith_posPart.norm_sub_le (x.1 k) (y.1 k)
    rw [NNReal.coe_one, one_mul] at near
    exact near.trans (MovingColony.norm_signal_le (x - y) k)
  · refine le_trans ?_ ((norm_le_pi_norm (x - y).2 j).trans (norm_snd_le (x - y)))
    by_cases may : signed j
    · simp [properPart, may]
    · have near := lipschitzWith_posPart.norm_sub_le (x.2 j) (y.2 j)
      rw [NNReal.coe_one, one_mul] at near
      simpa [properPart, may] using near

end Part

/-- What is Lipschitz on a ball varies continuously along what does and stays in the ball. -/
theorem IsLipschitzWithin.continuousOn_comp {E F X : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [TopologicalSpace X] {R : ℝ} {f : E → F} (hf : IsLipschitzWithin R f)
    {y : X → E} {s : Set X} (continuous : ContinuousOn y s) (within : ∀ t ∈ s, ‖y t‖ ≤ R) :
    ContinuousOn (fun t => f (y t)) s := by
  obtain ⟨K, K_nonneg, le⟩ := hf
  have lipschitz : LipschitzOnWith K.toNNReal f {x | ‖x‖ ≤ R} :=
    LipschitzOnWith.of_dist_le_mul fun x x_mem y y_mem => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ K_nonneg]
      exact le x y x_mem y_mem
  exact lipschitz.continuousOn.comp continuous within

/-! ### Courses -/

namespace MovingColony

variable {σ κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J] {device : Device σ}
  [IsFiniteMeasure device.volume]

/-- The contents of a colony with the signals `c` and the numbers `z`. -/
noncomputable def contents (c : κ → Lp ℝ 2 device.volume) (z : J → ℝ) :
    Contents device.volume κ J :=
  (fun k => toAmount _ (c k), z)

variable (colony : MovingColony device.volume κ ι J)

/-- **Courses** of a colony over the times from zero to `T`: the signals `p`, with their gradients,
that start from `c₀`, and the numbers `z` that start from `z₀`. -/
structure IsCourse (level : κ → σ → ℝ) (D : κ → ℝ) (T : ℝ) (c₀ : κ → Lp ℝ 2 device.volume)
    (z₀ : J → ℝ) (p : ℝ → κ → device.SoluteField) (z : ℝ → J → ℝ) : Prop where
  /-- the signals start as stated -/
  c_start : ∀ k, (p 0 k).fst = c₀ k
  /-- the numbers start as stated -/
  z_start : z 0 = z₀
  /-- no signal is negative -/
  c_nonneg : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ (p t k).fst
  /-- no number is negative that may not be -/
  z_nonneg : ∀ t ∈ Icc 0 T, ∀ j, ¬colony.signed j → 0 ≤ z t j
  /-- the numbers change at their rates -/
  numbers : ∀ j, Integrates T (fun t => z t j) fun t =>
    colony.change (colony.senses (contents (fun k => (p t k).fst) (z t))) j
  /-- the signals diffuse, and the cells change them -/
  signals : ∀ k, device.IsSignal (level k) (D k) 0 T (fun t => p t k) fun t =>
    colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst

/-! ### Where the cells sense what is known -/

omit [IsFiniteMeasure device.volume] in
/-- What the cells sense varies continuously with the contents. -/
theorem continuous_senses : Continuous colony.senses :=
  .of_isLipschitzWithin colony.isLipschitzWithin_senses

/-- **The signal rate where the contents are bounded** is Lipschitz in the signal, with one constant
for all contents, and bounded where there is no signal. -/
theorem exists_signalRate_le (p : ENNReal) [Fact (1 ≤ p)] (R : ℝ) (k : κ) :
    ∃ K C : ℝ, 0 ≤ K ∧ ∀ y : Contents device.volume κ J, ‖y‖ ≤ R →
      (∀ f g : Lp ℝ p device.volume, ‖colony.signalRate p (colony.senses y) k f -
        colony.signalRate p (colony.senses y) k g‖ ≤ K * ‖f - g‖) ∧
      ‖colony.signalRate p (colony.senses y) k 0‖ ≤ C := by
  obtain ⟨L, L_nonneg, takes_le⟩ := colony.exists_takes_le R
  obtain ⟨B, B_nonneg, breaks_le⟩ :=
    (colony.isLipschitzWithin_comp_senses colony.breaks_lipschitz R).exists_le
  obtain ⟨G, G_nonneg, gives_le⟩ :=
    (colony.isLipschitzWithin_comp_senses colony.gives_lipschitz R).exists_le
  choose N N_nonneg near_le using fun i => (colony.near_varies i).most_le R
  choose A A_nonneg around_le using fun i => (colony.around_varies i).most_le R
  choose Φ Φ_nonneg field_le using fun i =>
    ((colony.near_varies i).isLipschitzWithin_field (μ := device.volume) p R).exists_le
  refine ⟨∑ i, (L * N i + B * A i), ∑ i, G * Φ i, Finset.sum_nonneg fun i _ => add_nonneg
      (mul_nonneg L_nonneg (N_nonneg i)) (mul_nonneg B_nonneg (A_nonneg i)),
    fun y y_le => ⟨fun f g => ?_, ?_⟩⟩
  · unfold signalRate
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    have numbers_le : ‖y.2‖ ≤ R := (norm_snd_le y).trans y_le
    have read_nonneg : 0 ≤ (colony.senses y).1 i k := norm_nonneg _
    have share_nonneg : 0 ≤ colony.takes (colony.senses y) i k / (colony.senses y).1 i k :=
      div_nonneg (le_max_right _ _) read_nonneg
    have share_le : colony.takes (colony.senses y) i k / (colony.senses y).1 i k ≤ L :=
      div_le_of_le_mul₀ read_nonneg L_nonneg (takes_le y y_le i k)
    have broken_le : ‖colony.breaks (colony.senses y) i k‖ ≤ B :=
      ((norm_le_pi_norm (colony.breaks (colony.senses y) i) k).trans
        (norm_le_pi_norm (colony.breaks (colony.senses y)) i)).trans (breaks_le y y_le)
    have split (weight weight' : Weight device.volume) (a b' c : ℝ) :
        a • weight.field p - b' • weight.weigh p f - c • weight'.weigh p f -
          (a • weight.field p - b' • weight.weigh p g - c • weight'.weigh p g) =
        -(b' • weight.weigh p (f - g) + c • weight'.weigh p (f - g)) := by
      rw [map_sub, map_sub]
      module
    rw [split, norm_neg, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg share_nonneg, mul_assoc]
      exact mul_le_mul share_le (((colony.near (colony.senses y).2 i).norm_weigh_le p _).trans
        (mul_le_mul_of_nonneg_right (near_le i _ numbers_le) (norm_nonneg _))) (norm_nonneg _)
        L_nonneg
    · rw [norm_smul, mul_assoc]
      exact mul_le_mul broken_le (((colony.around (colony.senses y).2 i).norm_weigh_le p _).trans
        (mul_le_mul_of_nonneg_right (around_le i _ numbers_le) (norm_nonneg _))) (norm_nonneg _)
        B_nonneg
  · unfold signalRate
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [map_zero, map_zero, smul_zero, smul_zero, sub_zero, sub_zero, norm_smul]
    refine mul_le_mul ?_ (field_le i _ ((norm_snd_le y).trans y_le)) (norm_nonneg _) G_nonneg
    have one := ((norm_le_pi_norm (colony.gives (colony.senses y) i) k).trans
        (norm_le_pi_norm (colony.gives (colony.senses y)) i)).trans (gives_le y y_le)
    unfold releases
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans one) G_nonneg

/-- The signal rate along what the cells sense can be measured in time. -/
theorem aestronglyMeasurable_signalRate (p : ENNReal) [Fact (1 ≤ p)] (k : κ) {ν : Measure ℝ}
    {s : ℝ → Senses κ ι J} (s_measurable : AEMeasurable s ν) {f : ℝ → Lp ℝ p device.volume}
    (f_measurable : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun t => colony.signalRate p (s t) k (f t)) ν := by
  have entry {g : Senses κ ι J → ι → κ → ℝ} (continuous : Continuous g) (i : ι) :
      AEMeasurable (fun t => g (s t) i k) ν :=
    ((continuous_apply k).comp ((continuous_apply i).comp continuous)).measurable.comp_aemeasurable
      s_measurable
  have gives (i : ι) := entry colony.gives_lipschitz.continuous i
  have numbers : AEMeasurable (fun t => (s t).2) ν := s_measurable.snd
  unfold signalRate
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => .sub (.sub ?_ ?_) ?_
  · exact ((gives i).max aemeasurable_const).aestronglyMeasurable.smul
      ((colony.near_varies i).continuous_field p |>.comp_aestronglyMeasurable
        numbers.aestronglyMeasurable)
  · exact (((gives i).neg.max aemeasurable_const).div
      (entry continuous_fst i)).aestronglyMeasurable.smul
        (((colony.near_varies i).continuous_weigh p).comp_aestronglyMeasurable
          (numbers.aestronglyMeasurable.prodMk f_measurable))
  · exact (entry colony.breaks_lipschitz.continuous i).aestronglyMeasurable.smul
      (((colony.around_varies i).continuous_weigh p).comp_aestronglyMeasurable
        (numbers.aestronglyMeasurable.prodMk f_measurable))

/-- **The signal rate is a reaction** where the cells sense contents that are known, vary
continuously, and are bounded. -/
theorem exists_isReaction (p : ENNReal) [Fact (1 ≤ p)] {R v : ℝ} (v_nonneg : 0 ≤ v) (k : κ)
    {y : ℝ → Contents device.volume κ J} (continuous : Continuous y) (y_le : ∀ t, ‖y t‖ ≤ R) :
    ∃ K C : ℝ, 0 ≤ K ∧ IsReaction (fun t (f : Lp ℝ p device.volume) =>
      v • f + colony.signalRate p (colony.senses (y t)) k f) K C := by
  obtain ⟨K, C, K_nonneg, bound⟩ := colony.exists_signalRate_le p R k
  refine ⟨v + K, C, by positivity, fun t f g => ?_, fun f f_continuous => ?_, fun t => ?_⟩
  · rw [add_sub_add_comm, ← smul_sub, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((bound _ (y_le t)).1 f g))
    rw [norm_smul, Real.norm_of_nonneg v_nonneg]
  · exact (f_continuous.const_smul v).aestronglyMeasurable.add
      (colony.aestronglyMeasurable_signalRate p k
        (colony.continuous_senses.comp continuous).measurable.aemeasurable
        f_continuous.aestronglyMeasurable)
  · rw [smul_zero, zero_add]
    exact (bound _ (y_le t)).2

/-- The reaction with the shift is Lipschitz where the contents are bounded. -/
theorem isLipschitzWithin_shifted (R v : ℝ) :
    IsLipschitzWithin R fun y => v • y + colony.reaction y :=
  .add (.smul (.const v) (.of_le zero_le_one fun _ _ => (one_mul _).ge))
    (colony.isLipschitzWithin_reaction R)

/-! ### A course is a solution for the contents, and the other way around -/

variable {colony} {level : κ → σ → ℝ} {D : κ → ℝ} {v T : ℝ}
  {S : κ → ℝ → Lp ℝ 2 device.volume →L[ℝ] Lp ℝ 2 device.volume}
  {S' : κ → ℝ → AmountField device.volume →L[ℝ] AmountField device.volume}
  {c₀ : κ → Lp ℝ 2 device.volume} {z₀ : J → ℝ}

/-- **What solves the equation for the contents is a course.** -/
theorem exists_isCourse_of_isMild
    (diffusion : ∀ k, device.IsDiffusion (level k) (D k) v (S k) (S' k)) (v_nonneg : 0 ≤ v)
    (T_nonneg : 0 ≤ T) {y : ℝ → Contents device.volume κ J}
    (mild : IsMild (spreadContents S' v) (fun _ y => v • y + colony.reaction y) T
      (contents c₀ z₀) y)
    (proper : ∀ t ∈ Icc 0 T, IsProper colony.signed (y t)) :
    ∃ p z, colony.IsCourse level D T c₀ z₀ p z ∧
      ∀ t ∈ Icc 0 T, contents (fun k => (p t k).fst) (z t) = y t := by
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  obtain ⟨R, y_le⟩ := isCompact_Icc.exists_bound_of_continuousOn mild.continuousOn
  have rate_continuous := (colony.isLipschitzWithin_shifted R v).continuousOn_comp
    mild.continuousOn y_le
  have rate_integrable {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => v • y s + colony.reaction (y s)) volume 0 t :=
    (rate_continuous.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  have parts (t) (t_mem : t ∈ Icc 0 T) :=
    (eq_spreadContents_iff (fun k => (diffusion k).spreading') v_nonneg t_mem.1
      (rate_integrable t_mem) (contents c₀ z₀) (y t)).mp (mild.eq t t_mem)
  -- the contents, known at all times
  let known : ℝ → Contents device.volume κ J := IccExtend T_nonneg ((Icc 0 T).domRestrict y)
  have known_continuous : Continuous known :=
    (continuousOn_iff_continuous_domRestrict.mp mild.continuousOn).Icc_extend'
  have known_eq : ∀ s ∈ Icc 0 T, known s = y s := fun s s_mem => IccExtend_of_mem _ _ s_mem
  have known_le (t : ℝ) : ‖known t‖ ≤ R := y_le _ (projIcc 0 T T_nonneg t).2
  -- each signal, as a square-integrable field
  have signal (k : κ) : ∃ p : ℝ → device.SoluteField, (p 0).fst = c₀ k ∧
      (∀ t ∈ Icc 0 T, toAmount _ (p t).fst = (y t).1 k) ∧
      device.IsSignal (level k) (D k) 0 T p fun t =>
        colony.signalRate 2 (colony.senses (y t)) k (p t).fst := by
    obtain ⟨K, C, K_nonneg, reaction⟩ :=
      colony.exists_isReaction 2 v_nonneg k known_continuous known_le
    obtain ⟨K', C', K'_nonneg, reaction'⟩ :=
      colony.exists_isReaction 1 v_nonneg k known_continuous known_le
    obtain ⟨c, c_mild⟩ := exists_isMild (diffusion k).spreading reaction K_nonneg T_nonneg (c₀ k)
    have made {t : ℝ} (t_mem : t ∈ Icc 0 T) := reaction.intervalIntegrable c_mild.continuousOn t_mem
    have c_start : c 0 = c₀ k := by
      have := c_mild.eq 0 zero_mem
      rwa [intervalIntegral.integral_same, add_zero, (diffusion k).zero] at this
    have first : IsMild (S' k)
        (fun t f => v • f + colony.signalRate 1 (colony.senses (known t)) k f) T
        (toAmount _ (c₀ k)) fun t => toAmount _ (c t) := by
      refine ⟨(toAmount _).continuous.comp_continuousOn c_mild.continuousOn, fun t t_mem => ?_⟩
      rw [c_mild.eq t t_mem, map_add, ← (diffusion k).agree,
        ← (toAmount _).intervalIntegral_comp_comm
          ((diffusion k).spreading.intervalIntegrable (made t_mem) t)]
      simp only [← (diffusion k).agree, map_add, map_smul, toAmount_signalRate]
    have second : IsMild (S' k)
        (fun t f => v • f + colony.signalRate 1 (colony.senses (known t)) k f) T
        (toAmount _ (c₀ k)) fun t => (y t).1 k := by
      refine ⟨((continuous_apply k).comp continuous_fst).comp_continuousOn mild.continuousOn,
        fun t t_mem => ((parts t t_mem).1 k).trans ?_⟩
      refine congrArg (_ + ·) (intervalIntegral.integral_congr fun s s_mem => ?_)
      rw [uIcc_of_le t_mem.1] at s_mem
      simp only [known_eq s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩]
      rfl
    have same (t) (t_mem : t ∈ Icc 0 T) : toAmount _ (c t) = (y t).1 k := by
      have := first.norm_sub_le second (diffusion k).spreading' reaction' K'_nonneg t t_mem
      rw [sub_self, norm_zero, zero_mul] at this
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    obtain ⟨M, c_le⟩ := isCompact_Icc.exists_bound_of_continuousOn c_mild.continuousOn
    have whole := made ⟨T_nonneg, le_rfl⟩
    have square : IntervalIntegrable (fun t => ‖v • c t +
        colony.signalRate 2 (colony.senses (known t)) k (c t)‖ ^ 2) volume 0 T := by
      refine (intervalIntegrable_const (c := (K * M + C) ^ 2)).mono_fun
        (whole.def'.aestronglyMeasurable.norm.pow 2) ?_
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun t t_mem => ?_)
      rw [uIoc_of_le T_nonneg] at t_mem
      beta_reduce
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((reaction.norm_le t _).trans ?_) 2
      exact add_le_add_left (mul_le_mul_of_nonneg_left (c_le t ⟨t_mem.1.le, t_mem.2⟩) K_nonneg) _
    obtain ⟨p, p_eq, p_signal⟩ := (diffusion k).isSignal T_nonneg c_mild.continuousOn whole square
      fun t t_mem => by rw [c_start]; exact c_mild.eq t t_mem
    refine ⟨p, (p_eq 0).trans c_start, fun t t_mem => (p_eq t).symm ▸ same t t_mem, ?_⟩
    have unshifted := p_signal.shift T_nonneg (-v)
    rw [add_neg_cancel] at unshifted
    refine unshifted.congr T_nonneg fun t t_mem => ?_
    rw [p_eq, known_eq t t_mem, neg_smul, neg_add_cancel_left]
  choose p p_start p_eq p_signal using signal
  have agrees (t) (t_mem : t ∈ Icc 0 T) :
      contents (fun k => (p k t).fst) (y t).2 = y t :=
    Prod.ext (funext fun k => p_eq k t t_mem) rfl
  refine ⟨fun t k => p k t, fun t => (y t).2, ⟨p_start, ?_, fun t t_mem k => ?_,
    fun t t_mem => (proper t t_mem).numbers, fun j => ?_, fun k => ?_⟩, agrees⟩
  · have := (mild.eq 0 zero_mem)
    funext j
    have := (parts 0 zero_mem).2 j
    simpa [contents] using this
  · refine toAmount_nonneg.mp ?_
    rw [p_eq k t t_mem]
    exact (proper t t_mem).signals k
  · have number_integrable : IntervalIntegrable
        (fun t => v * (y t).2 j + colony.change (colony.senses (y t)) j) volume 0 T :=
      (((continuous_apply j).comp continuous_snd).comp_continuousOn
        rate_continuous).intervalIntegrable_of_Icc T_nonneg
    have start : (y 0).2 j = z₀ j := by
      have := (parts 0 zero_mem).2 j
      simpa [contents] using this
    have law := (integrates_decay_iff (f := fun t => (y t).2 j) T_nonneg number_integrable).mpr
      fun t t_mem => by
        beta_reduce
        rw [start]
        exact (parts t t_mem).2 j
    refine law.congr T_nonneg fun t t_mem => ?_
    rw [agrees t t_mem, neg_add_cancel_left]
  · refine (p_signal k).congr T_nonneg fun t t_mem => ?_
    rw [agrees t t_mem]

namespace IsCourse

variable {p : ℝ → κ → device.SoluteField} {z : ℝ → J → ℝ}

variable (colony v p z) in
/-- **What is made of signal `k`** along a course, with the loss `v` made good. -/
noncomputable def made (k : κ) (t : ℝ) : Lp ℝ 2 device.volume :=
  v • (p t k).fst +
    colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst

/-- **Each signal of a course solves Duhamel's equation.** -/
theorem isFed (course : colony.IsCourse level D T c₀ z₀ p z)
    (diffusion : ∀ k, device.IsDiffusion (level k) (D k) v (S k) (S' k)) (T_nonneg : 0 ≤ T) {R : ℝ}
    (within : ∀ t ∈ Icc 0 T, ‖contents (fun k => (p t k).fst) (z t)‖ ≤ R) (k : κ) :
    IntervalIntegrable (made colony v p z k) volume 0 T ∧
      IsFed (S k) T (fun t => (p t k).fst) (made colony v p z k) := by
  have z_continuous : ContinuousOn z (Icc 0 T) :=
    continuousOn_pi.mpr fun j => (course.numbers j).continuousOn T_nonneg
  have c_memLp (k : κ) : MemLp (fun t => (p t k).fst) 2 (volume.restrict (Icc 0 T)) :=
    (WithLp.fstL 2 ℝ (Lp ℝ 2 device.volume) (Lp ℝ³ 2 device.volume)).comp_memLp'
      (course.signals k).square_integrable
  have senses_measurable : AEMeasurable
      (fun t => colony.senses (contents (fun k => (p t k).fst) (z t)))
      (volume.restrict (Icc 0 T)) := by
    refine AEMeasurable.prodMk (.of_eval fun i => .of_eval fun k => ?_)
      (z_continuous.aemeasurable measurableSet_Icc)
    exact (((colony.near_varies i).continuous_weigh 1).comp_aestronglyMeasurable
      ((z_continuous.aestronglyMeasurable measurableSet_Icc).prodMk
        ((toAmount device.volume).continuous.comp_aestronglyMeasurable
          (c_memLp k).aestronglyMeasurable))).norm.aemeasurable
  obtain ⟨K, C, K_nonneg, bound⟩ := colony.exists_signalRate_le 2 R k
  have c_integrable : Integrable (fun t => (p t k).fst) (volume.restrict (Icc 0 T)) :=
    (c_memLp k).integrable one_le_two
  have rate_integrable : Integrable (fun t => colony.signalRate 2
      (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst)
      (volume.restrict (Icc 0 T)) := by
    refine ((c_integrable.norm.const_mul K).add (integrable_const C)).mono'
      (colony.aestronglyMeasurable_signalRate 2 k senses_measurable
        c_integrable.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t t_mem => ?_)
    obtain ⟨near, none⟩ := bound _ (within t t_mem)
    have moved := near (p t k).fst 0
    rw [sub_zero] at moved
    have := norm_sub_norm_le (colony.signalRate 2
      (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst)
      (colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k 0)
    simp only [Pi.add_apply]
    linarith
  have made : IntervalIntegrable (fun t => v • (p t k).fst + colony.signalRate 2
      (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
      ((c_integrable.smul v).add rate_integrable)
  have shifted := (course.signals k).shift T_nonneg v
  rw [zero_add] at shifted
  exact ⟨made, (diffusion k).isFed T_nonneg made shifted⟩

/-- **A signal of a course varies continuously** in the square-integrable fields. -/
theorem continuousOn_signal (course : colony.IsCourse level D T c₀ z₀ p z)
    (diffusion : ∀ k, device.IsDiffusion (level k) (D k) v (S k) (S' k)) (T_nonneg : 0 ≤ T) {R : ℝ}
    (within : ∀ t ∈ Icc 0 T, ‖contents (fun k => (p t k).fst) (z t)‖ ≤ R) (k : κ) :
    ContinuousOn (fun t => (p t k).fst) (Icc 0 T) :=
  have ⟨made, fed⟩ := course.isFed diffusion T_nonneg within k
  (((diffusion k).spreading.continuous _).continuousOn.add
    ((diffusion k).spreading.continuousOn_integral made)).congr fed

/-- **A course solves the equation for the contents.** -/
theorem isMild (course : colony.IsCourse level D T c₀ z₀ p z)
    (diffusion : ∀ k, device.IsDiffusion (level k) (D k) v (S k) (S' k)) (v_nonneg : 0 ≤ v)
    (T_nonneg : 0 ≤ T) {R : ℝ}
    (within : ∀ t ∈ Icc 0 T, ‖contents (fun k => (p t k).fst) (z t)‖ ≤ R) :
    IsMild (spreadContents S' v) (fun _ y => v • y + colony.reaction y) T (contents c₀ z₀)
      fun t => contents (fun k => (p t k).fst) (z t) := by
  have z_continuous : ContinuousOn z (Icc 0 T) :=
    continuousOn_pi.mpr fun j => (course.numbers j).continuousOn T_nonneg
  choose g_integrable g_fed using course.isFed diffusion T_nonneg within
  have part {t : ℝ} (t_mem : t ∈ Icc 0 T) (k : κ) :
      IntervalIntegrable (made colony v p z k) volume 0 t :=
    (g_integrable k).mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))
  have continuous : ContinuousOn (fun t => contents (fun k => (p t k).fst) (z t)) (Icc 0 T) := by
    refine .prodMk (continuousOn_pi.mpr fun k =>
      (toAmount _).continuous.comp_continuousOn
        (course.continuousOn_signal diffusion T_nonneg within k)) z_continuous
  have rate_continuous := (colony.isLipschitzWithin_shifted R v).continuousOn_comp continuous within
  refine ⟨continuous, fun t t_mem => ?_⟩
  refine (eq_spreadContents_iff (fun k => (diffusion k).spreading') v_nonneg t_mem.1
    ((rate_continuous.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1)
    _ _).mpr ⟨fun k => ?_, fun j => ?_⟩
  · have now := congrArg (toAmount device.volume) (g_fed k t t_mem)
    beta_reduce at now
    rw [map_add, ← (diffusion k).agree, ← (toAmount _).intervalIntegral_comp_comm
      ((diffusion k).spreading.intervalIntegrable (part t_mem k) t), course.c_start k] at now
    refine now.trans (congrArg (_ + ·) (intervalIntegral.integral_congr fun s _ => ?_))
    beta_reduce
    rw [← (diffusion k).agree, made, map_add, map_smul, toAmount_signalRate]
    rfl
  · have shifted : IntervalIntegrable (fun t => v * z t j +
        colony.change (colony.senses (contents (fun k => (p t k).fst) (z t))) j) volume 0 T :=
      (((continuous_apply j).comp continuous_snd).comp_continuousOn
        rate_continuous).intervalIntegrable_of_Icc T_nonneg
    have law := (integrates_decay_iff (f := fun t => z t j) (r := v) T_nonneg shifted).mp
      ((course.numbers j).congr T_nonneg fun t _ => (neg_add_cancel_left _ _).symm) t t_mem
    beta_reduce at law
    rw [course.z_start] at law
    exact law

/-- **The contents stay bounded** along a course. The amount of a signal is what the weak equation
says of a test field that is one all over the device. -/
theorem exists_le [IsEmpty σ] (course : colony.IsCourse level D T c₀ z₀ p z)
    (bounded : κ → Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) :
    ∃ R, ∀ t ∈ Icc 0 T, ‖contents (fun k => (p t k).fst) (z t)‖ ≤ R := by
  have amount (k : κ) : ContinuousOn (fun t => ∫ x in device.Ω, (p t k).fst x) (Icc 0 T) := by
    obtain ⟨φ, test, one⟩ := Device.exists_isTestSolute_one (bounded k)
    refine (((course.signals k).weak φ test).continuousOn T_nonneg).congr fun t _ => ?_
    exact setIntegral_congr_fun device.open_Ω.measurableSet fun x x_mem => by
      simp only [(one x x_mem).1, mul_one]
  have z_continuous : ContinuousOn z (Icc 0 T) :=
    continuousOn_pi.mpr fun j => (course.numbers j).continuousOn T_nonneg
  obtain ⟨R, le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ContinuousOn.prodMk (continuousOn_pi.mpr amount) z_continuous)
  refine ⟨R, fun t t_mem => ?_⟩
  have R_nonneg := (norm_nonneg _).trans (le t t_mem)
  refine max_le ((pi_norm_le_iff_of_nonneg R_nonneg).mpr fun k => ?_)
    ((le_max_right _ _).trans (le t t_mem))
  have small := (norm_le_pi_norm (fun k => ∫ x in device.Ω, (p t k).fst x) k).trans
    ((norm_fst_le _).trans (le t t_mem))
  refine Eq.trans_le ?_ ((le_abs_self _).trans small)
  change ‖toAmount _ (p t k).fst‖ = _
  rw [norm_toAmount]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_nonneg _).mpr (course.c_nonneg t t_mem k)] with x x_nonneg
  exact abs_of_nonneg x_nonneg

/-- **A colony has one course** from each start. -/
theorem unique [IsEmpty σ] (course : colony.IsCourse level D T c₀ z₀ p z)
    {p' : ℝ → κ → device.SoluteField} {z' : ℝ → J → ℝ}
    (course' : colony.IsCourse level D T c₀ z₀ p' z')
    (diffuses : ∀ k, device.Diffuses (level k)) (D_pos : ∀ k, 0 < D k)
    (bounded : κ → Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, (∀ k, (p t k).fst = (p' t k).fst) ∧ z t = z' t := by
  obtain ⟨R, within⟩ := course.exists_le bounded T_nonneg
  obtain ⟨R', within'⟩ := course'.exists_le bounded T_nonneg
  choose _ diffuses using diffuses
  choose S S' diffusion using fun k => diffuses k (D k) 0 (D_pos k) le_rfl
  have R_nonneg : 0 ≤ max R R' :=
    (norm_nonneg _).trans ((within 0 ⟨le_rfl, T_nonneg⟩).trans (le_max_left _ _))
  obtain ⟨K, K_nonneg, lipschitz⟩ := colony.isLipschitzWithin_shifted (max R R') 0
  have reaction := isReaction_retract K_nonneg R_nonneg lipschitz
  have cut {p : ℝ → κ → device.SoluteField} {z : ℝ → J → ℝ}
      (course : colony.IsCourse level D T c₀ z₀ p z)
      (within : ∀ t ∈ Icc 0 T, ‖contents (fun k => (p t k).fst) (z t)‖ ≤ max R R') :
      IsMild (spreadContents S' 0)
        (fun _ y => (0 : ℝ) • retract (max R R') y + colony.reaction (retract (max R R') y)) T
        (contents c₀ z₀) fun t => contents (fun k => (p t k).fst) (z t) := by
    have mild := course.isMild diffusion le_rfl T_nonneg within
    refine ⟨mild.continuousOn, fun t t_mem => (mild.eq t t_mem).trans ?_⟩
    refine congrArg (_ + ·) (intervalIntegral.integral_congr fun s s_mem => ?_)
    rw [uIcc_of_le t_mem.1] at s_mem
    simp only [retract_of_le (within s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩)]
  intro t t_mem
  have near := (cut course fun t t_mem => (within t t_mem).trans (le_max_left _ _)).norm_sub_le
    (cut course' fun t t_mem => (within' t t_mem).trans (le_max_right _ _))
    (isSpreading_spreadContents (fun k => (diffusion k).spreading') le_rfl) reaction
    (by positivity) t t_mem
  rw [sub_self, norm_zero, zero_mul] at near
  have same := sub_eq_zero.mp (norm_le_zero_iff.mp near)
  exact ⟨fun k => toAmount_injective (congrFun (congrArg Prod.fst same) k),
    congrArg Prod.snd same⟩

end IsCourse

/-- **A colony has a course for as long as its contents stay bounded**: for the time `T`, where one
number is above the contents at the end of every shorter course. -/
theorem exists_isCourse (diffuses : ∀ k, device.Diffuses (level k)) (D_pos : ∀ k, 0 < D k)
    (T_nonneg : 0 ≤ T) (c₀_nonneg : ∀ k, 0 ≤ c₀ k)
    (z₀_nonneg : ∀ j, ¬colony.signed j → 0 ≤ z₀ j) {B : ℝ}
    (bound : ∀ t ∈ Icc 0 T, ∀ p z, colony.IsCourse level D t c₀ z₀ p z →
      ‖contents (fun k => (p t k).fst) (z t)‖ ≤ B) :
    ∃ p z, colony.IsCourse level D T c₀ z₀ p z := by
  let R : ℝ := max B ‖contents c₀ z₀‖ + 1
  obtain ⟨v, v_nonneg, gains⟩ := colony.exists_shift R
  choose _ diffuses using diffuses
  choose S S' diffusion using fun k => diffuses k (D k) v (D_pos k) v_nonneg
  have spreading := isSpreading_spreadContents (J := J) (fun k => (diffusion k).spreading') v_nonneg
  have start_proper : IsProper colony.signed (contents c₀ z₀) :=
    ⟨fun k => toAmount_nonneg.mpr (c₀_nonneg k), z₀_nonneg⟩
  -- the rate, of the proper part of the contents
  let part (y : Contents device.volume κ J) := properPart colony.signed y
  let F (y : Contents device.volume κ J) := v • part y + colony.reaction (part y)
  have part_le {y : Contents device.volume κ J} (y_le : ‖y‖ ≤ R) : ‖part y‖ ≤ R := by
    have none : IsProper colony.signed (0 : Contents device.volume κ J) :=
      ⟨fun _ => le_rfl, fun _ _ => le_rfl⟩
    have := norm_properPart_sub_le colony.signed y 0
    rw [none.properPart_eq, sub_zero, sub_zero] at this
    exact this.trans y_le
  obtain ⟨K, K_nonneg, lipschitz⟩ : IsLipschitzWithin R F :=
    (colony.isLipschitzWithin_shifted R v).comp (.of_le zero_le_one fun x y =>
      (norm_properPart_sub_le _ x y).trans_eq (one_mul _).symm) fun y y_le => part_le y_le
  -- what solves the equation with it is not negative, so it solves the true one
  have true_of {t : ℝ} {y : ℝ → Contents device.volume κ J}
      (mild : IsMild (spreadContents S' v) (fun _ => F) t (contents c₀ z₀) y)
      (within : ∀ s ∈ Icc 0 t, ‖y s‖ ≤ R) : (∀ s ∈ Icc 0 t, IsProper colony.signed (y s)) ∧
        IsMild (spreadContents S' v) (fun _ y => v • y + colony.reaction y) t
          (contents c₀ z₀) y := by
    have rate_continuous := IsLipschitzWithin.continuousOn_comp ⟨K, K_nonneg, lipschitz⟩
      mild.continuousOn within
    have proper : ∀ s ∈ Icc 0 t, IsProper colony.signed (y s) := fun s s_mem =>
      isProper_of_eq_spreadContents (fun k => (diffusion k).spreading') v_nonneg
        (fun k => (diffusion k).nonneg) s_mem.1 ((rate_continuous.mono
          (Icc_subset_Icc_right s_mem.2)).intervalIntegrable_of_Icc s_mem.1)
        (mild.eq s s_mem) start_proper fun r r_mem =>
          gains _ (part_le (within r ⟨r_mem.1, r_mem.2.trans s_mem.2⟩)) (isProper_properPart _ _)
    refine ⟨proper, mild.continuousOn, fun s s_mem => (mild.eq s s_mem).trans ?_⟩
    refine congrArg (_ + ·) (intervalIntegral.integral_congr fun r r_mem => ?_)
    rw [uIcc_of_le s_mem.1] at r_mem
    simp only [F, part, (proper r ⟨r_mem.1, r_mem.2.trans s_mem.2⟩).properPart_eq]
  have start_eq : spreadContents S' v 0 (contents c₀ z₀) = contents c₀ z₀ := by
    refine Prod.ext (funext fun k => (diffusion k).zero' _) ?_
    change Real.exp (-(v * max 0 0)) • z₀ = z₀
    simp
  obtain ⟨y, mild, within⟩ := exists_isMild_of_bound spreading K_nonneg T_nonneg lipschitz start_eq
    ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) fun t t_mem y mild within => by
      obtain ⟨proper, solves⟩ := true_of mild within
      obtain ⟨p, z, course, same⟩ :=
        exists_isCourse_of_isMild diffusion v_nonneg t_mem.1 solves proper
      rw [← same t ⟨t_mem.1, le_rfl⟩]
      exact ((bound t t_mem p z course).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  obtain ⟨proper, solves⟩ := true_of mild within
  obtain ⟨p, z, course, _⟩ := exists_isCourse_of_isMild diffusion v_nonneg T_nonneg solves proper
  exact ⟨p, z, course⟩

end MovingColony

end MicroSimulator

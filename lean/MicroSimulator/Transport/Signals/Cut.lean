module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition /- smoothTransition -/
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure /- subsequences -/
public import Mathlib.MeasureTheory.Integral.DominatedConvergence /- limits of integrals -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus /- areas -/
public import Mathlib.Analysis.Calculus.MeanValue /- Lipschitz by a bound on the derivative -/
public import MicroSimulator.Device.Fields /- SoluteField, solutes -/

/-!
# The positive part of a concentration, smoothly

Whether a concentration is negative anywhere is asked with the function that is one at positive
numbers and zero at the others. That function jumps, so it makes no test field of a concentration. A
*cut* is a smooth function in its place, zero at every number that is not positive.

The cut of a concentration has a gradient, the slope of the cut times that of the concentration,
`IsCut.field`. Where the concentration is not positive in the ports its cut is zero there, so the
equation of a signal can be tested with it, `IsCut.field_mem`. The one analytic fact behind this is
`continuous_comp_smul`: a bounded factor that depends on a field varies continuously with it, in the
square-integrable fields, when it stands before a fixed one.

What a cut measures of a concentration is the area under it, `areaUnder`, whose slope is the cut.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A bounded factor that depends on a field `f` leaves a field `G` square-integrable. -/
theorem memLp_comp_smul {b : ℝ → ℝ} (continuous : Continuous b) {K : ℝ} (le : ∀ y, |b y| ≤ K)
    (f : Lp ℝ 2 μ) (G : Lp E 2 μ) : MemLp (fun x => b (f x) • G x) 2 μ :=
  (Lp.memLp G).of_le_mul (c := K) ((continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable f)).smul (Lp.aestronglyMeasurable G)) (.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (le _) (norm_nonneg _))

omit [NormedSpace ℝ E] in
/-- The square of the norm of a field. -/
theorem norm_sq_toLp {f : X → E} (square : MemLp f 2 μ) :
    ‖square.toLp‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, square.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  simp

/-- **A bounded factor varies continuously with the field it depends on**, times a square-integrable
field. -/
theorem continuous_comp_smul {b : ℝ → ℝ} (continuous : Continuous b) {K : ℝ}
    (le : ∀ y, |b y| ≤ K) :
    Continuous fun q : Lp ℝ 2 μ × Lp E 2 μ => (memLp_comp_smul continuous le q.1 q.2).toLp := by
  have K_nonneg : 0 ≤ K := (abs_nonneg _).trans (le 0)
  refine continuous_iff_seqContinuous.mpr fun q q₀ tendsto => ?_
  refine tendsto_of_subseq_tendsto fun ns ns_tendsto => ?_
  have first : Tendsto (fun n => (q (ns n)).1) atTop (𝓝 q₀.1) :=
    (continuous_fst.tendsto q₀).comp (tendsto.comp ns_tendsto)
  have second : Tendsto (fun n => (q (ns n)).2) atTop (𝓝 q₀.2) :=
    (continuous_snd.tendsto q₀).comp (tendsto.comp ns_tendsto)
  obtain ⟨ms, ms_mono, ae⟩ := (tendstoInMeasure_of_tendsto_Lp first).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  -- the factor changes and the field stays
  have fixed : Tendsto (fun n => (memLp_comp_smul continuous le (q (ns (ms n))).1 q₀.2).toLp) atTop
      (𝓝 (memLp_comp_smul continuous le q₀.1 q₀.2).toLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have squares : Tendsto (fun n => ∫ x, ‖(b ((q (ns (ms n))).1 x) - b (q₀.1 x)) • q₀.2 x‖ ^ 2 ∂μ)
        atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (2 * K) ^ 2 * ‖q₀.2 x‖ ^ 2) ?_
        (((Lp.memLp q₀.2).integrable_norm_pow two_ne_zero).const_mul _) ?_ ?_
      · intro n
        exact ((((continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
          (continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).smul
            (Lp.aestronglyMeasurable _)).norm.pow 2)
      · refine fun n => .of_forall fun x => ?_
        rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
        exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (le _) (le _))
      · filter_upwards [ae] with x x_tendsto
        have factor := ((continuous.tendsto _).comp x_tendsto).sub_const (b (q₀.1 x))
        rw [sub_self] at factor
        have := ((factor.smul_const (q₀.2 x)).norm).pow 2
        simpa using this
    have root := (Real.continuous_sqrt.tendsto _).comp squares
    rw [integral_zero, Real.sqrt_zero] at root
    refine root.congr fun n => ?_
    rw [Function.comp_apply, ← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg (MemLp.toLp _ _)),
      norm_sq_toLp]
    simp only [Pi.sub_apply, sub_smul]
  -- the field changes, by less than `K` times as much
  have moved : Tendsto (fun n => (memLp_comp_smul continuous le (q (ns (ms n))).1
      (q (ns (ms n))).2).toLp - (memLp_comp_smul continuous le (q (ns (ms n))).1 q₀.2).toLp) atTop
      (𝓝 0) := by
    have near := (tendsto_iff_norm_sub_tendsto_zero.mp
      (second.comp ms_mono.tendsto_atTop)).const_mul K
    rw [mul_zero] at near
    refine squeeze_zero_norm (fun n => ?_) near
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    rw [← MemLp.toLp_sub]
    filter_upwards [MemLp.coeFn_toLp ((memLp_comp_smul continuous le (q (ns (ms n))).1
      (q (ns (ms n))).2).sub (memLp_comp_smul continuous le (q (ns (ms n))).1 q₀.2)),
      Lp.coeFn_sub (q (ns (ms n))).2 q₀.2] with x one two
    rw [one, Function.comp_apply, two, Pi.sub_apply, Pi.sub_apply, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (le _) (norm_nonneg _)
  simpa using moved.add fixed

/-! ### Cuts -/

/-- **A cut**: a smooth function that is zero at every number that is not positive, whose slope is
at most `K`. -/
structure IsCut (β : ℝ → ℝ) (K : ℝ) : Prop where
  /-- it is smooth -/
  smooth : ContDiff ℝ ∞ β
  /-- it is zero below zero -/
  zero : ∀ y ≤ 0, β y = 0
  /-- its slope is bounded -/
  slope : ∀ y, |deriv β y| ≤ K

namespace IsCut

variable {β : ℝ → ℝ} {K : ℝ}

/-- The bound is not negative. -/
theorem nonneg (cut : IsCut β K) : 0 ≤ K := (abs_nonneg _).trans (cut.slope 0)

/-- The slope is continuous. -/
theorem continuous_deriv (cut : IsCut β K) : Continuous (deriv β) :=
  cut.smooth.continuous_deriv (by simp)

/-- A cut is Lipschitz. -/
theorem lipschitz (cut : IsCut β K) : LipschitzWith K.toNNReal β :=
  lipschitzWith_of_nnnorm_deriv_le (cut.smooth.differentiable (by simp)) fun y => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ cut.nonneg]
    exact cut.slope y

variable {σ : Type*} {device : Device σ}

/-- **The cut of a concentration**, with its gradient. -/
noncomputable def field (cut : IsCut β K) (c : device.SoluteField) : device.SoluteField :=
  WithLp.toLp 2 (cut.lipschitz.compLp (cut.zero 0 le_rfl) c.fst,
    (memLp_comp_smul cut.continuous_deriv cut.slope c.fst c.snd).toLp)

/-- The cut varies continuously with the concentration. -/
theorem continuous_field (cut : IsCut β K) :
    Continuous (cut.field : device.SoluteField → device.SoluteField) := by
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (.prodMk ?_ ?_)
  · exact (cut.lipschitz.continuous_compLp _).comp (WithLp.continuous_fst 2 _ _)
  · exact (continuous_comp_smul cut.continuous_deriv cut.slope).comp
      (WithLp.prod_continuous_ofLp 2 _ _)

/-- What is at most `K` times as large in value and in gradient is so as a pair. -/
theorem _root_.MicroSimulator.Device.norm_pair_le {K : ℝ} (K_nonneg : 0 ≤ K)
    {c c' : device.SoluteField} (value : ‖c.fst‖ ≤ K * ‖c'.fst‖) (slope : ‖c.snd‖ ≤ K * ‖c'.snd‖) :
    ‖c‖ ≤ K * ‖c'‖ := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg K_nonneg (norm_nonneg _)) |>.2
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 c', mul_add, ← mul_pow,
    ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) value 2)
    (pow_le_pow_left₀ (norm_nonneg _) slope 2)

/-- The cut is at most `K` times as large as the concentration. -/
theorem norm_field_le (cut : IsCut β K) (c : device.SoluteField) :
    ‖cut.field c‖ ≤ K * ‖c‖ := by
  have first : ‖(cut.field c).fst‖ ≤ K * ‖c.fst‖ := by
    have := cut.lipschitz.norm_compLp_le (cut.zero 0 le_rfl) c.fst
    rwa [Real.coe_toNNReal _ cut.nonneg] at this
  have second : ‖(cut.field c).snd‖ ≤ K * ‖c.snd‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_comp_smul cut.continuous_deriv cut.slope c.fst c.snd).coeFn_toLp]
      with x same
    refine (congrArg norm same).trans_le ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (cut.slope _) (norm_nonneg _)
  exact Device.norm_pair_le cut.nonneg first second

/-- **The cut of a concentration that is not positive in the ports** is zero there. -/
theorem field_mem (cut : IsCut β K) {level : σ → ℝ} (level_le : ∀ i, level i ≤ 0)
    {c : device.SoluteField} (c_mem : c ∈ device.solutes level) :
    cut.field c ∈ device.solutes 0 := by
  refine closure_mono ?_ (image_closure_subset_closure_image cut.continuous_field ⟨c, c_mem, rfl⟩)
  rintro _ ⟨c, ⟨φ, test, value, slope⟩, rfl⟩
  refine ⟨β ∘ φ, ?_, ?_, ?_⟩
  · have none : β ∘ level = 0 := funext fun i => cut.zero _ (level_le i)
    exact none ▸ test.comp cut.smooth (cut.zero 0 le_rfl)
  · filter_upwards [cut.lipschitz.coeFn_compLp (cut.zero 0 le_rfl) c.fst, value] with x one two
    exact one.trans (congrArg β two)
  · filter_upwards [(memLp_comp_smul cut.continuous_deriv cut.slope c.fst c.snd).coeFn_toLp,
      value, slope] with x one two three
    refine one.trans ?_
    rw [two, three]
    have outer := (cut.smooth.differentiable (by simp) (φ x)).hasDerivAt
    have inner := (test.smooth.differentiable (by simp) x).hasGradientAt
    have both := outer.comp_hasFDerivAt x inner.hasFDerivAt
    refine (HasGradientAt.gradient ?_).symm
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact both

end IsCut

/-! ### The area under a cut -/

/-- The area under a cut, `∫₀ʸ β`. -/
noncomputable def areaUnder (β : ℝ → ℝ) (y : ℝ) : ℝ := ∫ s in 0..y, β s

namespace IsCut

variable {β : ℝ → ℝ} {K K₀ : ℝ} (cut : IsCut β K)
include cut

/-- The slope of the area is the cut. -/
theorem hasDerivAt_area (y : ℝ) : HasDerivAt (areaUnder β) (β y) y :=
  intervalIntegral.integral_hasDerivAt_right (cut.smooth.continuous.intervalIntegrable 0 y)
    (cut.smooth.continuous.stronglyMeasurableAtFilter _ _) cut.smooth.continuous.continuousAt

/-- **What a flow moves of a cut**: the function with the slope `y β'(y)`, which is a cut too. -/
theorem moved (slope_le : ∀ y, |y * deriv β y| ≤ K₀) :
    IsCut (fun y => y * β y - areaUnder β y) K₀ ∧
      ∀ y, deriv (fun y => y * β y - areaUnder β y) y = y * deriv β y := by
  have slope (y : ℝ) : HasDerivAt (fun y => y * β y - areaUnder β y) (y * deriv β y) y := by
    have product := (hasDerivAt_id y).mul (cut.smooth.differentiable (by simp) y).hasDerivAt
    refine (product.sub (cut.hasDerivAt_area y)).congr_deriv ?_
    simp
  have area : ContDiff ℝ ∞ (areaUnder β) := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun y => (cut.hasDerivAt_area y).differentiableAt, ?_⟩
    rw [show deriv (areaUnder β) = β from funext fun y => (cut.hasDerivAt_area y).deriv]
    exact cut.smooth
  refine ⟨⟨(contDiff_id.mul cut.smooth).sub area, fun y y_le => ?_, fun y => ?_⟩,
    fun y => (slope y).deriv⟩
  · have flat : areaUnder β y = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => 0) fun s s_mem => ?_).trans (by simp)
      rw [uIcc_of_ge y_le] at s_mem
      exact cut.zero s s_mem.2
    rw [cut.zero y y_le, mul_zero, flat, sub_zero]
  · rw [(slope y).deriv]
    exact slope_le y

variable (mono : Monotone β)
include mono

/-- The area grows by at most the cut. -/
theorem area_sub_le (x y : ℝ) : areaUnder β x - areaUnder β y ≤ β x * (x - y) := by
  have integrable (a b : ℝ) : IntervalIntegrable β volume a b :=
    cut.smooth.continuous.intervalIntegrable a b
  have change : areaUnder β x - areaUnder β y = ∫ s in y..x, β s :=
    intervalIntegral.integral_interval_sub_left (integrable 0 x) (integrable 0 y)
  rw [change]
  rcases le_total y x with le | le
  · have := intervalIntegral.integral_mono_on le (integrable y x)
      (intervalIntegrable_const (c := β x)) fun s s_mem => mono s_mem.2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  · have := intervalIntegral.integral_mono_on le (intervalIntegrable_const (c := β x))
      (integrable x y) fun s s_mem => mono s_mem.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm]
    linarith

/-- A cut is not negative. -/
theorem nonneg_apply (y : ℝ) : 0 ≤ β y := by
  rcases le_total y 0 with le | le
  · exact (cut.zero y le).ge
  · exact (cut.zero 0 le_rfl).ge.trans (mono le)

/-- **The area under a cut** is at most that of the rectangle around it. -/
theorem area_mem (y : ℝ) : 0 ≤ areaUnder β y ∧ areaUnder β y ≤ y * β y := by
  have zero : areaUnder β 0 = 0 := intervalIntegral.integral_same
  have below := cut.area_sub_le mono 0 y
  have above := cut.area_sub_le mono y 0
  rw [zero, cut.zero 0 le_rfl, zero_mul] at below
  rw [zero, sub_zero, sub_zero] at above
  exact ⟨by linarith, by linarith⟩

end IsCut

end MicroSimulator

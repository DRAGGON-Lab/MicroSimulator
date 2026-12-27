module

public import MicroSimulator.Coupling.Corners.CourseStep /- remainderOver, fluxOver -/
public import Mathlib.MeasureTheory.Integral.IntervalAverage /- ⨍ -/

/-!
# The mean of a smooth course over a step

What drives a smooth course is its rate together with its flux, a course of square-integrable
fields. Over a step its mean is one such field, whose value is the remainder of the course and
whose gradient is the mean flux, `coeFn_mean_drive`. So what a step of a scheme meets of the course
is near the mean of what drives a signal, by the distance of the two in the space of fields. The
square of a mean is at most the mean of the squares, `norm_mean_sq_le`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Gradient

namespace MicroSimulator

/-- **The square of a mean over a time** is at most the mean of the squares. -/
theorem norm_mean_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : ℝ → X} {t₀ t₁ : ℝ} (later : t₀ < t₁)
    (square : MemLp K 2 (volume.restrict (Icc t₀ t₁))) :
    (t₁ - t₀) * ‖⨍ t in t₀..t₁, K t‖ ^ 2 ≤ ∫ t in t₀..t₁, ‖K t‖ ^ 2 := by
  have length : 0 < t₁ - t₀ := sub_pos.mpr later
  have here : MemLp K 2 (volume.restrict (Ioc t₀ t₁)) :=
    square.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have convex : ConvexOn ℝ univ fun x : X => ‖x‖ ^ 2 :=
    convexOn_univ_norm.pow (fun x _ => norm_nonneg x) 2
  have jensen := convex.map_set_average_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (μ := volume) (t := Ioc t₀ t₁) (by simpa using later) (by simp)
      (.of_forall fun _ => mem_univ _) (here.integrable one_le_two)
        (here.integrable_norm_pow two_ne_zero)
  rw [uIoc_of_le later.le]
  refine (mul_le_mul_of_nonneg_left jensen length.le).trans_eq ?_
  rw [setAverage_eq, intervalIntegral.integral_of_le later.le, Real.volume_real_Ioc_of_le later.le,
    smul_eq_mul, mul_inv_cancel_left₀ length.ne']

namespace Device.SmoothCourse

variable {σ ι κ : Type*} [Fintype ι] [Fintype κ] {device : Device σ}
  (course : device.SmoothCourse ι κ) {t₀ t₁ : ℝ}

omit [Fintype ι] in
/-- The mean flux with its divergence is the mean of the fluxes. -/
private theorem exists_test_flux (t₀ t₁ : ℝ) :
    ∃ test : device.IsTestFlux (course.fluxOver t₀ t₁),
      test.pair = ∑ b, ((∫ t in t₀..t₁, course.share b t) / (t₁ - t₀)) •
        (course.testFlux b).pair := by
  let θ (b : κ) : ℝ := (∫ t in t₀..t₁, course.share b t) / (t₁ - t₀)
  refine ⟨course.isTestFlux_fluxOver t₀ t₁, (WithLp.equiv 2 _).injective
    (Prod.ext (Lp.ext ?_) (Lp.ext ?_))⟩
  · have sum := Lp.coeFn_finsetSum Finset.univ fun b => θ b • (course.testFlux b).pair.fst
    have parts := ae_all_iff.mpr fun b => Lp.coeFn_smul (θ b) (course.testFlux b).pair.fst
    have values := ae_all_iff.mpr fun b => (course.testFlux b).memLp_div.coeFn_toLp
    filter_upwards [(course.isTestFlux_fluxOver t₀ t₁).memLp_div.coeFn_toLp, sum, parts, values]
      with x h₁ h₂ h₃ h₄
    have slope := HasFDerivAt.sum fun b (_ : b ∈ Finset.univ) =>
      ((course.testFlux b).smooth.differentiable (by simp) x).hasFDerivAt.const_smul (θ b)
    have value : div (course.fluxOver t₀ t₁) x = ∑ b, θ b * div (course.flux b) x := by
      unfold div fluxOver
      rw [slope.fderiv]
      simp only [_root_.sum_apply, _root_.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_comm
    refine h₁.trans (value.trans (Eq.trans ?_ (congrArg (fun F : Lp ℝ 2 device.volume => F x)
      (map_sum device.fieldValue _ _)).symm))
    refine Eq.trans ?_ h₂.symm
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h₃ b, Pi.smul_apply]
    exact congrArg (θ b * ·) (h₄ b).symm
  · have sum := Lp.coeFn_finsetSum Finset.univ fun b => θ b • (course.testFlux b).pair.snd
    have parts := ae_all_iff.mpr fun b => Lp.coeFn_smul (θ b) (course.testFlux b).pair.snd
    have values := ae_all_iff.mpr fun b => (course.testFlux b).memLp.coeFn_toLp
    filter_upwards [(course.isTestFlux_fluxOver t₀ t₁).memLp.coeFn_toLp, sum, parts, values]
      with x h₁ h₂ h₃ h₄
    refine h₁.trans (Eq.trans ?_ (congrArg (fun F : Lp ℝ³ 2 device.volume => F x)
      (map_sum device.fieldSlope _ _)).symm)
    refine Eq.trans ?_ h₂.symm
    rw [Finset.sum_apply, fluxOver, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h₃ b, Pi.smul_apply, Pi.smul_apply]
    exact congrArg (θ b • ·) (h₄ b).symm

/-- **The mean of what drives the course** over a step is its remainder with its mean flux. -/
theorem coeFn_mean_drive (later : t₀ < t₁) :
    (⨍ t in t₀..t₁, course.rate t + course.current t).fst =ᵐ[device.volume]
        course.remainderOver t₀ t₁ ∧
      (⨍ t in t₀..t₁, course.rate t + course.current t).snd =ᵐ[device.volume]
        course.fluxOver t₀ t₁ := by
  obtain ⟨test, pair⟩ := course.exists_test_flux t₀ t₁
  obtain ⟨test₀, pair₀⟩ := course.exists_test_value t₀
  obtain ⟨test₁, pair₁⟩ := course.exists_test_value t₁
  obtain ⟨L, lipschitz⟩ := course.lipschitz
  have line (a : ι) : AbsolutelyContinuousOnInterval (course.weight a) t₀ t₁ :=
    (lipschitz a).lipschitzOnWith.absolutelyContinuousOnInterval
  have times {θ : ℝ → ℝ} (integrable : IntervalIntegrable θ MeasureTheory.volume t₀ t₁)
      (W : device.SoluteField) :
      IntervalIntegrable (fun t => θ t • W) MeasureTheory.volume t₀ t₁ :=
    ⟨integrable.1.smul_const W, integrable.2.smul_const W⟩
  have shares (b : κ) : IntervalIntegrable (course.share b) MeasureTheory.volume t₀ t₁ :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (course.measurable b).aestronglyMeasurable
      (.of_forall fun t => by
        simpa [abs_of_nonneg (course.share_mem b t).1] using (course.share_mem b t).2)
  have rate : ∫ t in t₀..t₁, course.rate t = device.flat (test₁.pair - test₀.pair) := by
    simp only [rate]
    rw [intervalIntegral.integral_finsetSum fun a _ =>
      times (line a).intervalIntegrable_deriv _, pair₀, pair₁, state, state,
      ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_smul_const, (line a).integral_deriv_eq_sub, ← sub_smul, map_smul]
    rfl
  have current : ∫ t in t₀..t₁, course.current t = (t₁ - t₀) • test.pair := by
    simp only [current]
    rw [intervalIntegral.integral_finsetSum fun b _ => times (shares b) _, pair,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [intervalIntegral.integral_smul_const, smul_smul,
      mul_div_cancel₀ _ (sub_pos.mpr later).ne']
  have whole : ⨍ t in t₀..t₁, course.rate t + course.current t =
      (t₁ - t₀)⁻¹ • device.flat (test₁.pair - test₀.pair) + test.pair := by
    have one : IntervalIntegrable course.rate MeasureTheory.volume t₀ t₁ :=
      (IntervalIntegrable.sum Finset.univ fun a _ => times (line a).intervalIntegrable_deriv
        (WithLp.toLp 2 ((course.test a).pair.fst, 0))).congr fun t _ => by
          simp [SmoothCourse.rate, Finset.sum_apply]
    have two : IntervalIntegrable course.current MeasureTheory.volume t₀ t₁ :=
      (IntervalIntegrable.sum Finset.univ fun b _ =>
        times (shares b) (course.testFlux b).pair).congr fun t _ => by
          simp [SmoothCourse.current, Finset.sum_apply]
    rw [interval_average_eq, intervalIntegral.integral_add one two, rate, current, smul_add,
      inv_smul_smul₀ (sub_pos.mpr later).ne']
  rw [whole]
  constructor
  · filter_upwards [Lp.coeFn_add ((t₁ - t₀)⁻¹ • (test₁.pair.fst - test₀.pair.fst)) test.pair.fst,
      Lp.coeFn_smul (t₁ - t₀)⁻¹ (test₁.pair.fst - test₀.pair.fst),
      Lp.coeFn_sub test₁.pair.fst test₀.pair.fst, test₁.memLp.coeFn_toLp, test₀.memLp.coeFn_toLp,
      test.memLp_div.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
    have h₄ : test₁.pair.fst x = _ := h₄
    have h₅ : test₀.pair.fst x = _ := h₅
    have h₆ : test.pair.fst x = _ := h₆
    refine h₁.trans ?_
    rw [Pi.add_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, h₅, h₆, remainderOver, smul_eq_mul]
    ring
  · filter_upwards [Lp.coeFn_add ((t₁ - t₀)⁻¹ • (0 : Lp ℝ³ 2 device.volume)) test.pair.snd,
      test.memLp.coeFn_toLp, Lp.coeFn_smul (t₁ - t₀)⁻¹ (0 : Lp ℝ³ 2 device.volume),
      Lp.coeFn_zero ℝ³ 2 device.volume] with x h₁ h₂ h₃ h₄
    have h₂ : test.pair.snd x = _ := h₂
    refine h₁.trans ?_
    rw [Pi.add_apply, h₂, h₃, Pi.smul_apply, h₄, Pi.zero_apply, smul_zero, zero_add]

end Device.SmoothCourse

end MicroSimulator

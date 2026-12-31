module

public import MicroSimulator.Coupling.Corners.CourseStep /- remainderOver, fluxOver -/
public import Mathlib.MeasureTheory.Integral.IntervalAverage /- ⨍ -/

/-!
# The mean of a smooth course over a step

What drives a smooth course is its rate together with its flux, a course of square-integrable
fields. Over a step its mean is one such field. In the fluid its value is the remainder of the
course and its gradient the mean flux, `coeFn_mean_drive`. In a reservoir its value is the rate of
the course there less what the mean flux brings through the ports, `mean_drive_mouth`. So what a
step of a scheme meets of the course is near the mean of what drives a signal, by the distance of
the two in the space of fields. The square of a mean is at most the mean of the squares,
`norm_mean_sq_le`.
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

/-- The mean of what drives the course is the change of its state with the mean flux. -/
private theorem exists_mean_drive (later : t₀ < t₁) :
    ∃ (test : device.IsTestFlux (course.fluxOver t₀ t₁))
      (test₀ : device.IsTestSolute (∑ a, course.weight a t₀ • course.stand a) (course.value t₀))
      (test₁ : device.IsTestSolute (∑ a, course.weight a t₁ • course.stand a) (course.value t₁)),
      ⨍ t in t₀..t₁, course.rate t + course.current t =
        (t₁ - t₀)⁻¹ • device.flat (test₁.pair - test₀.pair) + test.pair := by
  obtain ⟨test, pair⟩ := IsTestFlux.exists_sum Finset.univ
    (fun b => (∫ t in t₀..t₁, course.share b t) / (t₁ - t₀)) course.testFlux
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
  refine ⟨test, test₀, test₁, ?_⟩
  · have one : IntervalIntegrable course.rate MeasureTheory.volume t₀ t₁ :=
      (IntervalIntegrable.sum Finset.univ fun a _ => times (line a).intervalIntegrable_deriv
        (WithLp.toLp 2 ((course.test a).pair.fst, 0))).congr fun t _ => by
          simp [SmoothCourse.rate, Finset.sum_apply]
    have two : IntervalIntegrable course.current MeasureTheory.volume t₀ t₁ :=
      (IntervalIntegrable.sum Finset.univ fun b _ =>
        times (shares b) (course.testFlux b).pair).congr fun t _ => by
          simp [SmoothCourse.current, Finset.sum_apply]
    rw [interval_average_eq, intervalIntegral.integral_add one two, rate, current, smul_add,
      inv_smul_smul₀ (sub_pos.mpr later).ne']
    rfl

/-- **The value of the mean of what drives the course**: the rate of the course and the drain of
the mean flux. -/
private theorem coeFn_mean_drive_fst (later : t₀ < t₁) :
    (⨍ t in t₀..t₁, course.rate t + course.current t).fst =ᵐ[device.volume] fun x =>
      (course.value t₁ x - course.value t₀ x) / (t₁ - t₀) +
        device.drain (course.fluxOver t₀ t₁) x := by
  obtain ⟨test, test₀, test₁, whole⟩ := course.exists_mean_drive later
  rw [whole]
  filter_upwards [Lp.coeFn_add ((t₁ - t₀)⁻¹ • (test₁.pair.fst - test₀.pair.fst)) test.pair.fst,
    Lp.coeFn_smul (t₁ - t₀)⁻¹ (test₁.pair.fst - test₀.pair.fst),
    Lp.coeFn_sub test₁.pair.fst test₀.pair.fst, test₁.memLp.coeFn_toLp, test₀.memLp.coeFn_toLp,
    test.memLp_drain.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
  have h₄ : test₁.pair.fst x = _ := h₄
  have h₅ : test₀.pair.fst x = _ := h₅
  have h₆ : test.pair.fst x = _ := h₆
  refine h₁.trans ?_
  rw [Pi.add_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, h₅, h₆, smul_eq_mul]
  ring

/-- **The mean of what drives the course** over a step is, in the fluid, its remainder with its mean
flux. -/
theorem coeFn_mean_drive (later : t₀ < t₁) :
    (⨍ t in t₀..t₁, course.rate t + course.current t).fst =ᵐ[
        MeasureTheory.volume.restrict device.Ω] course.remainderOver t₀ t₁ ∧
      (⨍ t in t₀..t₁, course.rate t + course.current t).snd =ᵐ[
        MeasureTheory.volume.restrict device.Ω] course.fluxOver t₀ t₁ := by
  have measurable := device.open_Ω.measurableSet
  constructor
  · filter_upwards [ae_mono device.restrict_le_volume (course.coeFn_mean_drive_fst later),
      ae_restrict_mem measurable] with x same x_mem
    rw [same, drain_of_mem x_mem, remainderOver]
  · obtain ⟨test, test₀, test₁, whole⟩ := course.exists_mean_drive later
    rw [whole]
    filter_upwards [ae_restrict_mem measurable, ae_mono device.restrict_le_volume
      (Lp.coeFn_add ((t₁ - t₀)⁻¹ • (0 : Lp ℝ³ 2 device.volume)) test.pair.snd),
      ae_mono device.restrict_le_volume test.memLp_inside.coeFn_toLp,
      ae_mono device.restrict_le_volume
        (Lp.coeFn_smul (t₁ - t₀)⁻¹ (0 : Lp ℝ³ 2 device.volume)),
      ae_mono device.restrict_le_volume (Lp.coeFn_zero ℝ³ 2 device.volume)]
        with x x_mem h₁ h₂ h₃ h₄
    have h₂ : test.pair.snd x = _ := h₂
    refine h₁.trans ?_
    rw [Pi.add_apply, h₂, h₃, Pi.smul_apply, h₄, Pi.zero_apply, smul_zero, zero_add,
      indicator_of_mem x_mem]

/-- **In a reservoir** it is the rate of the course there, less what the mean flux brings. -/
theorem mean_drive_mouth (apart : device.reservoirs.AreApart) (later : t₀ < t₁) {j : ℕ}
    (j_mem : j ∈ device.reservoirs.held) :
    (⨍ t in t₀..t₁, course.rate t + course.current t).fst (device.reservoirs.mouth j) =
      (course.value t₁ (device.reservoirs.mouth j) -
        course.value t₀ (device.reservoirs.mouth j)) / (t₁ - t₀) -
          (device.reservoirs.size j : ℝ)⁻¹ * device.passes j (course.fluxOver t₀ t₁) := by
  rw [device.reservoirs.of_ae_measure (ae_mono (Measure.le_add_left le_rfl)
    (course.coeFn_mean_drive_fst later)) j_mem]
  beta_reduce
  rw [drain_mouth apart j_mem, ← sub_eq_add_neg]

end Device.SmoothCourse

end MicroSimulator

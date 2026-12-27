module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts /- derivatives along lines -/
public import MicroSimulator.Device.Channel /- contDiff_coordinate -/
public import MicroSimulator.Device.Fields /- IsTestVelocity, velocityGradient -/
public import MicroSimulator.Foundations.Calculus /- div -/

/-!
# Fluid that clings to a floor and a ceiling

Fluid does not slip along a wall. So between a floor and a ceiling it cannot be fast without
shearing: from the floor, where it rests, to a place where it moves its velocity has to change. The
energy of a flow is then bounded by that of its gradient,

  `∫ ‖φ‖² ≤ (2 h)² ∫ ‖∇φ‖²`,

where the fluid lies within the height `h`, `Between.integral_sq_le`. This is Poincaré's inequality,
and it is why viscosity alone holds back every flow of such a device.

It needs no regular walls. All that enters is that the derivative of a field along a line adds up to
nothing over the device, if the field vanishes wherever the line leaves the fluid,
`Device.setIntegral_fderiv_eq_zero`. A vertical line leaves the fluid of a device only at its walls,
because the ports stand in the sides, `Device.Between`. Taken along each axis in turn, the same fact
says that a flow which clings to the walls makes nothing of a field that is zero in the ports,
`Device.IsTestVelocity.integral_inner_gradient`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

/-- **The slope of a field along a line adds up to nothing** over a device, if the field vanishes at
the boundary wherever a line in that direction enters the fluid. -/
theorem setIntegral_fderiv_eq_zero {ψ : ℝ³ → ℝ} (smooth : ContDiff ℝ 1 ψ)
    (compact : HasCompactSupport ψ) {v : ℝ³}
    (clear : ∀ x ∈ frontier device.Ω, ψ =ᶠ[𝓝 x] 0 ∨ ∀ t : ℝ, x + t • v ∉ device.Ω) :
    ∫ x in device.Ω, fderiv ℝ ψ x v = 0 := by
  have slope_continuous : Continuous fun x => fderiv ℝ ψ x v :=
    (smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have slope_compact : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (compact.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ³ →L[ℝ] ℝ => L v) (by simp)
  have along (x : ℝ³) : HasLineDerivAt ℝ (device.Ω.indicator ψ)
      (device.Ω.indicator (fun x => fderiv ℝ ψ x v) x) x v := by
    have still (none : device.Ω.indicator ψ =ᶠ[𝓝 x] fun _ => 0) (x_notMem : x ∉ device.Ω) :
        HasLineDerivAt ℝ (device.Ω.indicator ψ)
          (device.Ω.indicator (fun x => fderiv ℝ ψ x v) x) x v := by
      rw [indicator_of_notMem x_notMem]
      exact (((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq none).hasLineDerivAt v)
    by_cases x_mem : x ∈ device.Ω
    · rw [indicator_of_mem x_mem]
      have same : device.Ω.indicator ψ =ᶠ[𝓝 x] ψ := by
        filter_upwards [device.open_Ω.mem_nhds x_mem] with y y_mem using indicator_of_mem y_mem _
      exact ((smooth.differentiable one_ne_zero x).hasFDerivAt.congr_of_eventuallyEq
        same).hasLineDerivAt v
    by_cases near : x ∈ closure device.Ω
    · rcases clear x ⟨near, by rwa [device.open_Ω.interior_eq]⟩ with none | outside
      · refine still ?_ x_mem
        filter_upwards [none] with y zero
        exact indicator_apply_eq_zero.mpr fun _ => zero
      · rw [indicator_of_notMem x_mem]
        have none : (fun t : ℝ => device.Ω.indicator ψ (x + t • v)) = fun _ => 0 :=
          funext fun t => indicator_of_notMem (outside t) _
        rw [HasLineDerivAt, none]
        exact hasDerivAt_const _ _
    · refine still ?_ x_mem
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds near] with y y_notMem
      exact indicator_of_notMem (fun inside => y_notMem (subset_closure inside)) _
  have integrable : Integrable (device.Ω.indicator ψ) :=
    (smooth.continuous.integrable_of_hasCompactSupport compact).indicator
      device.open_Ω.measurableSet
  have integrable' : Integrable (device.Ω.indicator fun x => fderiv ℝ ψ x v) :=
    (slope_continuous.integrable_of_hasCompactSupport slope_compact).indicator
      device.open_Ω.measurableSet
  have parts := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := MeasureTheory.volume) (f := fun _ => (1 : ℝ)) (f' := fun _ => 0)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using integrable')
    (by simpa using integrable) (fun x _ => (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt v)
    fun x _ => along x
  rw [← integral_indicator device.open_Ω.measurableSet]
  simpa using parts

/-- **What a field makes of a flux adds up to nothing** over a device, if at each place of the
boundary one of the two vanishes nearby: `∫ ψ div φ + ⟪φ, ∇ψ⟫ = 0`. -/
theorem setIntegral_mul_div_add_eq_zero {φ : ℝ³ → ℝ³} {ψ : ℝ³ → ℝ} (smooth' : ContDiff ℝ ∞ φ)
    (compact : HasCompactSupport φ) (smooth : ContDiff ℝ ∞ ψ)
    (clear : ∀ x ∈ frontier device.Ω, ψ =ᶠ[𝓝 x] 0 ∨ φ =ᶠ[𝓝 x] 0) :
    ∫ x in device.Ω, ψ x * div φ x + ⟪φ x, ∇ ψ x⟫ = 0 := by
  have each_smooth (i : Fin 3) : ContDiff ℝ 1 fun x => ψ x * φ x i :=
    (smooth.mul ((contDiff_coordinate i).comp smooth')).of_le (by simp)
  have each_compact (i : Fin 3) : HasCompactSupport fun x => ψ x * φ x i :=
    (compact.comp_left (g := fun y : ℝ³ => y i) rfl).mul_left
  have none (i : Fin 3) : ∫ x in device.Ω, fderiv ℝ (fun x => ψ x * φ x i) x
      (EuclideanSpace.single i 1) = 0 := by
    refine setIntegral_fderiv_eq_zero (each_smooth i) (each_compact i) fun x x_mem => .inl ?_
    rcases clear x x_mem with zero | zero
    · filter_upwards [zero] with y y_eq
      rw [y_eq, Pi.zero_apply, zero_mul]
    · filter_upwards [zero] with y y_eq
      rw [y_eq, Pi.zero_apply, PiLp.zero_apply, mul_zero, Pi.zero_apply]
  have integrable (i : Fin 3) : IntegrableOn (fun x => fderiv ℝ (fun x => ψ x * φ x i) x
      (EuclideanSpace.single i 1)) device.Ω := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).integrableOn
    · exact ((each_smooth i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact ((each_compact i).fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : ℝ³ →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (by simp)
  have total := (integral_finsetSum Finset.univ fun i _ => integrable i).trans
    (Finset.sum_eq_zero fun i _ => none i)
  rw [← total]
  refine setIntegral_congr_fun device.open_Ω.measurableSet fun x _ => ?_
  have component (i : Fin 3) : HasFDerivAt (fun y => φ y i)
      ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).comp (fderiv ℝ φ x)) x :=
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x
      (smooth'.differentiable (by simp) x).hasFDerivAt
  have product (i : Fin 3) : fderiv ℝ (fun x => ψ x * φ x i) x (EuclideanSpace.single i 1) =
      ψ x * fderiv ℝ φ x (EuclideanSpace.single i 1) i +
        φ x i * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    rw [((smooth.differentiable (by simp) x).hasFDerivAt.fun_mul (component i)).fderiv]
    simp
  simp only [product]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, PiLp.inner_apply]
  refine congrArg (ψ x * div φ x + ·) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gradient_apply]
  simp [mul_comm]

/-- **A device between a floor and a ceiling**, at the heights `a` and `b`, with its ports in its
sides: a vertical line through a port does not enter the fluid. -/
structure Between (device : Device σ) (a b : ℝ) : Prop where
  /-- the fluid lies between the two heights -/
  inside : ∀ x ∈ device.Ω, a ≤ x 2 ∧ x 2 ≤ b
  /-- each port stands upright -/
  upright : ∀ i, ∀ x ∈ device.port i, ∀ t : ℝ, x + t • EuclideanSpace.single 2 1 ∉ device.Ω

namespace IsTestVelocity

variable {φ φ' : ℝ³ → ℝ³}

/-- A test velocity vanishes near every place of the wall. -/
theorem eventually_eq_zero (test : device.IsTestVelocity φ) {x : ℝ³} (x_mem : x ∈ device.wall) :
    φ =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun near =>
    disjoint_left.mp test.no_slip near (subset_closure x_mem)

/-- **A flow that clings to the walls makes nothing of a field that is zero in the ports**: as much
leaves as enters. -/
theorem integral_inner_gradient (test : device.IsTestVelocity φ) {ψ : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ ψ) (zero : ∀ i, ∀ x ∈ device.port i, ψ =ᶠ[𝓝 x] 0) :
    ∫ x in device.Ω, ⟪φ x, ∇ ψ x⟫ = 0 := by
  refine Eq.trans ?_ (setIntegral_mul_div_add_eq_zero (device := device) test.smooth test.compact
    smooth fun x x_mem => ?_)
  · refine setIntegral_congr_fun device.open_Ω.measurableSet fun x x_mem => ?_
    rw [test.incompressible x x_mem, mul_zero, zero_add]
  · by_cases port : x ∈ ⋃ j, device.port j
    · obtain ⟨j, port⟩ := mem_iUnion.mp port
      exact .inl (zero j x port)
    · exact .inr (test.eventually_eq_zero ⟨x_mem, port⟩)

/-- The rate at which a test velocity changes along an axis is no more than its gradient. -/
theorem norm_fderiv_single_le (φ : ℝ³ → ℝ³) (x : ℝ³) (j : Fin 3) :
    ‖fderiv ℝ φ x (EuclideanSpace.single j 1)‖ ≤ ‖velocityGradient φ x‖ :=
  PiLp.norm_apply_le (velocityGradient φ x) j

/-- The gradient of a smooth field is continuous. -/
theorem _root_.MicroSimulator.continuous_velocityGradient (smooth : ContDiff ℝ 1 φ) :
    Continuous (velocityGradient φ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- It vanishes far away where the field does. -/
theorem _root_.MicroSimulator.hasCompactSupport_velocityGradient (compact : HasCompactSupport φ) :
    HasCompactSupport (velocityGradient φ) :=
  (compact.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ³ →L[ℝ] ℝ³ =>
    (WithLp.toLp 2 fun j => L (EuclideanSpace.single j 1) : VelocityGradient)) (by ext; simp)

end IsTestVelocity

/-- The square of a continuous field that vanishes far away can be integrated. -/
theorem _root_.MicroSimulator.integrable_norm_sq {F : Type*} [NormedAddCommGroup F] {f : ℝ³ → F}
    (continuous : Continuous f) (compact : HasCompactSupport f) :
    Integrable fun x => ‖f x‖ ^ 2 := by
  have continuous' : Continuous fun x => ‖f x‖ ^ 2 := continuous.norm.pow 2
  refine continuous'.integrable_of_hasCompactSupport (compact.mono fun x x_mem zero => x_mem ?_)
  change ‖f x‖ ^ 2 = 0
  rw [zero, norm_zero, zero_pow two_ne_zero]

/-- How the energy of a flow changes along a vertical line, times the height above `a`. -/
private theorem fderiv_height_mul {φ : ℝ³ → ℝ³} {x : ℝ³} (a : ℝ)
    (differentiable : DifferentiableAt ℝ φ x) :
    fderiv ℝ (fun x : ℝ³ => (x 2 - a) * ‖φ x‖ ^ 2) x (EuclideanSpace.single 2 1) =
      ‖φ x‖ ^ 2 + 2 * ((x 2 - a) * ⟪φ x, fderiv ℝ φ x (EuclideanSpace.single 2 1)⟫) := by
  have first : HasFDerivAt (fun x : ℝ³ => x 2 - a) (EuclideanSpace.proj 2 : ℝ³ →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 2 : ℝ³ →L[ℝ] ℝ).hasFDerivAt.sub_const a
  rw [(first.fun_mul differentiable.hasFDerivAt.norm_sq).fderiv]
  simp
  ring

/-- That change is not much below nothing, but for the gradient. -/
private theorem half_sq_le {h s p q w : ℝ} (s_nonneg : 0 ≤ s) (s_le : s ≤ h)
    (work : |w| ≤ p * q) :
    p ^ 2 / 2 ≤ p ^ 2 + 2 * (s * w) + 2 * h ^ 2 * q ^ 2 := by
  have most : |s * w| ≤ h * (p * q) := by
    rw [abs_mul, abs_of_nonneg s_nonneg]
    exact mul_le_mul s_le work (abs_nonneg _) (s_nonneg.trans s_le)
  have square := sq_nonneg (p - 2 * (h * q))
  linarith [(abs_le.mp most).1]

/-- **Poincaré's inequality.** The energy of a flow that clings to a floor and a ceiling is bounded
by that of its gradient. -/
theorem Between.integral_sq_le {a b : ℝ} (between : device.Between a b) {φ : ℝ³ → ℝ³}
    (test : device.IsTestVelocity φ) :
    ∫ x in device.Ω, ‖φ x‖ ^ 2 ≤
      (2 * (b - a)) ^ 2 * ∫ x in device.Ω, ‖velocityGradient φ x‖ ^ 2 := by
  have smooth : ContDiff ℝ 1 φ := test.smooth.of_le (by simp)
  have ψ_smooth : ContDiff ℝ 1 fun x : ℝ³ => (x 2 - a) * ‖φ x‖ ^ 2 :=
    (((contDiff_coordinate 2).of_le (by simp)).sub contDiff_const).mul (smooth.norm_sq ℝ)
  have ψ_compact : HasCompactSupport fun x : ℝ³ => (x 2 - a) * ‖φ x‖ ^ 2 :=
    (test.compact.comp_left (g := fun y : ℝ³ => ‖y‖ ^ 2) (by simp)).mul_left
  have none := setIntegral_fderiv_eq_zero (device := device) ψ_smooth ψ_compact
    (v := EuclideanSpace.single 2 1) fun x x_mem => by
      by_cases port : x ∈ ⋃ j, device.port j
      · obtain ⟨j, port⟩ := mem_iUnion.mp port
        exact .inr (between.upright j x port)
      · refine .inl ?_
        filter_upwards [test.eventually_eq_zero ⟨x_mem, port⟩] with y y_eq
        simp [y_eq]
  have first := (integrable_norm_sq smooth.continuous test.compact).integrableOn (s := device.Ω)
  have second := (integrable_norm_sq (continuous_velocityGradient smooth)
    (hasCompactSupport_velocityGradient test.compact)).integrableOn (s := device.Ω)
  have third : IntegrableOn (fun x => fderiv ℝ (fun x : ℝ³ => (x 2 - a) * ‖φ x‖ ^ 2) x
      (EuclideanSpace.single 2 1)) device.Ω :=
    (((ψ_smooth.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((ψ_compact.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : ℝ³ →L[ℝ] ℝ => L (EuclideanSpace.single 2 1)) (by simp))).integrableOn
  have total := setIntegral_mono_on (first.div_const 2) (third.add (second.const_mul
    (2 * (b - a) ^ 2))) device.open_Ω.measurableSet fun x x_mem => by
      obtain ⟨above, below⟩ := between.inside x x_mem
      refine (half_sq_le (sub_nonneg.mpr above) (sub_le_sub_right below a)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (IsTestVelocity.norm_fderiv_single_le φ x 2) (norm_nonneg _)))).trans_eq ?_
      rw [← fderiv_height_mul a (smooth.differentiable one_ne_zero x)]
      rfl
  have parts := integral_add third (second.const_mul (2 * (b - a) ^ 2))
  rw [none, zero_add, integral_const_mul] at parts
  have half : ∫ x in device.Ω, ‖φ x‖ ^ 2 / 2 = (∫ x in device.Ω, ‖φ x‖ ^ 2) / 2 :=
    integral_div _ _
  have whole := half.symm.trans_le (total.trans_eq parts)
  linarith

end MicroSimulator.Device

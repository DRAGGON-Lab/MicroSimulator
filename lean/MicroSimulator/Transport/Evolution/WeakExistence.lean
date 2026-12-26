module

public import Mathlib.Analysis.Calculus.ContDiff.Operations /- test functions -/
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff /- equal against tests -/
public import Mathlib.Analysis.InnerProductSpace.Dual /- toDual -/
public import Mathlib.Analysis.Normed.Module.HahnBanach /- extension of a functional -/
public import Mathlib.MeasureTheory.Function.L2Space /- square-integrable functions -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun /- by parts -/
public import MicroSimulator.Transport.Evolution.WeakContinuity /- IsWeakPath -/

/-!
# Weak laws have solutions

A form `a(t)` says how fast a state with the gradient `v` changes against a test field `φ`, by
`-a(t)(v, φ)`. For a solute it holds the diffusion, what a flow carries, and what crosses a port.
`IsWeakForm` asks two things of it: that it is bounded, and that `a(t)(v, v)` controls the gradient
of `v` up to a multiple of the square of the norm. Diffusion provides the control, and any bounded
flow leaves half of it.

`IsWeakForm.exists_isWeakLaw` proves that the law with the rate `f(t) - a(t)(v(t), ·)` has a
solution from every start. The proof is that of Lions. Tested with a function `φ` of time that
vanishes at the end, the law is one equation for the whole course of the state in the space of
square-integrable functions of time. The equations of all `φ` together have a solution if what they
ask for is bounded by the size of the equation, `exists_of_le`, and the control of the gradient
bounds it. That solution changes weakly, so it is a continuous function of time by
`IsWeakPath.exists_isWeakLaw`.

It is the only one. The difference of two solutions solves the law with the difference of their
rates `f`, and `IsWeakForm.norm_sq_le` bounds it and its gradient from the balance of energy.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **Equations that are bounded by what they ask for have a common solution.** -/
theorem exists_of_le {S E : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : S →ₗ[ℝ] StrongDual ℝ E) (L : S →ₗ[ℝ] ℝ) (C : ℝ)
    (le : ∀ φ, |L φ| ≤ C * ‖K φ‖) : ∃ u, ∀ φ, K φ u = L φ := by
  obtain ⟨back, back_eq⟩ := K.rangeRestrict.exists_rightInverse_of_surjective
    K.range_rangeRestrict
  have same (φ : S) : L (back (K.rangeRestrict φ)) = L φ := by
    have zero : K (back (K.rangeRestrict φ) - φ) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun back_eq (K.rangeRestrict φ))
    have := le (back (K.rangeRestrict φ) - φ)
    rw [zero, norm_zero, mul_zero, map_sub] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  have asked_le (k : LinearMap.range K) : ‖(L ∘ₗ back) k‖ ≤ C * ‖k‖ := by
    have at_k : K (back k) = k := congrArg Subtype.val (LinearMap.congr_fun back_eq k)
    have := le (back k)
    rwa [at_k] at this
  obtain ⟨F, F_eq, -⟩ := exists_extension_norm_eq (LinearMap.range K)
    ((L ∘ₗ back).mkContinuous C asked_le)
  let G : StrongDual ℝ E :=
    F.comp (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ E).symm G, fun φ => ?_⟩
  obtain ⟨y, y_eq⟩ := (InnerProductSpace.toDual ℝ E).surjective (K φ)
  have first : K φ ((InnerProductSpace.toDual ℝ E).symm G) = G y := by
    rw [← y_eq, InnerProductSpace.toDual_apply_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
  have second : G y = F (K φ) := congrArg F y_eq
  have third : F (K φ) = L (back (K.rangeRestrict φ)) := F_eq (K.rangeRestrict φ)
  rw [first, second, third, same]

/-- A continuous function of time is square-integrable over a bounded time. -/
theorem memLp_course_of_continuous {F : Type*} [NormedAddCommGroup F] {φ : ℝ → F}
    (continuous : Continuous φ) (T : ℝ) : MemLp φ 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨C, C_le⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous.continuousOn
    (s := Icc 0 T))
  exact .of_bound continuous.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall C_le))

/-- **A function whose tests are those of an integral is that integral**, at almost every time. -/
theorem ae_eq_of_tests {T : ℝ} (T_nonneg : 0 ≤ T) {p ℓ : ℝ → ℝ} {s : ℝ}
    (p_integrable : IntegrableOn p (Icc 0 T)) (ℓ_integrable : IntegrableOn ℓ (Icc 0 T))
    (tested : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → θ T = 0 →
      ∫ t in Icc 0 T, deriv θ t * p t = -(θ 0 * s) - ∫ t in Icc 0 T, θ t * ℓ t) :
    ∀ᵐ t, t ∈ Icc 0 T → p t = s + ∫ r in 0..t, ℓ r := by
  have ℓ_interval : IntervalIntegrable ℓ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr ℓ_integrable
  let g (t : ℝ) : ℝ := ∫ r in 0..t, ℓ r
  have g_absolute : AbsolutelyContinuousOnInterval g 0 T :=
    ℓ_interval.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have g_continuous : ContinuousOn g (Icc 0 T) := by
    simpa only [uIcc_of_le T_nonneg] using g_absolute.continuousOn
  have g_integrable : IntegrableOn (fun t => s + g t) (Icc 0 T) :=
    (continuousOn_const.add g_continuous).integrableOn_Icc
  have difference : Integrable ((Icc 0 T).indicator fun t => p t - (s + g t)) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact p_integrable.sub g_integrable
  have zero := ae_eq_zero_of_integral_contDiff_smul_eq_zero difference.locallyIntegrable
    fun η η_smooth _ => ?_
  · filter_upwards [zero] with t t_zero t_mem
    rw [indicator_of_mem t_mem] at t_zero
    exact sub_eq_zero.mp t_zero
  have η_continuous : Continuous η := η_smooth.continuous
  let θ (t : ℝ) : ℝ := ∫ r in T..t, η r
  have θ_derivative (t : ℝ) : HasDerivAt θ (η t) t := intervalIntegral.integral_hasDerivAt_right
    (η_continuous.intervalIntegrable T t) (η_continuous.stronglyMeasurableAtFilter _ _)
    η_continuous.continuousAt
  have θ_deriv : deriv θ = η := funext fun t => (θ_derivative t).deriv
  have θ_smooth : ContDiff ℝ 1 θ := contDiff_one_iff_deriv.mpr
    ⟨fun t => (θ_derivative t).differentiableAt, θ_deriv ▸ η_continuous⟩
  have θ_last : θ T = 0 := intervalIntegral.integral_same
  have parts : ∫ t in Icc 0 T, η t * g t = -∫ t in Icc 0 T, θ t * ℓ t := by
    have := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
      (θ_smooth.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := T)) g_absolute
    have g_zero : g 0 = 0 := intervalIntegral.integral_same
    rw [θ_last, g_zero, θ_deriv, zero_mul, mul_zero, sub_self, zero_sub] at this
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le T_nonneg, ← intervalIntegral.integral_of_le T_nonneg,
      ← neg_eq_iff_eq_neg, ← this]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ℓ_interval.ae_hasDerivAt_integral] with t t_derivative t_mem
    rw [(t_derivative (uIoc_subset_uIcc t_mem) 0 left_mem_uIcc).deriv]
  have flat : ∫ t in Icc 0 T, η t * s = -(θ 0 * s) := by
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le T_nonneg, intervalIntegral.integral_symm, neg_mul]
  have whole := tested θ θ_smooth θ_last
  rw [θ_deriv] at whole
  have η_mul {q : ℝ → ℝ} (q_integrable : IntegrableOn q (Icc 0 T)) :
      IntegrableOn (fun t => η t * q t) (Icc 0 T) :=
    q_integrable.continuousOn_mul η_continuous.continuousOn isCompact_Icc
  have split : ∀ t, η t • (Icc 0 T).indicator (fun t => p t - (s + g t)) t =
      (Icc 0 T).indicator (fun t => η t * p t - (η t * s + η t * g t)) t := fun t => by
    by_cases t_mem : t ∈ Icc 0 T
    · rw [indicator_of_mem t_mem, indicator_of_mem t_mem, smul_eq_mul]
      ring
    · rw [indicator_of_notMem t_mem, indicator_of_notMem t_mem, smul_zero]
  simp_rw [split]
  have constant : IntegrableOn (fun t => η t * s) (Icc 0 T) :=
    η_mul (integrableOn_const (by simp))
  have sum := integral_add constant (η_mul g_continuous.integrableOn_Icc)
  rw [integral_indicator measurableSet_Icc]
  refine (integral_sub (η_mul p_integrable)
    (constant.add (η_mul g_continuous.integrableOn_Icc))).trans ?_
  rw [whole]
  refine (congrArg (_ - ·) sum).trans ?_
  rw [flat, parts]
  ring

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- **Forms that control the gradient**, over the times from zero to `T`. -/
structure IsWeakForm (j : V →L[ℝ] H) (T : ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M α κ : ℝ) : Prop where
  /-- the form depends measurably on time -/
  measurable : AEStronglyMeasurable a (volume.restrict (Icc 0 T))
  /-- it is bounded -/
  bound : ∀ t ∈ Icc 0 T, ‖a t‖ ≤ M
  /-- the control is positive -/
  positive : 0 < α
  /-- the multiple of the square of the norm is not negative -/
  nonneg : 0 ≤ κ
  /-- the form controls the gradient -/
  coercive : ∀ t ∈ Icc 0 T, ∀ v, α * ‖v‖ ^ 2 ≤ a t v v + κ * ‖j v‖ ^ 2

namespace IsWeakForm

variable {j : V →L[ℝ] H} {T : ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M α κ : ℝ}

/-- What a form makes of a square-integrable state is square-integrable. -/
theorem memLp_apply (form : IsWeakForm j T a M α κ) {v : ℝ → V}
    (square : MemLp v 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => a t (v t)) 2 (volume.restrict (Icc 0 T)) :=
  square.of_le_mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (form.measurable.prodMk square.aestronglyMeasurable)) ((ae_restrict_mem measurableSet_Icc).mono
      fun t t_mem => (a t).le_of_opNorm_le (form.bound t t_mem) (v t))

/-- Functions of time to test with: they have a continuous derivative and vanish at the end. -/
def tests (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T : ℝ) :
    Submodule ℝ (ℝ → V) where
  carrier := {φ | ContDiff ℝ 1 φ ∧ φ T = 0}
  add_mem' first second := ⟨first.1.add second.1, by simp [first.2, second.2]⟩
  zero_mem' := ⟨contDiff_const, rfl⟩
  smul_mem' r _ mem := ⟨mem.1.const_smul r, by simp [mem.2]⟩

/-- What the law asks of a gradient at a time, tested with `φ`. -/
noncomputable def equation (j : V →L[ℝ] H) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (φ : ℝ → V) (t : ℝ) :
    V →L[ℝ] ℝ :=
  (a t).flip (φ t) - (innerSL ℝ (j (deriv φ t))).comp j

/-- That is square-integrable. -/
theorem memLp_equation (form : IsWeakForm j T a M α κ) {φ : ℝ → V} (φ_mem : φ ∈ tests V T) :
    MemLp (equation j a φ) 2 (volume.restrict (Icc 0 T)) := by
  have φ_continuous : Continuous φ := φ_mem.1.continuous
  have rate_continuous : Continuous (deriv φ) := φ_mem.1.continuous_deriv le_rfl
  have flat : Continuous fun t => (innerSL ℝ (j (deriv φ t))).comp j := by fun_prop
  refine MemLp.sub ?_ ?_
  · have φ_square : MemLp φ 2 (volume.restrict (Icc 0 T)) :=
      memLp_course_of_continuous φ_continuous T
    refine φ_square.of_le_mul (c := M) ?_ ((ae_restrict_mem measurableSet_Icc).mono
      fun t t_mem => ?_)
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp_aestronglyMeasurable
          form.measurable).prodMk φ_square.aestronglyMeasurable)
    · refine ((a t).flip.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul_of_nonneg_right (form.bound t t_mem) (norm_nonneg _)
  · exact memLp_course_of_continuous flat T

/-- **What the law asks of a course**, as a linear function of the test function. -/
noncomputable def equations (form : IsWeakForm j T a M α κ) :
    tests V T →ₗ[ℝ] StrongDual ℝ (Lp V 2 (volume.restrict (Icc 0 T))) where
  toFun φ := (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).lpPairing (volume.restrict (Icc 0 T)) 2 2
    (form.memLp_equation φ.2).toLp
  map_add' φ ψ := by
    rw [← map_add, ← MemLp.toLp_add]
    congr 2
    funext t
    have first : DifferentiableAt ℝ φ.1 t := φ.2.1.differentiable one_ne_zero t
    have second : DifferentiableAt ℝ ψ.1 t := ψ.2.1.differentiable one_ne_zero t
    ext w
    simp only [equation, Submodule.coe_add, Pi.add_apply, deriv_add first second, map_add,
      sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    ring
  map_smul' r φ := by
    rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]
    congr 2
    funext t
    have first : DifferentiableAt ℝ φ.1 t := φ.2.1.differentiable one_ne_zero t
    ext w
    simp only [equation, Submodule.coe_smul, Pi.smul_apply, deriv_const_smul r first, map_smul,
      sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    rw [smul_sub]

/-- That is an integral over the times. -/
theorem equations_apply (form : IsWeakForm j T a M α κ) (φ : tests V T) {u : ℝ → V}
    (square : MemLp u 2 (volume.restrict (Icc 0 T))) :
    form.equations φ square.toLp =
      ∫ t in Icc 0 T, (a t (u t) (φ.1 t) - ⟪j (deriv φ.1 t), j (u t)⟫) := by
  change (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).lpPairing (volume.restrict (Icc 0 T)) 2 2
    (form.memLp_equation φ.2).toLp square.toLp = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(form.memLp_equation φ.2).coeFn_toLp, square.coeFn_toLp] with t first second
  rw [first, second]
  rfl

/-- The square of the size of a square-integrable function. -/
theorem norm_toLp_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : ℝ → F}
    (square : MemLp φ 2 (volume.restrict (Icc 0 T))) :
    ‖square.toLp‖ ^ 2 = ∫ t in Icc 0 T, ‖φ t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [square.coeFn_toLp] with t same
  rw [same, real_inner_self_eq_norm_sq]

/-- **The equation of a test function is large** where the function is: it is measured by testing
with the function itself, weighted in time. -/
theorem le_equations (form : IsWeakForm j T a M α κ) (T_nonneg : 0 ≤ T) (φ : tests V T) :
    α * ‖(memLp_course_of_continuous φ.2.1.continuous T).toLp‖ ^ 2 + ‖j (φ.1 0)‖ ^ 2 / 2 ≤
      ‖form.equations φ‖ *
        (Real.exp (2 * κ * T) * ‖(memLp_course_of_continuous φ.2.1.continuous T).toLp‖) := by
  have φ_continuous : Continuous φ.1 := φ.2.1.continuous
  have rate_continuous : Continuous (deriv φ.1) := φ.2.1.continuous_deriv le_rfl
  have φ_square := memLp_course_of_continuous φ_continuous T
  let weight (t : ℝ) : ℝ := Real.exp (2 * κ * t)
  have weight_continuous : Continuous weight := by fun_prop
  have weighted : MemLp (fun t => weight t • φ.1 t) 2 (volume.restrict (Icc 0 T)) :=
    memLp_course_of_continuous (weight_continuous.smul φ_continuous) T
  have size : ‖weighted.toLp‖ ≤ Real.exp (2 * κ * T) * ‖φ_square.toLp‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [weighted.coeFn_toLp, φ_square.coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with t first second t_mem
    rw [first, second, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left t_mem.2 (mul_nonneg zero_le_two form.nonneg)
  refine le_trans ?_ (((le_abs_self _).trans ((form.equations φ).le_opNorm _)).trans
    (mul_le_mul_of_nonneg_left size (norm_nonneg _)))
  rw [form.equations_apply φ weighted, norm_toLp_sq]
  -- the weighted square of the norm, and its derivative
  let energy (t : ℝ) : ℝ := weight t * (‖j (φ.1 t)‖ ^ 2 / 2)
  let slope (t : ℝ) : ℝ := weight t * (κ * ‖j (φ.1 t)‖ ^ 2 + ⟪j (φ.1 t), j (deriv φ.1 t)⟫)
  have derivative (t : ℝ) : HasDerivAt energy (slope t) t := by
    have first : HasDerivAt weight (weight t * (2 * κ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * κ)).exp
    have second : HasDerivAt (fun t => j (φ.1 t)) (j (deriv φ.1 t)) t :=
      j.hasFDerivAt.comp_hasDerivAt t (φ.2.1.differentiable one_ne_zero t).hasDerivAt
    have := first.mul (second.norm_sq.div_const 2)
    refine this.congr_deriv ?_
    simp only [slope]
    ring
  have slope_continuous : Continuous slope := by fun_prop
  have total : ∫ t in Icc 0 T, slope t = -(‖j (φ.1 0)‖ ^ 2 / 2) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le T_nonneg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t)
        (slope_continuous.intervalIntegrable 0 T)]
    have last : φ.1 T = 0 := φ.2.2
    simp [energy, weight, last]
  have slope_integrable : Integrable slope (volume.restrict (Icc 0 T)) :=
    slope_continuous.continuousOn.integrableOn_Icc
  have square_integrable : Integrable (fun t => α * ‖φ.1 t‖ ^ 2) (volume.restrict (Icc 0 T)) :=
    (by fun_prop : Continuous fun t => α * ‖φ.1 t‖ ^ 2).continuousOn.integrableOn_Icc
  have tested : Integrable (fun t => a t (weight t • φ.1 t) (φ.1 t) -
      ⟪j (deriv φ.1 t), j (weight t • φ.1 t)⟫) (volume.restrict (Icc 0 T)) := by
    refine ((((form.memLp_equation φ.2).integrable_norm_pow two_ne_zero).add
      (weighted.integrable_norm_pow two_ne_zero))).mono'
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          ((form.memLp_equation φ.2).aestronglyMeasurable.prodMk weighted.aestronglyMeasurable))
        (.of_forall fun t => ((equation j a φ.1 t).le_opNorm (weight t • φ.1 t)).trans ?_)
    change _ ≤ ‖equation j a φ.1 t‖ ^ 2 + ‖weight t • φ.1 t‖ ^ 2
    nlinarith [sq_nonneg (‖equation j a φ.1 t‖ - ‖weight t • φ.1 t‖),
      sq_nonneg ‖equation j a φ.1 t‖, sq_nonneg ‖weight t • φ.1 t‖]
  have pointwise : ∫ t in Icc 0 T, (α * ‖φ.1 t‖ ^ 2 - slope t) ≤ ∫ t in Icc 0 T,
      (a t (weight t • φ.1 t) (φ.1 t) - ⟪j (deriv φ.1 t), j (weight t • φ.1 t)⟫) := by
    refine setIntegral_mono_on (square_integrable.sub slope_integrable) tested measurableSet_Icc
      fun t t_mem => ?_
    have one_le : 1 ≤ weight t :=
      Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two form.nonneg) t_mem.1)
    have control := form.coercive t t_mem (φ.1 t)
    have larger : α * ‖φ.1 t‖ ^ 2 ≤ weight t * (α * ‖φ.1 t‖ ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg form.positive.le (sq_nonneg _)) one_le
    have scaled := mul_le_mul_of_nonneg_left control (zero_le_one.trans one_le)
    simp only [slope, map_smul, smul_apply, smul_eq_mul, real_inner_smul_right]
    rw [real_inner_comm (j (φ.1 t))]
    linarith
  rw [integral_sub square_integrable slope_integrable, total, integral_const_mul] at pointwise
  linarith

/-- **How large a solution and its gradient are.** If the rate `f` tested with `v` is at most
`b ‖v‖`, the square of the norm and what the form controls of the gradient since the start are at
most that of the start and what `b` adds, times what the form lets grow. -/
theorem norm_sq_le (form : IsWeakForm j T a M α κ) {f : ℝ → V →L[ℝ] ℝ} {b : ℝ → ℝ} {c : ℝ → H}
    {v : ℝ → V} (law : IsWeakLaw j T c fun t => f t - a t (v t))
    (square : MemLp v 2 (volume.restrict (Icc 0 T)))
    (same : ∀ᵐ t, t ∈ Icc 0 T → j (v t) = c t) (b_square : MemLp b 2 (volume.restrict (Icc 0 T)))
    (f_le : ∀ᵐ t, t ∈ Icc 0 T → f t (v t) ≤ b t * ‖v t‖) :
    ∀ t ∈ Icc 0 T, ‖c t‖ ^ 2 + α * ∫ s in 0..t, ‖v s‖ ^ 2 ≤
      (‖c 0‖ ^ 2 + (∫ s in Icc 0 T, b s ^ 2) / α) * Real.exp (2 * κ * t) := by
  intro t₀ t₀_mem
  have T_nonneg : 0 ≤ T := t₀_mem.1.trans t₀_mem.2
  have α_pos := form.positive
  have κ_nonneg := form.nonneg
  have steep : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
      (square.integrable_norm_pow two_ne_zero)
  have added : IntervalIntegrable (fun t => b t ^ 2 / α) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
      (b_square.integrable_sq.div_const α)
  let energy (t : ℝ) : ℝ := ‖c t‖ ^ 2 + α * ∫ s in 0..t, ‖v s‖ ^ 2
  have energy_continuous : ContinuousOn energy (Icc 0 T) := by
    refine (law.continuousOn.norm.pow 2).add (continuousOn_const.mul ?_)
    have := intervalIntegral.continuousOn_primitive_interval' steep left_mem_uIcc
    rwa [uIcc_of_le T_nonneg] at this
  refine le_mul_exp_of_le_integral (S := energy) (mul_nonneg zero_le_two κ_nonneg)
    (energy_continuous.intervalIntegrable_of_Icc T_nonneg) (fun t t_mem => ?_) t₀ t₀_mem
  have part : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
  have grown : IntervalIntegrable (fun s => 2 * κ * energy s) volume 0 t :=
    ((energy_continuous.intervalIntegrable_of_Icc T_nonneg).mono_set part).const_mul _
  have lost : IntervalIntegrable (fun s => α * ‖v s‖ ^ 2) volume 0 t :=
    (steep.mono_set part).const_mul α
  have balance := law.norm_sq_le square same le_rfl t_mem.1 t_mem.2
  have bound : ∫ s in 0..t, 2 * (f s - a s (v s)) (v s) ≤
      ∫ s in 0..t, (b s ^ 2 / α + 2 * κ * energy s - α * ‖v s‖ ^ 2) := by
    refine intervalIntegral.integral_mono_ae_restrict t_mem.1
      (((law.intervalIntegrable_rate square T_nonneg).mono_set part).const_mul 2)
      (((added.mono_set part).add grown).sub lost) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [same, f_le] with s same fed s_mem
    have s_mem' : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
    have control := form.coercive s s_mem' (v s)
    rw [same s_mem'] at control
    have young : 2 * (b s * ‖v s‖) ≤ b s ^ 2 / α + α * ‖v s‖ ^ 2 := by
      rw [div_add' _ _ _ α_pos.ne', le_div_iff₀ α_pos]
      nlinarith [sq_nonneg (b s - α * ‖v s‖)]
    have less : κ * ‖c s‖ ^ 2 ≤ κ * energy s := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg α_pos.le
        (intervalIntegral.integral_nonneg s_mem.1 fun _ _ => sq_nonneg _))) κ_nonneg
    change 2 * (f s (v s) - a s (v s) (v s)) ≤ _
    linarith [fed s_mem']
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((added.mono_set part).add grown) lost, intervalIntegral.integral_add (added.mono_set part)
      grown, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at bound
  have most : ∫ s in 0..t, b s ^ 2 / α ≤ (∫ s in Icc 0 T, b s ^ 2) / α := by
    rw [← integral_div, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le T_nonneg]
    exact intervalIntegral.integral_mono_interval le_rfl t_mem.1 t_mem.2
      (.of_forall fun _ => by positivity) added
  change ‖c t‖ ^ 2 + α * _ ≤ _
  linarith

variable [CompleteSpace V]

omit [CompleteSpace V] in
/-- **How far a solution gets**, by what is added to it. If the rate `f` tested with `v` is at most
`b ‖c‖`, the norm of the solution is at most a multiple of what it started with and the integral
of `b`. -/
theorem norm_le (form : IsWeakForm j T a M α κ) {f : ℝ → V →L[ℝ] ℝ} {b : ℝ → ℝ} {c : ℝ → H}
    {v : ℝ → V} (law : IsWeakLaw j T c fun t => f t - a t (v t))
    (square : MemLp v 2 (volume.restrict (Icc 0 T)))
    (same : ∀ᵐ t, t ∈ Icc 0 T → j (v t) = c t) (b_nonneg : ∀ t, 0 ≤ b t)
    (b_integrable : IntervalIntegrable b volume 0 T)
    (f_le : ∀ᵐ t, t ∈ Icc 0 T → f t (v t) ≤ b t * ‖c t‖) :
    ∀ t ∈ Icc 0 T, ‖c t‖ ≤ 2 * Real.exp (2 * κ * T) * (‖c 0‖ + ∫ s in 0..t, b s) := by
  intro t₀ t₀_mem
  have T_nonneg : 0 ≤ T := t₀_mem.1.trans t₀_mem.2
  have κ_nonneg := form.nonneg
  have inside : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc_right t₀_mem.2
  -- the time at which it is farthest
  obtain ⟨t₁, t₁_mem, most⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr t₀_mem.1⟩
    (law.continuousOn.norm.mono inside)
  set m := ‖c t₁‖
  have le_m (t) (t_mem : t ∈ Icc 0 t₀) : ‖c t‖ ≤ m := most t_mem
  set B := ∫ s in 0..t₀, b s
  have b_part {t : ℝ} (t_mem : t ∈ Icc 0 T) : IntervalIntegrable b volume 0 t :=
    b_integrable.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))
  have B_nonneg : 0 ≤ B := intervalIntegral.integral_nonneg t₀_mem.1 fun s _ => b_nonneg s
  have state : ContinuousOn (fun t => ‖c t‖ ^ 2) (Icc 0 T) := law.continuousOn.norm.pow 2
  have bound : ∀ t ∈ Icc 0 t₀, ‖c t‖ ^ 2 ≤
      (‖c 0‖ ^ 2 + 2 * m * B) + 2 * κ * ∫ s in 0..t, ‖c s‖ ^ 2 := by
    intro t t_mem
    have t_mem' := inside t_mem
    have balance := law.norm_sq_le square same le_rfl t_mem.1 t_mem'.2
    have grown : IntervalIntegrable (fun s => κ * ‖c s‖ ^ 2) volume 0 t :=
      ((state.mono (Icc_subset_Icc_right t_mem'.2)).intervalIntegrable_of_Icc t_mem.1).const_mul κ
    have rate_le : ∫ s in 0..t, (f s - a s (v s)) (v s) ≤
        ∫ s in 0..t, (m * b s + κ * ‖c s‖ ^ 2) := by
      refine intervalIntegral.integral_mono_ae_restrict t_mem.1
        ((law.intervalIntegrable_rate square T_nonneg).mono_set
          (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])))
        (((b_part t_mem').const_mul m).add grown) ?_
      refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
      filter_upwards [same, f_le] with s same fed s_mem
      have s_mem' : s ∈ Icc 0 t₀ := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
      have control := form.coercive s (inside s_mem') (v s)
      replace fed := fed (inside s_mem')
      rw [same (inside s_mem')] at control
      have := mul_le_mul_of_nonneg_left (le_m s s_mem') (b_nonneg s)
      have := mul_nonneg form.positive.le (sq_nonneg ‖v s‖)
      change f s (v s) - a s (v s) (v s) ≤ _
      linarith
    rw [intervalIntegral.integral_add ((b_part t_mem').const_mul m) grown,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at rate_le
    have part : ∫ s in 0..t, b s ≤ B := intervalIntegral.integral_mono_interval le_rfl t_mem.1
      t_mem.2 (.of_forall b_nonneg) (b_part t₀_mem)
    have := mul_le_mul_of_nonneg_left part (norm_nonneg (c t₁))
    linarith
  have growth := le_mul_exp_of_le_integral (mul_nonneg zero_le_two κ_nonneg)
    ((state.mono inside).intervalIntegrable_of_Icc t₀_mem.1) bound t₁ t₁_mem
  set E := Real.exp (2 * κ * T)
  have one_le : 1 ≤ E := Real.one_le_exp (by positivity)
  have exp_le : Real.exp (2 * κ * t₁) ≤ E := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (inside t₁_mem).2 (by positivity))
  have m_nonneg : 0 ≤ m := norm_nonneg _
  have start_le : ‖c 0‖ ≤ m := le_m 0 ⟨le_rfl, t₀_mem.1⟩
  have start_nonneg := norm_nonneg (c 0)
  have square_le : m ^ 2 ≤ (‖c 0‖ ^ 2 + 2 * m * B) * E :=
    growth.trans (mul_le_mul_of_nonneg_left exp_le (by positivity))
  refine (le_m t₀ ⟨t₀_mem.1, le_rfl⟩).trans ?_
  by_contra far
  push Not at far
  have more := mul_lt_mul_of_pos_right far ((by positivity : 0 ≤ 2 * E * (‖c 0‖ + B)).trans_lt far)
  have start_sq : ‖c 0‖ ^ 2 ≤ ‖c 0‖ * m := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left start_le start_nonneg
  have : ‖c 0‖ ^ 2 * E ≤ ‖c 0‖ * m * E := mul_le_mul_of_nonneg_right start_sq (by positivity)
  have : 0 ≤ ‖c 0‖ * m * E := by positivity
  nlinarith

/-- **The equations of all test functions have a common solution.** -/
theorem exists_course (form : IsWeakForm j T a M α κ) (T_nonneg : 0 ≤ T) {f : ℝ → V →L[ℝ] ℝ}
    (f_square : MemLp f 2 (volume.restrict (Icc 0 T))) (x : H) :
    ∃ u : ℝ → V, MemLp u 2 (volume.restrict (Icc 0 T)) ∧ ∀ φ ∈ tests V T,
      ∫ t in Icc 0 T, (a t (u t) (φ t) - ⟪j (deriv φ t), j (u t)⟫) =
        (∫ t in Icc 0 T, f t (φ t)) + ⟪x, j (φ 0)⟫ := by
  have tested {φ : ℝ → V} (φ_mem : φ ∈ tests V T) :
      Integrable (fun t => f t (φ t)) (volume.restrict (Icc 0 T)) := by
    have φ_square := memLp_course_of_continuous φ_mem.1.continuous T
    refine ((f_square.integrable_norm_pow two_ne_zero).add
      (φ_square.integrable_norm_pow two_ne_zero)).mono'
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (f_square.aestronglyMeasurable.prodMk φ_square.aestronglyMeasurable))
        (.of_forall fun t => ((f t).le_opNorm _).trans ?_)
    change _ ≤ ‖f t‖ ^ 2 + ‖φ t‖ ^ 2
    nlinarith [sq_nonneg (‖f t‖ - ‖φ t‖), sq_nonneg ‖f t‖, sq_nonneg ‖φ t‖]
  let asked : tests V T →ₗ[ℝ] ℝ :=
    { toFun := fun φ => (∫ t in Icc 0 T, f t (φ.1 t)) + ⟪x, j (φ.1 0)⟫
      map_add' := fun φ ψ => by
        simp only [Submodule.coe_add, Pi.add_apply, map_add, inner_add_right]
        rw [integral_add (tested φ.2) (tested ψ.2)]
        ring
      map_smul' := fun r φ => by
        simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, real_inner_smul_right, smul_eq_mul,
          RingHom.id_apply]
        rw [integral_const_mul]
        ring }
  let pairing := (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).lpPairing (volume.restrict (Icc 0 T)) 2 2
  let E : ℝ := Real.exp (2 * κ * T)
  have E_pos : 0 < E := Real.exp_pos _
  have α_pos := form.positive
  obtain ⟨u, u_eq⟩ := exists_of_le form.equations asked
    (‖pairing‖ * ‖f_square.toLp‖ * (E / α) + ‖x‖ * √(2 * E * (E / α))) fun φ => by
      have φ_square := memLp_course_of_continuous φ.2.1.continuous T
      have control := form.le_equations T_nonneg φ
      change α * ‖φ_square.toLp‖ ^ 2 + ‖j (φ.1 0)‖ ^ 2 / 2 ≤
        ‖form.equations φ‖ * (E * ‖φ_square.toLp‖) at control
      have size : ‖φ_square.toLp‖ ≤ E / α * ‖form.equations φ‖ := by
        rcases (norm_nonneg φ_square.toLp).eq_or_lt with zero | positive
        · rw [← zero]
          positivity
        · rw [div_mul_eq_mul_div, le_div_iff₀ α_pos]
          refine le_of_mul_le_mul_right ?_ positive
          nlinarith [sq_nonneg ‖j (φ.1 0)‖]
      have start : ‖j (φ.1 0)‖ ≤ √(2 * E * (E / α)) * ‖form.equations φ‖ := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have := mul_le_mul_of_nonneg_left size (mul_nonneg (norm_nonneg (form.equations φ))
          E_pos.le)
        nlinarith [mul_nonneg α_pos.le (sq_nonneg ‖φ_square.toLp‖)]
      have first : |∫ t in Icc 0 T, f t (φ.1 t)| ≤
          ‖pairing‖ * ‖f_square.toLp‖ * ‖φ_square.toLp‖ := by
        have value : pairing f_square.toLp φ_square.toLp = ∫ t in Icc 0 T, f t (φ.1 t) := by
          rw [ContinuousLinearMap.lpPairing_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [f_square.coeFn_toLp, φ_square.coeFn_toLp] with t first second
          rw [first, second]
          rfl
        rw [← value]
        exact pairing.le_opNorm₂ _ _
      calc |asked φ| ≤ |∫ t in Icc 0 T, f t (φ.1 t)| + |⟪x, j (φ.1 0)⟫| := abs_add_le _ _
        _ ≤ ‖pairing‖ * ‖f_square.toLp‖ * (E / α * ‖form.equations φ‖) +
              ‖x‖ * (√(2 * E * (E / α)) * ‖form.equations φ‖) :=
            add_le_add (first.trans (mul_le_mul_of_nonneg_left size (by positivity)))
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left start (norm_nonneg _)))
        _ = _ := by ring
  refine ⟨u, Lp.memLp u, fun φ φ_mem => ?_⟩
  have := u_eq ⟨φ, φ_mem⟩
  rw [← Lp.toLp_coeFn u (Lp.memLp u), form.equations_apply] at this
  exact this

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace V]

/-- **Weak laws have solutions**, from every start and for every square-integrable rate `f`. -/
theorem exists_isWeakLaw (form : IsWeakForm j T a M α κ) (T_pos : 0 < T) (dense : DenseRange j)
    {f : ℝ → V →L[ℝ] ℝ} (f_square : MemLp f 2 (volume.restrict (Icc 0 T))) (x : H) :
    ∃ c v, IsWeakLaw j T c (fun t => f t - a t (v t)) ∧
      MemLp v 2 (volume.restrict (Icc 0 T)) ∧ (∀ᵐ t, t ∈ Icc 0 T → j (v t) = c t) ∧ c 0 = x := by
  obtain ⟨u, u_square, solves⟩ := form.exists_course T_pos.le f_square x
  have rate_square : MemLp (fun t => f t - a t (u t)) 2 (volume.restrict (Icc 0 T)) :=
    f_square.sub (form.memLp_apply u_square)
  have integrable {F : ℝ → V →L[ℝ] ℝ} (F_square : MemLp F 2 (volume.restrict (Icc 0 T))) (w : V) :
      IntegrableOn (fun t => F t w) (Icc 0 T) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).comp_memLp' F_square).integrable one_le_two
  -- the law against one field
  have one (w : V) : ∀ᵐ t, t ∈ Icc 0 T →
      ⟪j (u t), j w⟫ = ⟪x, j w⟫ + ∫ r in 0..t, (f r - a r (u r)) w := by
    have state : IntegrableOn (fun t => ⟪j (u t), j w⟫) (Icc 0 T) :=
      ((((innerSL ℝ).flip (j w)).comp j).comp_memLp' u_square).integrable one_le_two
    refine ae_eq_of_tests T_pos.le state (integrable rate_square w) fun θ θ_smooth θ_last => ?_
    have θ_mem : (fun t => θ t • w) ∈ tests V T :=
      ⟨θ_smooth.smul contDiff_const, by simp [θ_last]⟩
    have equation := solves _ θ_mem
    have θ_mul {q : ℝ → ℝ} (q_integrable : IntegrableOn q (Icc 0 T)) :
        IntegrableOn (fun t => θ t * q t) (Icc 0 T) :=
      q_integrable.continuousOn_mul θ_smooth.continuous.continuousOn isCompact_Icc
    have rate_mul : IntegrableOn (fun t => deriv θ t * ⟪j (u t), j w⟫) (Icc 0 T) :=
      state.continuousOn_mul (θ_smooth.continuous_deriv le_rfl).continuousOn isCompact_Icc
    have rewritten (t : ℝ) : a t (u t) (θ t • w) - ⟪j (deriv (fun t => θ t • w) t), j (u t)⟫ =
        θ t * a t (u t) w - deriv θ t * ⟪j (u t), j w⟫ := by
      rw [deriv_smul_const (θ_smooth.differentiable one_ne_zero t), map_smul, map_smul,
        real_inner_smul_left, real_inner_comm, smul_eq_mul]
    rw [integral_congr_ae (.of_forall rewritten)] at equation
    simp only [map_smul, smul_eq_mul, real_inner_smul_right] at equation
    rw [integral_sub (θ_mul (integrable (form.memLp_apply u_square) w)) rate_mul] at equation
    have difference : ∫ t in Icc 0 T, θ t * (f t - a t (u t)) w =
        (∫ t in Icc 0 T, θ t * f t w) - ∫ t in Icc 0 T, θ t * a t (u t) w := by
      rw [← integral_sub (θ_mul (integrable f_square w))
        (θ_mul (integrable (form.memLp_apply u_square) w))]
      simp only [sub_apply, mul_sub]
    rw [difference]
    linarith
  -- the law against all fields at once
  let G : Set ℝ := {t ∈ Icc 0 T | ∀ w,
    ⟪j (u t), j w⟫ = ⟪x, j w⟫ + ∫ r in 0..t, (f r - a r (u r)) w}
  have interval (w : V) (t) (t_mem : t ∈ Icc 0 T) :
      IntervalIntegrable (fun r => (f r - a r (u r)) w) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1]
    exact (integrable rate_square w).mono_set (Icc_subset_Icc_right t_mem.2)
  have all : ∀ᵐ t, t ∈ Icc 0 T → t ∈ G := by
    filter_upwards [ae_all_iff.mpr fun n => one (TopologicalSpace.denseSeq V n)]
      with t t_all t_mem
    refine ⟨t_mem, fun w => ?_⟩
    have rate_integrable : IntegrableOn (fun r => f r - a r (u r)) (Ioc 0 t) :=
      IntegrableOn.mono_set (rate_square.integrable one_le_two)
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t_mem.2))
    have same (w : V) :
        ∫ r in 0..t, (f r - a r (u r)) w = (∫ r in Ioc 0 t, (f r - a r (u r))) w := by
      rw [intervalIntegral.integral_of_le t_mem.1,
        ContinuousLinearMap.integral_apply rate_integrable]
    simp only [same] at t_all ⊢
    let total : V →L[ℝ] ℝ := ∫ r in Ioc 0 t, (f r - a r (u r))
    exact congrFun ((TopologicalSpace.denseRange_denseSeq V).equalizer
      (g := fun w => ⟪j (u t), j w⟫) (h := fun w => ⟪x, j w⟫ + total w) (by fun_prop)
      (by fun_prop) (funext fun n => t_all n t_mem)) w
  have path : IsWeakPath j T G u fun t => f t - a t (u t) := by
    refine ⟨fun t t_mem => t_mem.1, all, u_square, rate_square, fun s s_mem t t_mem φ => ?_⟩
    rw [inner_sub_right, real_inner_comm (j (u t)), t_mem.2, real_inner_comm (j (u s)), s_mem.2,
      add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (interval φ t t_mem.1) (interval φ s s_mem.1)]
  obtain ⟨c, law, same, start⟩ := path.exists_isWeakLaw T_pos fun t t_mem => t_mem.2
  refine ⟨c, u, law, u_square, same, dense.equalizer (g := fun y => ⟪c 0, y⟫) (h := fun y => ⟪x, y⟫)
    (by fun_prop) (by fun_prop) (funext start) |> fun same => ext_inner_right ℝ (congrFun same)⟩

end IsWeakForm

end MicroSimulator

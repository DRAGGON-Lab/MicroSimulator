module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn /- inverses -/
public import MicroSimulator.Flow.Stokes.Squeeze /- displaced, smear, ClingsWeakly -/

/-!
# A weak motion carried from one device to another

A motion that clings weakly to the walls of a device is known only by its integrals against smooth
fields. Read it at the displaced places `Φ x` of a second device, turned and scaled by the cofactors
of `∇Φ`. If what `Φ` leads into the fluid of the first device is in the fluid of the second, and `Φ`
keeps the planes of the ports, then what is read clings weakly to the walls of the second device,
`HasSlope.carried`, and is not compressed, `Conserves.carried`. To see this, bring each smooth field
of the second device back to the first by the inverse of `Φ` and change variables.

If `Φ` moves every place a little along a smooth field, what is read is near the motion in the mean
square, with its slopes, `exists_carried_near`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace MicroSimulator

/-! ### Displaced places and back -/

/-- **A displacement that can be undone** smoothly, and turns no small volume inside out. -/
structure Undoes (Φ Ψ : ℝ³ → ℝ³) : Prop where
  /-- the displacement is smooth -/
  smooth : ContDiff ℝ ∞ Φ
  /-- so is the way back -/
  smooth' : ContDiff ℝ ∞ Ψ
  /-- a place that comes back is where it was -/
  left : ∀ x, Ψ (Φ x) = x
  /-- from either side -/
  right : ∀ y, Φ (Ψ y) = y
  /-- a small volume takes up some room -/
  swells : ∀ x, 0 < swelling Φ x

namespace Undoes

variable {Φ Ψ : ℝ³ → ℝ³} (undoes : Undoes Φ Ψ)
include undoes

/-- **Volumes change** by the determinant of the slope. -/
theorem integral_comp {Ω Ω' : Set ℝ³} (measurable : MeasurableSet Ω)
    (measurable' : MeasurableSet Ω') (into : ∀ x, Φ x ∈ Ω → x ∈ Ω')
    {f : ℝ³ → ℝ} (zero : ∀ y ∉ Ω, f y = 0) :
    ∫ x in Ω', swelling Φ x * f (Φ x) = ∫ y in Ω, f y := by
  have back : MeasurableSet (Φ ⁻¹' Ω) := undoes.smooth.continuous.measurable measurable
  have image : Φ '' (Φ ⁻¹' Ω) = Ω := image_preimage_eq _ fun y => ⟨Ψ y, undoes.right y⟩
  have injective : InjOn Φ (Φ ⁻¹' Ω) := (Function.LeftInverse.injective undoes.left).injOn
  have change := integral_image_eq_integral_abs_det_fderiv_smul volume back
    (fun x _ => ((undoes.smooth.differentiable (by simp) x).hasFDerivAt).hasFDerivWithinAt)
      injective f
  rw [image] at change
  rw [change]
  simp only [det_fderiv, abs_of_pos (undoes.swells _), smul_eq_mul]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurable' into fun x x_mem => ?_)
  rw [zero _ x_mem.2, mul_zero]

end Undoes

namespace Device

variable {σ : Type*} {device device' : Device σ} {axis : σ → Fin 3} {Φ Ψ : ℝ³ → ℝ³}
  {u : ℝ³ → ℝ³} {G : ℝ³ → VelocityGradient}

variable (device) in
/-- **The slopes of a velocity**, as far as integrals over a device tell, where it vanishes at the
walls. -/
def HasSlope (axis : σ → Fin 3) (u : ℝ³ → ℝ³) (G : ℝ³ → VelocityGradient) : Prop :=
  ∀ S, device.IsTestStress axis S → ∫ x in device.Ω, ⟪S x, G x⟫ + ⟪stressDiv S x, u x⟫ = 0

variable (device) in
/-- **A velocity that conserves volume** in a device, as far as integrals tell. -/
def Conserves (u : ℝ³ → ℝ³) : Prop :=
  ∀ q, device.untied.IsTestSolute 0 q → ∫ x in device.Ω, ⟪∇ q x, u x⟫ = 0

/-- For a velocity field of the device this says that it passes. -/
theorem passes_iff_conserves {u : Lp ℝ³ 2 device.volume} :
    device.Passes u ↔ device.Conserves u :=
  forall_congr' fun _ => forall_congr' fun test => by rw [test.integral_inner_gradient]

/-- What is the same in the fluid does the same work. -/
theorem HasSlope.congr {u' : ℝ³ → ℝ³} {G' : ℝ³ → VelocityGradient}
    (has : device.HasSlope axis u G)
    (same : u =ᵐ[MeasureTheory.volume.restrict device.Ω] u')
    (same' : G =ᵐ[MeasureTheory.volume.restrict device.Ω] G') :
    device.HasSlope axis u' G' := fun S test => by
  rw [← has S test]
  refine integral_congr_ae ?_
  filter_upwards [same, same'] with x x_eq x_eq'
  rw [x_eq, x_eq']

/-- And conserves volume as well. -/
theorem Conserves.congr {u' : ℝ³ → ℝ³} (conserves : device.Conserves u)
    (same : u =ᵐ[MeasureTheory.volume.restrict device.Ω] u') :
    device.Conserves u' := fun q test => by
  rw [← conserves q test]
  refine integral_congr_ae ?_
  filter_upwards [same] with x x_eq
  rw [x_eq]

variable (device device' axis Φ Ψ) in
/-- **A displacement that carries a device into another**: what it leads into the fluid is fluid of
the other, and near the ports it keeps the plane of the port and does not lean. -/
structure CarriesMotion : Prop where
  /-- what leads into the fluid is fluid -/
  into : ∀ x, Φ x ∈ device.Ω → x ∈ device'.Ω
  /-- a port is read from the port of the other -/
  port : ∀ i, ∀ x ∈ device.port i, Ψ x ∈ device'.port i
  /-- near a port the displacement keeps its plane -/
  level : ∀ i, ∀ x ∈ device.port i, ∀ᶠ z in 𝓝 (Ψ x), ∀ j, j ≠ axis i → stretch Φ (axis i) j z = 0
  /-- and moves all places above one another alike -/
  upright : ∀ i, ∀ x ∈ device.port i, ∀ᶠ z in 𝓝 (Ψ x), ∀ b, b ≠ axis i → stretch Φ b (axis i) z = 0

/-- **The velocity as the other device reads it**, turned so that it is not compressed. -/
noncomputable def carried (Φ u : ℝ³ → ℝ³) : ℝ³ → ℝ³ := displaced Φ fun b x => u x b

/-- **Its slopes**, by the product rule and the chain rule. -/
noncomputable def carriedSlope (Φ u : ℝ³ → ℝ³) (G : ℝ³ → VelocityGradient) (x : ℝ³) :
    VelocityGradient :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun a =>
    ∑ b, (fderiv ℝ (cofactor Φ a b) x (EuclideanSpace.single j 1) * u (Φ x) b +
      ∑ c, cofactor Φ a b x * stretch Φ c j x * G (Φ x) c b)

/-- The inner product of three coordinates. -/
private theorem inner_eq (v w : ℝ³) : ⟪v, w⟫ = ∑ a, v a * w a := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The inner product of two slopes. -/
private theorem inner_eq' (S G : VelocityGradient) : ⟪S, G⟫ = ∑ j, ∑ a, S j a * G j a := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => inner_eq _ _

/-- The slope of one entry of a smooth stress. -/
private theorem fderiv_entry {S : ℝ³ → VelocityGradient} (smooth : ContDiff ℝ ∞ S) (j a : Fin 3)
    (x v : ℝ³) : fderiv ℝ (fun x => S x j a) x v = fderiv ℝ S x v j a := by
  let entry : VelocityGradient →L[ℝ] ℝ :=
    (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ³) j)
  have whole := entry.hasFDerivAt.comp x (smooth.differentiable (by simp) x).hasFDerivAt
  exact congrArg (· v) whole.fderiv

/-- An entry of a smooth stress is smooth. -/
private theorem contDiff_entry {S : ℝ³ → VelocityGradient} (smooth : ContDiff ℝ ∞ S)
    (j a : Fin 3) : ContDiff ℝ ∞ fun x => S x j a :=
  ((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).comp
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ³) j)).contDiff.comp smooth

/-- **A velocity that conserves volume does so when it is carried.** -/
theorem Conserves.carried (undoes : Undoes Φ Ψ) (carries : CarriesMotion device device' axis Φ Ψ)
    (zero : ∀ x ∉ device.Ω, u x = 0) (conserves : device.Conserves u) :
    device'.Conserves (Device.carried Φ u) := by
  intro q test
  have test' : device.untied.IsTestSolute 0 (q ∘ Ψ) := by
    obtain ⟨ρ, stands⟩ := test.at_port
    refine ⟨test.smooth.comp undoes.smooth', ?_, 0, fun i => ?_⟩
    · exact test.compact.comp_homeomorph ⟨⟨Ψ, Φ, undoes.right, undoes.left⟩,
        undoes.smooth'.continuous, undoes.smooth.continuous⟩
    · refine eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_
      exact undoes.smooth'.continuous.continuousAt.eventually
        (eventually_nhdsSet_iff_forall.mp (stands i) _ (carries.port i x x_mem))
  rw [← conserves _ test', ← undoes.integral_comp device.open_Ω.measurableSet
    device'.open_Ω.measurableSet carries.into fun y y_mem => by rw [zero y y_mem, inner_zero_right]]
  refine integral_congr_ae (.of_forall fun x => ?_)
  -- the slope of the field in terms of the slope of what it is carried to
  have chain (a : Fin 3) : fderiv ℝ q x (EuclideanSpace.single a 1) =
      ∑ c, stretch Φ c a x * fderiv ℝ (q ∘ Ψ) (Φ x) (EuclideanSpace.single c 1) := by
    have same : (q ∘ Ψ) ∘ Φ = q := funext fun x => congrArg q (undoes.left x)
    have whole := ((test'.smooth.differentiable (by simp) (Φ x)).hasFDerivAt.comp x
      (undoes.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [same] at whole
    have split : fderiv ℝ Φ x (EuclideanSpace.single a 1) =
        ∑ c, stretch Φ c a x • (EuclideanSpace.single c 1 : ℝ³) := by
      ext d
      simp [stretch, Pi.single_apply]
    rw [whole, ContinuousLinearMap.comp_apply, split, map_sum]
    simp
  simp only [inner_eq, gradient_apply, chain, Device.carried, displaced]
  calc _ = ∑ b, ∑ c, (∑ a, cofactor Φ a b x * stretch Φ c a x) *
        (fderiv ℝ (q ∘ Ψ) (Φ x) (EuclideanSpace.single c 1) * u (Φ x) b) := by
        simp only [Fin.sum_univ_three]
        ring
    _ = _ := by simp [sum_cofactor_mul_stretch, Finset.mul_sum]

/-- **The slopes of a velocity are carried with it.** -/
theorem HasSlope.carried (undoes : Undoes Φ Ψ) (carries : CarriesMotion device device' axis Φ Ψ)
    (zero : ∀ x ∉ device.Ω, u x = 0) (zero' : ∀ x ∉ device.Ω, G x = 0)
    (has : device.HasSlope axis u G) :
    device'.HasSlope axis (Device.carried Φ u) (carriedSlope Φ u G) := by
  intro S test
  -- the stress on one coordinate of the velocity, and the stress that is carried to it
  let P (b j : Fin 3) (x : ℝ³) : ℝ := ∑ a, S x j a * cofactor Φ a b x
  let w (b c : Fin 3) (y : ℝ³) : ℝ := (∑ j, P b j (Ψ y) * stretch Φ c j (Ψ y)) / swelling Φ (Ψ y)
  have P_smooth (b j) : ContDiff ℝ ∞ (P b j) := ContDiff.sum fun a _ =>
    (contDiff_entry test.smooth j a).mul (contDiff_cofactor undoes.smooth a b)
  have swelling_smooth : ContDiff ℝ ∞ (swelling Φ) := ContDiff.sum fun a _ =>
    (contDiff_cofactor undoes.smooth a 0).mul (contDiff_stretch undoes.smooth 0 a)
  have w_smooth (b c) : ContDiff ℝ ∞ (w b c) :=
    ((ContDiff.sum fun j _ => (P_smooth b j).mul (contDiff_stretch undoes.smooth c j)).div
      swelling_smooth fun x => (undoes.swells x).ne').comp undoes.smooth'
  have w_eq (b c) (x : ℝ³) :
      swelling Φ x * w b c (Φ x) = ∑ j, P b j x * stretch Φ c j x := by
    simp only [w, undoes.left]
    exact mul_div_cancel₀ _ (undoes.swells x).ne'
  let S' (y : ℝ³) : VelocityGradient := WithLp.toLp 2 fun c => WithLp.toLp 2 fun b => w b c y
  have S'_smooth : ContDiff ℝ ∞ S' :=
    contDiff_piLp' 2 fun c => contDiff_piLp' 2 fun b => w_smooth b c
  have test' : device.IsTestStress axis S' := by
    refine ⟨S'_smooth, ?_, fun i x x_mem => ?_⟩
    · let back : ℝ³ ≃ₜ ℝ³ := ⟨⟨Ψ, Φ, undoes.right, undoes.left⟩,
        undoes.smooth'.continuous, undoes.smooth.continuous⟩
      refine (test.compact.comp_homeomorph back).mono fun y some => ?_
      contrapose! some
      have none : S (Ψ y) = 0 := not_not.mp some
      simp only [Function.mem_support, not_not]
      ext c b
      simp [S', w, P, none]
    · have here := undoes.smooth'.continuous.continuousAt.eventually
        ((test.free i _ (carries.port i x x_mem)).and
          ((carries.level i x x_mem).and (carries.upright i x x_mem)))
      filter_upwards [here] with y ⟨free, level, upright⟩
      -- only the pull along the axis crosses the port, and there is none
      have single (a : Fin 3) (ne : a ≠ axis i) : cofactor Φ a (axis i) (Ψ y) = 0 := by
        have each : ∀ n a : Fin 3, a ≠ n → (∀ b, b ≠ n → stretch Φ b n (Ψ y) = 0) →
            cofactor Φ a n (Ψ y) = 0 := by
          intro n a ne none
          have one := none (n + 1) (by fin_cases n <;> simp)
          have two := none (n + 2) (by fin_cases n <;> simp)
          fin_cases n <;> fin_cases a <;> simp_all [cofactor]
        exact each _ a ne upright
      have pull : P (axis i) (axis i) (Ψ y) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases same : a = axis i
        · rw [same, free, zero_mul]
        · rw [single a same, mul_zero]
      change (∑ j, P (axis i) j (Ψ y) * stretch Φ (axis i) j (Ψ y)) / swelling Φ (Ψ y) = 0
      rw [Finset.sum_eq_zero fun j _ => ?_, zero_div]
      by_cases same : j = axis i
      · rw [same, pull, zero_mul]
      · rw [level j same, mul_zero]
  rw [← has _ test', ← undoes.integral_comp device.open_Ω.measurableSet
    device'.open_Ω.measurableSet carries.into fun y y_mem => by
      rw [zero y y_mem, zero' y y_mem, inner_zero_right, inner_zero_right, add_zero]]
  refine integral_congr_ae (.of_forall fun x => ?_)
  -- the divergence of what pulls on one coordinate, in both devices
  have pulled (b : Fin 3) : ∑ j, fderiv ℝ (P b j) x (EuclideanSpace.single j 1) =
      swelling Φ x * ∑ c, fderiv ℝ (w b c) (Φ x) (EuclideanSpace.single c 1) := by
    rw [← div_displaced undoes.smooth (w_smooth b) x]
    refine Finset.sum_congr rfl fun j _ => ?_
    have same : P b j = fun x => displaced Φ (w b) x j := by
      funext x
      change _ = ∑ c, cofactor Φ j c x * w b c (Φ x)
      have ne := (undoes.swells x).ne'
      refine mul_left_cancel₀ ne ?_
      calc swelling Φ x * P b j x
          = ∑ k, (∑ c, cofactor Φ j c x * stretch Φ c k x) * P b k x := by
            simp [sum_cofactor_mul_stretch']
        _ = ∑ c, cofactor Φ j c x * ∑ k, P b k x * stretch Φ c k x := by
            simp only [Fin.sum_univ_three]
            ring
        _ = _ := by
            simp only [← w_eq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => by ring
    rw [same]
    have whole := ((contDiff_displaced undoes.smooth (w_smooth b)).differentiable
      (by simp) x).hasFDerivAt
    exact congrArg (· (EuclideanSpace.single j (1 : ℝ)))
      ((EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x whole).fderiv
  have expand (b j : Fin 3) : fderiv ℝ (P b j) x (EuclideanSpace.single j 1) =
      ∑ a, (S x j a * fderiv ℝ (cofactor Φ a b) x (EuclideanSpace.single j 1) +
        cofactor Φ a b x * fderiv ℝ S x (EuclideanSpace.single j 1) j a) := by
    have term (a : Fin 3) := (((contDiff_entry test.smooth j a).differentiable
      (by simp) x).hasFDerivAt.mul ((contDiff_cofactor undoes.smooth a b).differentiable
        (by simp) x).hasFDerivAt)
    have sum := (HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => term a).fderiv
    change fderiv ℝ (fun x => ∑ a, ((fun x => S x j a) * cofactor Φ a b) x) x _ = _
    rw [sum, sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← fderiv_entry test.smooth]
    rfl
  have divergence (b : Fin 3) : stressDiv S' (Φ x) b =
      ∑ c, fderiv ℝ (w b c) (Φ x) (EuclideanSpace.single c 1) := by
    simp only [stressDiv, Fin.sum_univ_three, PiLp.add_apply, ← fderiv_entry S'_smooth]
    rfl
  have divergence' (a : Fin 3) : stressDiv S x a =
      ∑ j, fderiv ℝ S x (EuclideanSpace.single j 1) j a := by
    simp only [stressDiv, Fin.sum_univ_three, PiLp.add_apply]
  simp only [inner_eq, inner_eq', divergence, divergence']
  calc _ = ∑ b, (∑ j, fderiv ℝ (P b j) x (EuclideanSpace.single j 1)) * u (Φ x) b +
        ∑ c, ∑ b, (∑ j, P b j x * stretch Φ c j x) * G (Φ x) c b := by
        simp only [expand]
        simp only [P, Device.carried, carriedSlope, displaced, Fin.sum_univ_three]
        ring
    _ = _ := by
        simp only [pulled, ← w_eq]
        simp only [S', mul_add, Finset.mul_sum, Finset.sum_mul]
        rw [add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
        · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

end Device

/-! ### A small displacement -/

variable {ν Φ : ℝ³ → ℝ³}

/-- **A small nudge can be undone.** -/
theorem exists_undoes (smooth : ContDiff ℝ ∞ ν) (compact : HasCompactSupport ν) :
    ∃ T > 0, ∀ t ∈ Icc 0 T, ∃ Ψ, Undoes (nudge ν t) Ψ := by
  obtain ⟨C, C_nonneg, near⟩ := exists_cofactor_near smooth compact
  obtain ⟨K, K_le⟩ := (compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (smooth.continuous_fderiv (by simp))
  have K_nonneg : 0 ≤ K := (norm_nonneg _).trans (K_le 0)
  refine ⟨min 1 (min (1 / (4 * (C + 1))) (1 / (2 * (K + 1)))), by positivity, fun t t_mem => ?_⟩
  have t_one : t ≤ 1 := t_mem.2.trans (min_le_left _ _)
  have t_C : t * (4 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (t_mem.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have t_K : t * (2 * (K + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (t_mem.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have whole := contDiff_nudge smooth t
  have swells (x : ℝ³) : 0 < swelling (nudge ν t) x := by
    have close (a : Fin 3) := abs_le.mp ((near t ⟨t_mem.1, t_one⟩ x a 0).2.2 0 a)
    have zero := (close 0).1
    have one := (close 1).1
    have two := (close 2).1
    simp only [ite_true, mul_one, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      ite_false, zero_mul, sub_zero] at zero one two
    rw [swelling, Fin.sum_univ_three]
    nlinarith [t_mem.1]
  -- the nudge is near the identity in the sense of Lipschitz
  have approximates : ApproximatesLinearOn (nudge ν t)
      ((ContinuousLinearEquiv.refl ℝ ℝ³ : ℝ³ ≃L[ℝ] ℝ³) : ℝ³ →L[ℝ] ℝ³) univ (1 / 2 : ℝ≥0) := by
    intro x _ y _
    have moved := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ν) (C := K)
      (fun x _ => smooth.differentiable (by simp) x) (fun x _ => K_le x) (mem_univ y) (mem_univ x)
    have split : nudge ν t x - nudge ν t y -
        ((ContinuousLinearEquiv.refl ℝ ℝ³ : ℝ³ ≃L[ℝ] ℝ³) : ℝ³ →L[ℝ] ℝ³) (x - y) =
          t • (ν x - ν y) := by
      simp only [nudge, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id, smul_sub]
      abel
    rw [split, norm_smul, Real.norm_of_nonneg t_mem.1]
    have half : t * K ≤ 1 / 2 := by nlinarith [t_mem.1]
    calc t * ‖ν x - ν y‖ ≤ t * (K * ‖x - y‖) := mul_le_mul_of_nonneg_left moved t_mem.1
      _ = t * K * ‖x - y‖ := (mul_assoc _ _ _).symm
      _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right half (norm_nonneg _)
      _ = _ := by push_cast; rfl
  let undo := approximates.toHomeomorph (nudge ν t) (.inr (by
    have unit : ‖((ContinuousLinearEquiv.refl ℝ ℝ³).symm : ℝ³ →L[ℝ] ℝ³)‖₊ = 1 :=
      NNReal.eq ContinuousLinearMap.norm_id
    rw [unit, inv_one]
    exact NNReal.half_lt_self one_ne_zero))
  have ne (x : ℝ³) : (fderiv ℝ (nudge ν t) x).det ≠ 0 := by
    rw [det_fderiv]
    exact (swells x).ne'
  refine ⟨undo.symm, whole, ?_, undo.symm_apply_apply, undo.apply_symm_apply, swells⟩
  refine undo.contDiff_symm
    (f₀' := fun x => (fderiv ℝ (nudge ν t) x).toContinuousLinearEquivOfDetNeZero (ne x))
      (fun x => ?_) whole
  rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact (whole.differentiable (by simp) x).hasFDerivAt

/-- **A field that is read at places that are not crowded** is not much larger. -/
theorem eLpNorm_comp_le {f : ℝ³ → ℝ} (measurable : StronglyMeasurable f) {Ω Ω' : Set ℝ³}
    (measurable_Ω : MeasurableSet Ω) (into : ∀ x ∈ Ω, Φ x ∈ Ω') (smooth : Differentiable ℝ Φ)
    (injective : Function.Injective Φ) (spread : ∀ x, 1 / 8 ≤ |(fderiv ℝ Φ x).det|) :
    eLpNorm (fun x => f (Φ x)) 2 (volume.restrict Ω) ≤ 3 * eLpNorm f 2 (volume.restrict Ω') := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.mp ?_
  have read := measurable.comp_measurable smooth.continuous.measurable
  rw [mul_pow, eLpNorm_two_sq (f := fun x => f (Φ x)) read.aestronglyMeasurable,
    eLpNorm_two_sq measurable.aestronglyMeasurable]
  have change := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurable_Ω
    (fun x _ => (smooth x).hasFDerivAt.hasFDerivWithinAt) injective.injOn fun z => ‖f z‖ₑ ^ 2
  calc ∫⁻ x in Ω, ‖f (Φ x)‖ₑ ^ 2
      ≤ ∫⁻ x in Ω, 8 * (ENNReal.ofReal |(fderiv ℝ Φ x).det| * ‖f (Φ x)‖ₑ ^ 2) := by
        refine lintegral_mono fun x => ?_
        rw [← mul_assoc]
        refine le_mul_of_one_le_left' ?_
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_le_ofReal]
        linarith [spread x]
    _ = 8 * ∫⁻ z in Φ '' Ω, ‖f z‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (by norm_num), change]
    _ ≤ 3 ^ 2 * ∫⁻ z in Ω', ‖f z‖ₑ ^ 2 := by
        refine mul_le_mul' (by norm_num) (lintegral_mono_set ?_)
        rintro _ ⟨x, x_mem, rfl⟩
        exact into x x_mem

/-- **Read at places that are a little displaced**, a field is near itself in the mean square. -/
theorem exists_eLpNorm_comp_sub_le {f : ℝ³ → ℝ} (measurable : StronglyMeasurable f)
    (mem : MemLp f 2) {κ : ℝ≥0∞} (κ_pos : κ ≠ 0) :
    ∃ δ > 0, ∀ Φ : ℝ³ → ℝ³, Differentiable ℝ Φ → Function.Injective Φ →
      (∀ x, 1 / 8 ≤ |(fderiv ℝ Φ x).det|) → (∀ x, ‖Φ x - x‖ ≤ δ) →
        eLpNorm (fun x => f (Φ x) - f x) 2 ≤ κ := by
  obtain ⟨δ, δ_pos, near⟩ :=
    exists_eLpNorm_smear_sub_le mem (κ := κ / 4) (ENNReal.div_pos κ_pos (by norm_num)).ne'
  refine ⟨δ, δ_pos, fun Φ smooth injective spread moved => ?_⟩
  have r_mem : δ / 2 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
  have smeared := (contDiff_smear r_mem.1 (mem.locallyIntegrable one_le_two)).continuous
  have here := near _ r_mem id differentiable_id Function.injective_id
    (fun x => by norm_num [ContinuousLinearMap.det]) fun x => by simpa using δ_pos.le
  have rest : StronglyMeasurable fun x => f x - smear (δ / 2) f x :=
    measurable.sub smeared.stronglyMeasurable
  have first := eLpNorm_comp_le rest MeasurableSet.univ (fun x _ => mem_univ _) smooth injective
    spread
  have turned : eLpNorm (fun x => f x - smear (δ / 2) f x) 2 ≤ κ / 4 :=
    (eLpNorm_sub_comm f (smear (δ / 2) f) 2 volume).trans_le here
  rw [Measure.restrict_univ] at first
  have split : (fun x => f (Φ x) - f x) = (fun x => f (Φ x) - smear (δ / 2) f (Φ x)) +
      fun x => smear (δ / 2) f (Φ x) - f x := by
    funext x
    simp
  rw [split]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add (first.trans (mul_le_mul_right turned _))
    (near _ r_mem Φ smooth injective spread moved)).trans_eq ?_)
  calc 3 * (κ / 4) + κ / 4 = 4 * (κ / 4) := by ring
    _ = κ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

namespace Device

/-- **What is carried by a small nudge is near what it was**, with its slopes. -/
theorem exists_carried_near (smooth : ContDiff ℝ ∞ ν) (compact : HasCompactSupport ν)
    {u : ℝ³ → ℝ³} {G : ℝ³ → VelocityGradient} (u_measurable : StronglyMeasurable u)
    (G_measurable : StronglyMeasurable G) (u_mem : MemLp u 2) (G_mem : MemLp G 2) {κ : ℝ≥0∞}
    (κ_pos : κ ≠ 0) :
    ∃ T > 0, ∀ t ∈ Ioc 0 T,
      (StronglyMeasurable (carried (nudge ν t) u) ∧ StronglyMeasurable
        (carriedSlope (nudge ν t) u G)) ∧
      (∀ a, eLpNorm (fun x => carried (nudge ν t) u x a - u x a) 2 ≤ κ) ∧
        ∀ j a, eLpNorm (fun x => carriedSlope (nudge ν t) u G x j a - G x j a) 2 ≤ κ := by
  obtain ⟨T, T_pos, spreads⟩ := exists_nudge_spreads smooth compact
  obtain ⟨C, C_nonneg, near⟩ := exists_cofactor_near smooth compact
  obtain ⟨B, B_le⟩ := compact.exists_bound_of_continuous smooth.continuous
  -- the velocity and its slopes, in one family
  let F : Fin 3 ⊕ (Fin 3 × Fin 3) → ℝ³ → ℝ := Sum.elim (fun a x => u x a) fun p x => G x p.1 p.2
  have entry (p : Fin 3 × Fin 3) : Continuous fun S : VelocityGradient => S p.1 p.2 :=
    (PiLp.continuous_apply 2 _ p.2).comp (PiLp.continuous_apply 2 _ p.1)
  have F_measurable (k) : StronglyMeasurable (F k) := by
    rcases k with a | p
    exacts [(PiLp.continuous_apply 2 _ a).comp_stronglyMeasurable u_measurable,
      (entry p).comp_stronglyMeasurable G_measurable]
  have F_mem (k) : MemLp (F k) 2 := by
    rcases k with a | p
    · exact (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).comp_memLp' u_mem
    · exact ((EuclideanSpace.proj p.2 : ℝ³ →L[ℝ] ℝ).comp
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ³) p.1 : VelocityGradient →L[ℝ] ℝ³)).comp_memLp' G_mem
  choose δ δ_pos close using fun k =>
    exists_eLpNorm_comp_sub_le (F_measurable k) (F_mem k) (ENNReal.half_pos κ_pos).ne'
  let M : ℝ≥0∞ := ∑ k, 3 * eLpNorm (F k) 2
  have M_top : M ≠ ⊤ := ENNReal.sum_ne_top.mpr fun k _ =>
    ENNReal.mul_ne_top (by norm_num) (F_mem k).eLpNorm_ne_top
  have shrinks : Tendsto (fun t : ℝ => t * B) (𝓝[>] 0) (𝓝 0) := by
    have line : Continuous fun t : ℝ => t * B := by fun_prop
    simpa using (line.tendsto 0).mono_left nhdsWithin_le_nhds
  have fades : Tendsto (fun t : ℝ => ENNReal.ofReal (C * t) * M) (𝓝[>] 0) (𝓝 0) := by
    have line : Continuous fun t : ℝ => C * t := by fun_prop
    have whole := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (line.tendsto 0)) (.inr M_top)
    simp only [mul_zero, ENNReal.ofReal_zero, zero_mul] at whole
    exact whole.mono_left nhdsWithin_le_nhds
  have early {b : ℝ} (b_pos : 0 < b) : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 b := Ioc_mem_nhdsGT b_pos
  have soon := ((((early T_pos).and (early one_pos)).and
      (eventually_all.mpr fun k => shrinks.eventually (gt_mem_nhds (δ_pos k)))).and
        (fades.eventually (gt_mem_nhds (ENNReal.half_pos κ_pos))))
  obtain ⟨T', T'_pos, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp soon
  refine ⟨T', T'_pos, fun t t_mem => ?_⟩
  obtain ⟨⟨⟨t_T, t_one⟩, t_δ⟩, t_M⟩ := sub t_mem
  have t_unit : t ∈ Icc (0 : ℝ) 1 := ⟨t_one.1.le, t_one.2⟩
  have whole := contDiff_nudge smooth t
  have differentiable : Differentiable ℝ (nudge ν t) := whole.differentiable (by simp)
  obtain ⟨injective, spread⟩ := spreads t ⟨t_T.1.le, t_T.2⟩
  let read (k) (x : ℝ³) : ℝ := F k (nudge ν t x)
  have read_measurable (k) : StronglyMeasurable (read k) :=
    (F_measurable k).comp_measurable whole.continuous.measurable
  have read_near (k) : eLpNorm (fun x => read k x - F k x) 2 ≤ κ / 2 :=
    close k _ differentiable injective spread fun x => by
      simp only [nudge, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t_one.1.le]
      exact (mul_le_mul_of_nonneg_left (B_le x) t_one.1.le).trans (t_δ k).le
  have read_le (k) : eLpNorm (read k) 2 ≤ 3 * eLpNorm (F k) 2 := by
    simpa using eLpNorm_comp_le (F_measurable k) MeasurableSet.univ (fun x _ => mem_univ _)
      differentiable injective spread
  have total : ∑ k, eLpNorm (read k) 2 ≤ M := Finset.sum_le_sum fun k _ => read_le k
  have cofactor_continuous (a b : Fin 3) : Continuous (cofactor (nudge ν t) a b) :=
    (contDiff_cofactor whole a b).continuous
  have slope_continuous (a b j : Fin 3) : Continuous fun x =>
      fderiv ℝ (cofactor (nudge ν t) a b) x (EuclideanSpace.single j 1) :=
    ((contDiff_cofactor whole a b).continuous_fderiv (by simp)).clm_apply continuous_const
  have stretch_continuous (c j : Fin 3) : Continuous (stretch (nudge ν t) c j) :=
    (contDiff_stretch whole c j).continuous
  -- a sum of small shares of what is read, and what is read beside the field
  have small {e : Fin 3 ⊕ (Fin 3 × Fin 3) → ℝ³ → ℝ} (e_le : ∀ k x, |e k x| ≤ C * t)
      (e_continuous : ∀ k, Continuous (e k)) {f : ℝ³ → ℝ} {k}
      (split : f = (fun x => ∑ k, e k x * read k x) + fun x => read k x - F k x) :
      eLpNorm f 2 ≤ κ := by
    rw [split]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_sum_mul_le e_le e_continuous
      fun k => (read_measurable k).aestronglyMeasurable).trans
        ((mul_le_mul_right total _).trans t_M.le)) (read_near k)).trans_eq (ENNReal.add_halves κ))
  have none (x : ℝ³) (t_nonneg : 0 ≤ C * t) : |(0 : ℝ)| ≤ C * t := by simpa using t_nonneg
  have t_nonneg : 0 ≤ C * t := mul_nonneg C_nonneg t_unit.1
  refine ⟨⟨?_, ?_⟩, fun a => ?_, fun j a => ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      (measurable_pi_iff.mpr fun a => ?_).stronglyMeasurable
    exact (Finset.stronglyMeasurable_fun_sum _ fun b _ =>
      (cofactor_continuous a b).stronglyMeasurable.mul (read_measurable (.inl b))).measurable
  · refine (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      (measurable_pi_iff.mpr fun j => ((PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
        (measurable_pi_iff.mpr fun a => ?_).stronglyMeasurable).measurable).stronglyMeasurable
    exact (Finset.stronglyMeasurable_fun_sum _ fun b _ =>
      ((slope_continuous a b j).stronglyMeasurable.mul (read_measurable (.inl b))).add
        (Finset.stronglyMeasurable_fun_sum _ fun c _ => ((cofactor_continuous a b).mul
          (stretch_continuous c j)).stronglyMeasurable.mul (read_measurable (.inr (c, b))))
      ).measurable
  · refine small (k := .inl a) (e := Sum.elim
      (fun b x => cofactor (nudge ν t) a b x - if a = b then 1 else 0) fun _ _ => 0) ?_ ?_ ?_
    · rintro (b | p) x
      exacts [(near t t_unit x a b).1, none x t_nonneg]
    · rintro (b | p)
      exacts [(cofactor_continuous a b).sub continuous_const, continuous_const]
    · funext x
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
        add_zero, Pi.add_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      change (∑ b, cofactor (nudge ν t) a b x * read (.inl b) x) - F (.inl a) x = _
      ring
  · refine small (k := .inr (j, a)) (e := Sum.elim
      (fun b x => fderiv ℝ (cofactor (nudge ν t) a b) x (EuclideanSpace.single j 1))
      fun p x => cofactor (nudge ν t) a p.2 x * stretch (nudge ν t) p.1 j x -
        (if a = p.2 then 1 else 0) * (if p.1 = j then 1 else 0)) ?_ ?_ ?_
    · rintro (b | p) x
      exacts [(near t t_unit x a b).2.1 j, (near t t_unit x a p.2).2.2 p.1 j]
    · rintro (b | p)
      exacts [slope_continuous a b j,
        ((cofactor_continuous a p.2).mul (stretch_continuous p.1 j)).sub continuous_const]
    · funext x
      have value : carriedSlope (nudge ν t) u G x j a = ∑ b,
          (fderiv ℝ (cofactor (nudge ν t) a b) x (EuclideanSpace.single j 1) * read (.inl b) x +
            ∑ c, cofactor (nudge ν t) a b x * stretch (nudge ν t) c j x * read (.inr (c, b)) x) :=
        rfl
      have here : F (.inr (j, a)) x = G x j a := rfl
      rw [value, ← here, Pi.add_apply, Finset.sum_add_distrib]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_mul, Finset.sum_sub_distrib,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm (f := fun b c => cofactor (nudge ν t) a b x *
        stretch (nudge ν t) c j x * read (.inr (c, b)) x)]
      simp
      ring

end Device

end MicroSimulator

module

public import MicroSimulator.Flow.Resolved.Inflow /- force_one, tile -/
public import MicroSimulator.Transport.Signals.Solutes /- contDiff_gradient -/

/-!
# Velocities of the faces as a field

A solver knows the velocity on the faces of a grid alone. This module makes a velocity field of
them, `FluidGrid.extend`: within each site the component along an axis goes linearly from the
velocity of the lower face to that of the upper.

The components jump from one site to the next only where they run along the face between the two, so
what leaves one site enters the other. So the slope of a smooth pressure does on the field what the
ports do by their levels, less what the pressure makes of the volume that the sites gain or lose,
`Fills.setIntegral_slope_extend`. A smooth field that is one at a port and zero at the others then
bounds what the velocities bring in there, `exists_abs_inflow_le`.
-/

@[expose] public section

open MeasureTheory Set Matrix
open MicroSimulator.Lattice (Direction)
open scoped ContDiff Gradient RealInnerProductSpace

/-- The unit interval. -/
local notation "I" => unitInterval

namespace MicroSimulator.FluidGrid

variable {g : FluidGrid ℝ} {o : ℝ³}

/-! ### One site -/

/-- **How far along an axis** a point is in a site, from zero at the lower face to one at the
upper. -/
noncomputable def shareIn (g : FluidGrid ℝ) (o : ℝ³) (t : g.shape.Sites) (a : Fin 3) (x : ℝ³) : ℝ :=
  (x a - o a) / g.h a - Lattice.coordinate t a

/-- **The velocity across a site**, linear along each axis between the velocities of two faces. -/
noncomputable def acrossSite (g : FluidGrid ℝ) (o : ℝ³) (E : g.shape.Face → ℝ) (t : g.shape.Sites)
    (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 fun a => E ⟨a, g.shape.lowerFace a t⟩ + g.shareIn o t a x *
    (E ⟨a, g.shape.upperFace a t⟩ - E ⟨a, g.shape.lowerFace a t⟩)

variable {E : g.shape.Face → ℝ} {t : g.shape.Sites}

/-- At a place of the site the share is its coordinate. -/
theorem shareIn_placeIn (h_pos : ∀ a, 0 < g.h a) (a : Fin 3) (θ : Fin 3 → I) :
    g.shareIn o t a (placeIn g.h o (Lattice.coordinate t) θ) = θ a := by
  have := (h_pos a).ne'
  simp only [shareIn, placeIn, PiLp.add_apply]
  field_simp
  ring

/-- In the box of the site it is between zero and one. -/
theorem shareIn_mem (h_pos : ∀ a, 0 < g.h a) {x : ℝ³} (x_mem : x ∈ g.tile o t) (a : Fin 3) :
    g.shareIn o t a x ∈ Icc (0 : ℝ) 1 := by
  have h := h_pos a
  obtain ⟨low, high⟩ := x_mem a
  have low' : (Lattice.coordinate t a : ℝ) ≤ (x a - o a) / g.h a := by
    rw [le_div_iff₀ h]
    linarith
  have high' : (x a - o a) / g.h a ≤ Lattice.coordinate t a + 1 := by
    rw [div_le_iff₀ h]
    linarith
  constructor <;> unfold shareIn <;> linarith

/-- The share varies smoothly. -/
theorem contDiff_shareIn (a : Fin 3) : ContDiff ℝ ∞ (g.shareIn o t a) := by
  have coordinate : ContDiff ℝ ∞ fun x : ℝ³ => x a :=
    (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).contDiff
  exact ((coordinate.sub contDiff_const).div_const _).sub contDiff_const

/-- So does the velocity. -/
theorem contDiff_acrossSite : ContDiff ℝ ∞ (g.acrossSite o E t) :=
  contDiff_euclidean.mpr fun a => contDiff_const.add ((contDiff_shareIn a).mul contDiff_const)

/-- **The mean share is a half.** -/
theorem setIntegral_shareIn (h_pos : ∀ a, 0 < g.h a) (a : Fin 3) :
    ∫ x in g.tile o t, g.shareIn o t a x = (∏ b, g.h b) / 2 := by
  rw [← prod_mul_integral_placeIn h_pos t (contDiff_shareIn a).continuous]
  simp only [shareIn_placeIn h_pos, Cube.integral_coordinate]
  ring

/-- The slope of the share. -/
private theorem fderiv_shareIn (a b : Fin 3) (x : ℝ³) :
    fderiv ℝ (g.shareIn o t a) x (EuclideanSpace.single b 1) = if a = b then (g.h a)⁻¹ else 0 := by
  have line : HasFDerivAt (g.shareIn o t a)
      ((g.h a)⁻¹ • (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ)) x := by
    have := (((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const (o a)).mul_const
      (g.h a)⁻¹ |>.sub_const (Lattice.coordinate t a : ℝ)
    refine (this.congr_fderiv rfl).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp [shareIn, div_eq_mul_inv]
  rw [line.fderiv]
  by_cases same : a = b
  · subst same
    simp
  · simp [same]

/-- **The divergence theorem for one site**, by the coordinates of its places. -/
theorem setIntegral_div_tile (h_pos : ∀ a, 0 < g.h a) {F : ℝ³ → ℝ³} (smooth : ContDiff ℝ 1 F) :
    ∫ x in g.tile o t, div F x = (∏ a, g.h a) * ∑ a,
      ((∫ θ, F (g.onFace o ⟨a, g.shape.upperFace a t⟩ θ) a) -
        ∫ θ, F (g.onFace o ⟨a, g.shape.lowerFace a t⟩ θ) a) / g.h a := by
  let P (θ : Fin 3 → I) : ℝ³ := placeIn g.h o (Lattice.coordinate t) θ
  have continuous_P : Continuous P := continuous_placeIn _ _ _
  have slope (a : Fin 3) : Continuous fun x => fderiv ℝ F x (EuclideanSpace.single a 1) a :=
    (PiLp.continuous_apply 2 _ a).comp
      ((smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have continuous_div : Continuous (div F) := continuous_finsetSum _ fun a _ => slope a
  have integrable {f : (Fin 3 → I) → ℝ} (continuous : Continuous f) : Integrable f :=
    continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← prod_mul_integral_placeIn h_pos t continuous_div]
  congr 1
  unfold div
  have placed (a : Fin 3) : Integrable fun θ =>
      fderiv ℝ F (placeIn g.h o (Lattice.coordinate t) θ) (EuclideanSpace.single a 1) a :=
    integrable ((slope a).comp continuous_P)
  rw [integral_finsetSum _ fun a _ => placed a]
  refine Finset.sum_congr rfl fun a _ => ?_
  have component : Continuous fun x => F x a := (PiLp.continuous_apply 2 _ a).comp smooth.continuous
  simp only [onFace_upperFace, onFace_lowerFace]
  have side (s : I) : Integrable fun θ =>
      F (placeIn g.h o (Lattice.coordinate t) (Function.update θ a s)) a :=
    integrable (component.comp (continuous_P.comp (by fun_prop)))
  rw [← integral_sub (side 1) (side 0), ← integral_div,
    ← Cube.integral_integral_update a (placed a)]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  let Q : ℝ³ := P (Function.update θ a 0)
  have on_line (s : I) : P (Function.update θ a s) = Q + ((s : ℝ) * g.h a) • unitAxis a := by
    refine (placeIn_update _ _ _ _ _ _).trans ?_
    simp [along, Difference.sign, Q, P]
  have derivative (s : ℝ) : HasDerivAt (fun s : ℝ => F (Q + (s * g.h a) • unitAxis a) a / g.h a)
      (fderiv ℝ F (Q + (s * g.h a) • unitAxis a) (EuclideanSpace.single a 1) a) s := by
    have line : HasDerivAt (fun s : ℝ => Q + (s * g.h a) • unitAxis a) (g.h a • unitAxis a) s := by
      simpa using (((hasDerivAt_id s).mul_const (g.h a)).smul_const (unitAxis a)).const_add Q
    have whole := (smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s line
    refine (((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s whole).div_const
      (g.h a)).congr_deriv ?_
    have := (h_pos a).ne'
    simp [unitAxis]
    field_simp
  have total := Cube.integral_deriv_eq_sub (fun s _ => (derivative s).hasDerivWithinAt)
    ((slope a).comp (by fun_prop :
      Continuous fun s : ℝ => Q + (s * g.h a) • unitAxis a)).continuousOn
  change ∫ s : I, fderiv ℝ F (P (Function.update θ a s)) (EuclideanSpace.single a 1) a =
    (F (P (Function.update θ a 1)) a - F (P (Function.update θ a 0)) a) / g.h a
  simp only [on_line]
  rw [total]
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
  ring

/-- **What the slope of a smooth field does to the velocity across a site** is what the velocity
carries of the field through the sides, less what the site gains. -/
theorem setIntegral_slope_acrossSite (h_pos : ∀ a, 0 < g.h a) {ψ : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ ψ) :
    ∫ x in g.tile o t, ⟪∇ ψ x, g.acrossSite o E t x⟫ = (∏ a, g.h a) * ∑ a,
      (E ⟨a, g.shape.upperFace a t⟩ * (∫ θ, ψ (g.onFace o ⟨a, g.shape.upperFace a t⟩ θ)) -
        E ⟨a, g.shape.lowerFace a t⟩ * ∫ θ, ψ (g.onFace o ⟨a, g.shape.lowerFace a t⟩ θ)) / g.h a -
      (∑ a, (E ⟨a, g.shape.upperFace a t⟩ - E ⟨a, g.shape.lowerFace a t⟩) / g.h a) *
        ∫ x in g.tile o t, ψ x := by
  have smooth_across : ContDiff ℝ ∞ (g.acrossSite o E t) := contDiff_acrossSite
  have product : ContDiff ℝ 1 fun x => ψ x • g.acrossSite o E t x :=
    (smooth.smul smooth_across).of_le (by simp)
  have dψ := smooth.differentiable (by simp)
  have dV := smooth_across.differentiable (by simp)
  have slope (x : ℝ³) (a : Fin 3) : fderiv ℝ (g.acrossSite o E t) x (EuclideanSpace.single a 1) a =
      (E ⟨a, g.shape.upperFace a t⟩ - E ⟨a, g.shape.lowerFace a t⟩) / g.h a := by
    have component : HasFDerivAt (fun y => g.acrossSite o E t y a)
        ((E ⟨a, g.shape.upperFace a t⟩ - E ⟨a, g.shape.lowerFace a t⟩) •
          fderiv ℝ (g.shareIn o t a) x) x := by
      have share := ((contDiff_shareIn (g := g) (o := o) (t := t) a).differentiable (by simp)
        x).hasFDerivAt
      exact (share.mul_const _).const_add _
    have same := ((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x
      (dV x).hasFDerivAt).unique component
    have applied := congrArg (fun L : ℝ³ →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) same
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, fderiv_shareIn, ↓reduceIte,
      smul_eq_mul] at applied
    exact applied.trans (div_eq_mul_inv _ _).symm
  have split (x : ℝ³) : div (fun x => ψ x • g.acrossSite o E t x) x =
      ⟪∇ ψ x, g.acrossSite o E t x⟫ +
        (∑ a, (E ⟨a, g.shape.upperFace a t⟩ - E ⟨a, g.shape.lowerFace a t⟩) / g.h a) * ψ x := by
    simp only [div, fderiv_fun_smul (dψ x) (dV x)]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, slope]
    rw [PiLp.inner_apply, add_comm, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by
        rw [gradient_apply]
        simp [mul_comm]
    · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have bounded {f : ℝ³ → ℝ} (continuous : Continuous f) : IntegrableOn f (g.tile o t) :=
    (continuous.continuousOn.integrableOn_compact
      (isBounded_boxRegion _ _).isCompact_closure).mono_set subset_closure
  have slopes : Continuous (∇ ψ) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (smooth.continuous_fderiv (by simp))
  have whole := setIntegral_div_tile (o := o) (t := t) h_pos product
  simp only [split] at whole
  have first : IntegrableOn (fun x => ⟪∇ ψ x, g.acrossSite o E t x⟫) (g.tile o t) :=
    bounded (slopes.inner smooth_across.continuous)
  rw [integral_add first ((bounded smooth.continuous).const_mul _), integral_const_mul] at whole
  rw [eq_sub_iff_add_eq, whole]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have at_face (up : Bool) (θ : Fin 3 → I) :
      g.shareIn o t a (g.onFace o (g.sideOf t (a, up)) θ) = if up then 1 else 0 := by
    cases up <;> simp [sideOf, onFace_upperFace, onFace_lowerFace, shareIn_placeIn h_pos]
  have high := at_face true
  have low := at_face false
  simp only [sideOf, ↓reduceIte, Bool.false_eq_true] at high low
  simp only [PiLp.smul_apply, acrossSite, high, low, smul_eq_mul, one_mul, zero_mul, add_zero,
    add_sub_cancel, integral_mul_const]
  ring

/-- **How a field weighs the velocity across a site**, where it is nearly one number at each side:
the numbers weigh the velocities of the two sides by halves. -/
theorem abs_setIntegral_inner_acrossSite_sub_le (h_pos : ∀ a, 0 < g.h a) {f : ℝ³ → ℝ³}
    (integrable : IntegrableOn f (g.tile o t)) {low high : Fin 3 → ℝ} {η : ℝ}
    (near_low : ∀ x ∈ g.tile o t, ∀ a, |f x a - low a| ≤ η)
    (near_high : ∀ x ∈ g.tile o t, ∀ a, |f x a - high a| ≤ η) :
    |(∫ x in g.tile o t, ⟪f x, g.acrossSite o E t x⟫) - (∏ a, g.h a) * ∑ a,
      (low a * E ⟨a, g.shape.lowerFace a t⟩ + high a * E ⟨a, g.shape.upperFace a t⟩) / 2| ≤
        η * ((∏ a, g.h a) * ∑ a,
          (|E ⟨a, g.shape.lowerFace a t⟩| + |E ⟨a, g.shape.upperFace a t⟩|) / 2) := by
  have bounded {f : ℝ³ → ℝ} (continuous : Continuous f) : IntegrableOn f (g.tile o t) :=
    (continuous.continuousOn.integrableOn_compact
      (isBounded_boxRegion _ _).isCompact_closure).mono_set subset_closure
  have measurable : MeasurableSet (g.tile o t) := isOpen_boxRegion.measurableSet
  have share (a : Fin 3) : Continuous (g.shareIn o t a) := (contDiff_shareIn a).continuous
  -- what each side adds, by its share
  have mean (a : Fin 3) (p q : ℝ) : ∫ x in g.tile o t, ((1 - g.shareIn o t a x) * p +
      g.shareIn o t a x * q) = (∏ b, g.h b) * ((p + q) / 2) := by
    have one : ∫ x in g.tile o t, (1 - g.shareIn o t a x) = (∏ b, g.h b) / 2 := by
      rw [integral_sub (bounded continuous_const) (bounded (share a)), setIntegral_shareIn h_pos,
        setIntegral_const, volume_tile h_pos]
      simp only [smul_eq_mul]
      ring
    have less : IntegrableOn (fun x => 1 - g.shareIn o t a x) (g.tile o t) :=
      bounded (continuous_const.sub (share a))
    rw [integral_add (less.mul_const p) ((bounded (share a)).mul_const q), integral_mul_const,
      integral_mul_const, one, setIntegral_shareIn h_pos]
    ring
  have weighed (a : Fin 3) (p q : ℝ) : IntegrableOn (fun x => (1 - g.shareIn o t a x) * p +
      g.shareIn o t a x * q) (g.tile o t) := by
    have := share a
    exact bounded (by fun_prop)
  have component (a : Fin 3) : IntegrableOn (fun x => f x a) (g.tile o t) :=
    (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).integrable_comp integrable
  have crossed (a : Fin 3) : Continuous fun x => g.acrossSite o E t x a :=
    (PiLp.continuous_apply 2 _ a).comp (contDiff_acrossSite (E := E)).continuous
  have each (a : Fin 3) : IntegrableOn (fun x => f x a * g.acrossSite o E t x a) (g.tile o t) :=
    ((component a).mul_continuousOn_of_subset (crossed a).continuousOn measurable
      (isBounded_boxRegion _ _).isCompact_closure subset_closure)
  have inner_eq (x : ℝ³) : ⟪f x, g.acrossSite o E t x⟫ = ∑ a, f x a * g.acrossSite o E t x a := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp only [inner_eq]
  rw [integral_finsetSum _ fun a _ => each a, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← mean a (low a * _) (high a * _), ← mean a |_| |_|]
  refine (congrArg abs (integral_sub (each a) (weighed a _ _)).symm).trans_le ?_
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((weighed a |E ⟨a, g.shape.lowerFace a t⟩|
    |E ⟨a, g.shape.upperFace a t⟩|).const_mul η) ?_
  filter_upwards [ae_restrict_mem measurable] with x x_mem
  obtain ⟨nonneg, le_one⟩ := shareIn_mem h_pos x_mem a
  have split : f x a * g.acrossSite o E t x a - ((1 - g.shareIn o t a x) *
      (low a * E ⟨a, g.shape.lowerFace a t⟩) + g.shareIn o t a x *
        (high a * E ⟨a, g.shape.upperFace a t⟩)) =
      (1 - g.shareIn o t a x) * ((f x a - low a) * E ⟨a, g.shape.lowerFace a t⟩) +
        g.shareIn o t a x * ((f x a - high a) * E ⟨a, g.shape.upperFace a t⟩) := by
    simp only [acrossSite]
    ring
  rw [Real.norm_eq_abs, split, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr le_one), mul_left_comm η]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (near_low x x_mem a)
      (abs_nonneg _)) (sub_nonneg.mpr le_one)
  · rw [abs_mul, abs_mul, abs_of_nonneg nonneg, mul_left_comm η]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (near_high x x_mem a)
      (abs_nonneg _)) nonneg

/-- **The velocity across a site is no larger in the mean square** than those of its sides. -/
theorem setIntegral_norm_acrossSite_sq_le (h_pos : ∀ a, 0 < g.h a) :
    ∫ x in g.tile o t, ‖g.acrossSite o E t x‖ ^ 2 ≤ (∏ a, g.h a) * ∑ a,
      (E ⟨a, g.shape.lowerFace a t⟩ ^ 2 + E ⟨a, g.shape.upperFace a t⟩ ^ 2) / 2 := by
  have bounded {f : ℝ³ → ℝ} (continuous : Continuous f) : IntegrableOn f (g.tile o t) :=
    (continuous.continuousOn.integrableOn_compact
      (isBounded_boxRegion _ _).isCompact_closure).mono_set subset_closure
  have share (a : Fin 3) : Continuous (g.shareIn o t a) := (contDiff_shareIn a).continuous
  let q (a : Fin 3) (x : ℝ³) : ℝ := E ⟨a, g.shape.lowerFace a t⟩ ^ 2 + g.shareIn o t a x *
    (E ⟨a, g.shape.upperFace a t⟩ ^ 2 - E ⟨a, g.shape.lowerFace a t⟩ ^ 2)
  have continuous_q (a : Fin 3) : Continuous (q a) :=
    continuous_const.add ((share a).mul continuous_const)
  refine (setIntegral_mono_on (g := fun x => ∑ a, q a x)
    (bounded ((contDiff_acrossSite (E := E)).continuous.norm.pow 2))
    (bounded (continuous_finsetSum _ fun a _ => continuous_q a)) isOpen_boxRegion.measurableSet
      fun x x_mem => ?_).trans_eq ?_
  · change ‖g.acrossSite o E t x‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun a _ => ?_
    obtain ⟨nonneg, le_one⟩ := shareIn_mem h_pos x_mem a
    rw [Real.norm_eq_abs, sq_abs]
    simp only [acrossSite, q]
    nlinarith [mul_nonneg (mul_nonneg nonneg (sub_nonneg.mpr le_one))
      (sq_nonneg (E ⟨a, g.shape.upperFace a t⟩ - E ⟨a, g.shape.lowerFace a t⟩))]
  · rw [integral_finsetSum _ fun a _ => bounded (continuous_q a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [q]
    have constant : IntegrableOn (fun _ => E ⟨a, g.shape.lowerFace a t⟩ ^ 2) (g.tile o t) :=
      bounded continuous_const
    rw [integral_add constant ((bounded (share a)).mul_const _), integral_mul_const,
      setIntegral_shareIn h_pos, setIntegral_const, volume_tile h_pos]
    simp only [smul_eq_mul]
    ring

/-! ### All sites -/

/-- **What the sites give to their faces**, and what the faces give to their sites: by halves both
ways. The field may have a value for each axis. -/
theorem sum_halvesBeside_mul (f : Fin 3 → g.shape.Sites → ℝ) (w : g.shape.Face → ℝ) :
    ∑ x, g.halvesBeside (f x.1) x * w x = ∑ t with g.fluid t,
      ∑ a, f a t * ((w ⟨a, g.shape.lowerFace a t⟩ + w ⟨a, g.shape.upperFace a t⟩) / 2) := by
  have picked (a : Fin 3) (side : Option g.shape.Sites) : (side.filter g.fluid).elim 0 (f a) =
      ∑ t with g.fluid t, if side = some t then f a t else 0 := by
    cases side with
    | none => simp
    | some s =>
      by_cases fluid : g.fluid s <;> simp [Option.filter, fluid, Finset.sum_ite_eq]
  simp only [halvesBeside, picked, Shape.upperSite_eq_some, Shape.lowerSite_eq_some,
    ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  have each (i : g.shape.Faces a) : ((if i = g.shape.upperFace a t then f a t else 0) +
      if i = g.shape.lowerFace a t then f a t else 0) / 2 * w ⟨a, i⟩ =
        (if i = g.shape.upperFace a t then f a t * w ⟨a, i⟩ / 2 else 0) +
          if i = g.shape.lowerFace a t then f a t * w ⟨a, i⟩ / 2 else 0 := by
    split_ifs <;> ring
  simp only [each, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **The velocities of the faces as a field**: within each fluid site they go linearly from
face to face. -/
noncomputable def extend (g : FluidGrid ℝ) (o : ℝ³) (E : g.shape.Face → ℝ) (x : ℝ³) : ℝ³ :=
  ∑ t with g.fluid t, (g.tile o t).indicator (g.acrossSite o E t) x

/-- Velocities add, face by face and as fields. -/
theorem extend_add (E E' : g.shape.Face → ℝ) (x : ℝ³) :
    g.extend o (E + E') x = g.extend o E x + g.extend o E' x := by
  have each (t : g.shape.Sites) :
      g.acrossSite o (E + E') t = g.acrossSite o E t + g.acrossSite o E' t := by
    funext y
    ext a
    simp only [acrossSite, Pi.add_apply, PiLp.add_apply]
    ring
  simp only [extend, each, indicator_add', Pi.add_apply, Finset.sum_add_distrib]

/-- In a fluid site it is the velocity across the site. -/
theorem extend_eq (h_pos : ∀ a, 0 < g.h a) (fluid : g.fluid t) {x : ℝ³} (x_mem : x ∈ g.tile o t) :
    g.extend o E x = g.acrossSite o E t x := by
  rw [extend, Finset.sum_eq_single t, indicator_of_mem x_mem]
  · exact fun t' _ other => indicator_of_notMem (fun x_mem' =>
      disjoint_left.mp (disjoint_tile h_pos other) x_mem' x_mem) _
  · exact fun t_notMem => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, fluid⟩) t_notMem

/-- Outside the fluid sites it is nothing. -/
theorem extend_eq_zero {x : ℝ³} (outside : ∀ t, g.fluid t → x ∉ g.tile o t) :
    g.extend o E x = 0 :=
  Finset.sum_eq_zero fun t t_mem => indicator_of_notMem (outside t (Finset.mem_filter.mp t_mem).2) _

/-- **The field can be measured.** -/
theorem measurable_extend : Measurable (g.extend o E) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    contDiff_acrossSite.continuous.measurable.indicator isOpen_boxRegion.measurableSet

/-- **It is bounded.** -/
theorem exists_norm_extend_le : ∃ B, ∀ x, ‖g.extend o E x‖ ≤ B := by
  have each (t : g.shape.Sites) :
      ∃ B, ∀ x, ‖(g.tile o t).indicator (g.acrossSite o E t) x‖ ≤ B := by
    obtain ⟨B, le⟩ := (isBounded_boxRegion _ _).isCompact_closure.exists_bound_of_continuousOn
      (s := closure (g.tile o t)) (contDiff_acrossSite (E := E)).continuous.continuousOn
    refine ⟨max B 0, fun x => ?_⟩
    by_cases x_mem : x ∈ g.tile o t
    · rw [indicator_of_mem x_mem]
      exact (le x (subset_closure x_mem)).trans (le_max_left _ _)
    · rw [indicator_of_notMem x_mem, norm_zero]
      exact le_max_right _ _
  choose B le using each
  exact ⟨_, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => le t x)⟩

variable {σ : Type*} {device : Device σ} {P : σ → ℝ} {held : g.shape.Face → ℝ}

/-- **What is integrated of the field over the device** is integrated site by site. -/
theorem Fills.setIntegral_extend (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    {q : ℝ³ → ℝ³ → ℝ} (nothing : ∀ x, q x 0 = 0)
    (integrable : ∀ t, g.fluid t →
      IntegrableOn (fun x => q x (g.acrossSite o E t x)) (g.tile o t)) :
    ∫ x in device.Ω, q x (g.extend o E x) =
      ∑ t with g.fluid t, ∫ x in g.tile o t, q x (g.acrossSite o E t x) := by
  have measurable (t : g.shape.Sites) : MeasurableSet (g.tile o t) :=
    isOpen_boxRegion.measurableSet
  have within : (⋃ t ∈ Finset.univ.filter (g.fluid ·), g.tile o t) ⊆ device.Ω :=
    iUnion₂_subset fun t t_mem => fills.inside t (Finset.mem_filter.mp t_mem).2
  have same (t : g.shape.Sites) (t_mem : t ∈ Finset.univ.filter (g.fluid ·)) :
      EqOn (fun x => q x (g.acrossSite o E t x)) (fun x => q x (g.extend o E x)) (g.tile o t) :=
    fun x x_mem => by simp only [extend_eq h_pos (Finset.mem_filter.mp t_mem).2 x_mem]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero device.open_Ω.measurableSet within
      fun x x_mem => ?_,
    integral_biUnion_finset _ (fun t _ => measurable t)
      (fun t _ t' _ other => disjoint_tile h_pos other) fun t t_mem =>
        (integrable t (Finset.mem_filter.mp t_mem).2).congr_fun (same t t_mem) (measurable t)]
  · exact Finset.sum_congr rfl fun t t_mem => (setIntegral_congr_fun (measurable t)
      (same t t_mem)).symm
  · rw [extend_eq_zero fun t fluid x_mem' => x_mem.2 (mem_iUnion₂.mpr
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, fluid⟩, x_mem'⟩), nothing]

/-- **The field is no larger in the mean square** than the velocities of the faces, each counted by
the half sites beside it. -/
theorem Fills.setIntegral_norm_extend_sq_le (fills : g.Fills o device P held)
    (h_pos : ∀ a, 0 < g.h a) : ∫ x in device.Ω, ‖g.extend o E x‖ ^ 2 ≤
      (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * E x ^ 2 := by
  rw [fills.setIntegral_extend h_pos (q := fun _ v => ‖v‖ ^ 2) (by simp) fun t _ => ?_,
    sum_halvesBeside_mul (fun _ => 1), Finset.mul_sum]
  · refine Finset.sum_le_sum fun t _ => ?_
    simpa only [Pi.one_apply, one_mul] using setIntegral_norm_acrossSite_sq_le h_pos
  · exact (((contDiff_acrossSite (E := E)).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isBounded_boxRegion _ _).isCompact_closure).mono_set subset_closure

/-- **How a field weighs the velocities**, where it is nearly one number `c` at each face from
within each site: the numbers weigh them by the half sites beside the face. -/
theorem Fills.abs_setIntegral_inner_extend_sub_le (fills : g.Fills o device P held)
    (h_pos : ∀ a, 0 < g.h a) {f : ℝ³ → ℝ³} (integrable : IntegrableOn f device.Ω)
    {c : g.shape.Sites → g.shape.Face → ℝ} {η : ℝ} (near : ∀ t, g.fluid t → ∀ d : Direction,
      ∀ x ∈ g.tile o t, |f x d.1 - c t (g.sideOf t d)| ≤ η) :
    |(∫ x in device.Ω, ⟪f x, g.extend o E x⟫) - (∏ a, g.h a) * ∑ t with g.fluid t, ∑ a,
      (c t (g.sideOf t (a, false)) * E (g.sideOf t (a, false)) +
        c t (g.sideOf t (a, true)) * E (g.sideOf t (a, true))) / 2| ≤
      η * ((∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * |E x|) := by
  rw [fills.setIntegral_extend h_pos (q := fun x v => ⟪f x, v⟫) (by simp) fun t fluid => ?_,
    sum_halvesBeside_mul (fun _ => 1), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t t_mem => ?_)
    have fluid := (Finset.mem_filter.mp t_mem).2
    simpa only [Pi.one_apply, one_mul, sideOf, ↓reduceIte, Bool.false_eq_true] using
      abs_setIntegral_inner_acrossSite_sub_le h_pos (integrable.mono_set (fills.inside t fluid))
        (low := fun a => c t (g.sideOf t (a, false))) (high := fun a => c t (g.sideOf t (a, true)))
        (fun x x_mem a => near t fluid (a, false) x x_mem)
        fun x x_mem a => near t fluid (a, true) x x_mem
  · obtain ⟨B, le⟩ := (isBounded_boxRegion _ _).isCompact_closure.exists_bound_of_continuousOn
      (s := closure (g.tile o t)) (contDiff_acrossSite (E := E)).continuous.continuousOn
    refine ((integrable.mono_set (fills.inside t fluid)).norm.mul_const B).mono'
      ((integrable.mono_set (fills.inside t fluid)).aestronglyMeasurable.inner
        contDiff_acrossSite.continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_boxRegion.measurableSet] with x x_mem
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (le x (subset_closure x_mem)) (norm_nonneg _))

/-! ### The field is a flow -/

/-- **What the slope of a smooth field does to the velocities**: the work of the levels at which the
field stands in the ports, with the sign turned, less what the field makes of the volume that the
sites gain or lose. -/
theorem Fills.setIntegral_slope_extend (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    (idle : ∀ x, g.carries x = false → E x = 0) {ψ : ℝ³ → ℝ}
    (test : device.untied.IsTestSolute P ψ) : ∫ x in device.Ω, ⟪∇ ψ x, g.extend o E x⟫ =
      -((∏ a, g.h a) * ∑ x, E x * g.force 0 held 0 x) -
        ∑ t with g.fluid t, (g.D *ᵥ E) t * ∫ x in g.tile o t, ψ x := by
  let mean (x : g.shape.Face) : ℝ := ∫ θ, ψ (g.onFace o x θ)
  have slopes : Continuous (∇ ψ) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp
      (test.smooth.continuous_fderiv (by simp))
  rw [fills.setIntegral_extend h_pos (q := fun x v => ⟪∇ ψ x, v⟫) (by simp) fun t _ =>
    ((slopes.inner (contDiff_acrossSite (E := E)).continuous).continuousOn.integrableOn_compact
      (isBounded_boxRegion _ _).isCompact_closure).mono_set subset_closure]
  have none (x : g.shape.Face) (still : g.carries x = false) : (E * mean) x = 0 := by
    simp [idle x still]
  have each (t : g.shape.Sites) (t_mem : t ∈ Finset.univ.filter (g.fluid ·)) :
      ∫ x in g.tile o t, ⟪∇ ψ x, g.acrossSite o E t x⟫ =
        (∏ a, g.h a) * (g.D *ᵥ (E * mean)) t - (g.D *ᵥ E) t * ∫ x in g.tile o t, ψ x := by
    have fluid := (Finset.mem_filter.mp t_mem).2
    rw [setIntegral_slope_acrossSite h_pos test.smooth, ← D_mulVec idle fluid,
      D_mulVec none fluid]
    simp [mean]
  have solid : ∑ t with g.fluid t, (g.D *ᵥ (E * mean)) t = ∑ t, (g.D *ᵥ (E * mean)) t :=
    Finset.sum_subset (Finset.subset_univ _) fun t _ t_notMem => by
      change ∑ x, g.D t x * _ = 0
      exact Finset.sum_eq_zero fun x _ => by simp [D, show ¬g.fluid t by simpa using t_notMem]
  rw [Finset.sum_congr rfl each, Finset.sum_sub_distrib, ← Finset.mul_sum, solid, ← mul_neg]
  congr 2
  have turned : ∑ x, (E * mean) x * g.force 0 1 0 x = -∑ t, (g.D *ᵥ (E * mean)) t := by
    simp only [force_one fills.clear]
    change _ ⬝ᵥ g.G *ᵥ 1 = _
    rw [G, neg_mulVec, dotProduct_neg, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    simp [dotProduct]
  rw [← neg_eq_iff_eq_neg, ← turned]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases carries : g.carries x
  swap
  · simp [force, carries]
  rcases fills.within_or_at_port carries with nothing | ⟨i, holds, there⟩
  · simp [nothing]
  obtain ⟨_, at_port⟩ := test.at_port
  have level : mean x = held x := by
    have (θ : Fin 3 → I) : ψ (g.onFace o x θ) = P i :=
      (at_port i).self_of_nhdsSet _ (there θ)
    simp [mean, this, holds]
  rw [force_held _ carries, force_held _ carries, Pi.mul_apply, level, Pi.one_apply]
  ring

/-- What a bounded field makes of the lost volume is bounded by it. -/
theorem abs_sum_D_mul_setIntegral_le (h_pos : ∀ a, 0 < g.h a) {ψ : ℝ³ → ℝ} {M : ℝ}
    (ψ_le : ∀ x, |ψ x| ≤ M) : |∑ t with g.fluid t, (g.D *ᵥ E) t * ∫ x in g.tile o t, ψ x| ≤
      M * ((∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|) := by
  have M_nonneg : 0 ≤ M := (abs_nonneg _).trans (ψ_le 0)
  have H_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have each (t : g.shape.Sites) : |∫ x in g.tile o t, ψ x| ≤ M * ∏ a, g.h a := by
    have le := norm_setIntegral_le_of_norm_le_const (f := ψ) (μ := volume) (s := g.tile o t)
      (isBounded_boxRegion _ _).measure_lt_top fun x _ => ψ_le x
    rwa [volume_tile h_pos] at le
  rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => by positivity))
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (each t) (abs_nonneg _)).trans_eq (by ring)

/-- **The mean square of a field** by its norm. -/
theorem sqrt_setIntegral_norm_sq {Ω : Set ℝ³} {f : ℝ³ → ℝ³}
    (mem : MemLp f 2 (volume.restrict Ω)) : √(∫ x in Ω, ‖f x‖ ^ 2) = ‖mem.toLp‖ := by
  rw [← Real.sqrt_sq (norm_nonneg mem.toLp), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [mem.coeFn_toLp] with x x_eq
  rw [x_eq, real_inner_self_eq_norm_sq]

/-- **The work of one square-integrable field on another.** -/
theorem abs_setIntegral_inner_le {Ω : Set ℝ³} {f h : ℝ³ → ℝ³}
    (f_mem : MemLp f 2 (volume.restrict Ω)) (h_mem : MemLp h 2 (volume.restrict Ω)) :
    |∫ x in Ω, ⟪f x, h x⟫| ≤ √(∫ x in Ω, ‖f x‖ ^ 2) * √(∫ x in Ω, ‖h x‖ ^ 2) := by
  have same : ∫ x in Ω, ⟪f x, h x⟫ = ⟪f_mem.toLp, h_mem.toLp⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [f_mem.coeFn_toLp, h_mem.coeFn_toLp] with x x_eq x_eq'
    rw [x_eq, x_eq']
  rw [same, sqrt_setIntegral_norm_sq f_mem, sqrt_setIntegral_norm_sq h_mem]
  exact abs_real_inner_le_norm _ _

/-- The velocities extended over the sites have a finite energy. -/
theorem memLp_extend {Ω : Set ℝ³} (bounded : Bornology.IsBounded Ω) :
    MemLp (g.extend o E) 2 (volume.restrict Ω) := by
  have finite : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using bounded.measure_lt_top⟩
  obtain ⟨B, le⟩ := exists_norm_extend_le (g := g) (o := o) (E := E)
  exact .of_bound measurable_extend.aestronglyMeasurable B (.of_forall le)

/-- **What velocities bring in through a port** is bounded by their size in the mean square and by
the volume that they lose, on every grid alike. -/
theorem exists_abs_inflow_le (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    {F : Finset σ} (closed : ∀ i ∉ F, device.port i = ∅) (bounded : Bornology.IsBounded device.Ω)
    [DecidableEq σ] (stands : ∀ i, ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ) :
    ∃ C ≥ 0, ∀ i ∈ F, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held E : g.shape.Face → ℝ},
      g.Fills o device P held → (∀ a, 0 < g.h a) → (∀ x, g.carries x = false → E x = 0) →
        |g.inflow o device i E| ≤ C * (√(∫ x in device.Ω, ‖g.extend o E x‖ ^ 2) +
          (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|) := by
  choose χ one using stands
  have each (i : σ) : ∃ C ≥ 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ}
      {held E : g.shape.Face → ℝ}, i ∈ F → g.Fills o device P held → (∀ a, 0 < g.h a) →
        (∀ x, g.carries x = false → E x = 0) →
          |g.inflow o device i E| ≤ C * (√(∫ x in device.Ω, ‖g.extend o E x‖ ^ 2) +
            (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|) := by
    have slope : Continuous (∇ (χ i)) := (contDiff_gradient (one i).smooth).continuous
    obtain ⟨M, M_le⟩ := (one i).compact.exists_bound_of_continuous (one i).smooth.continuous
    have M_nonneg : 0 ≤ M := (norm_nonneg _).trans (M_le 0)
    let N : ℝ := √(∫ x in device.Ω, ‖∇ (χ i) x‖ ^ 2)
    refine ⟨N + M, by positivity, fun {g o P held E} i_mem fills h_pos idle => ?_⟩
    have H_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
    obtain ⟨held', fills', -⟩ := fills.relevel apart closed (Pi.single i 1)
    have law := fills'.setIntegral_slope_extend h_pos idle (one i)
    rw [fills'.work_held apart closed, Finset.sum_eq_single i (fun k _ ne => by simp [ne])
      fun i_notMem => absurd i_mem i_notMem, Pi.single_eq_same, one_mul] at law
    have lost := abs_le.mp (abs_sum_D_mul_setIntegral_le (o := o) (E := E) h_pos M_le)
    have slope_mem : MemLp (∇ (χ i)) 2 (volume.restrict device.Ω) :=
      (slope.memLp_of_hasCompactSupport (((one i).compact.fderiv (𝕜 := ℝ)).comp_left
        (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (by simp))).restrict _
    have worked := abs_le.mp (abs_setIntegral_inner_le slope_mem
      (memLp_extend (g := g) (o := o) (E := E) bounded))
    set A := √(∫ x in device.Ω, ‖g.extend o E x‖ ^ 2)
    set L := (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|
    have A_nonneg : 0 ≤ A := Real.sqrt_nonneg _
    have L_nonneg : 0 ≤ L := by positivity
    have N_nonneg : 0 ≤ N := Real.sqrt_nonneg _
    have : 0 ≤ N * L := by positivity
    have : 0 ≤ M * A := by positivity
    change _ ∧ _ ≤ N * A at worked
    change -(N * A) ≤ _ ∧ _ at worked
    rw [abs_le]
    constructor <;> linarith [worked.1, worked.2, lost.1, lost.2]
  choose C C_nonneg le using each
  refine ⟨∑ i ∈ F, C i, Finset.sum_nonneg fun i _ => C_nonneg i,
    fun i i_mem g o P held E fills h_pos idle => (le i i_mem fills h_pos idle).trans ?_⟩
  have H_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => C_nonneg i) i_mem)
    (by positivity)

end MicroSimulator.FluidGrid

module

public import MicroSimulator.Device.Box /- boxRegion, box_divergence -/
public import MicroSimulator.Transport.HeatKernel /- integral_cos_mul_cos -/
public import Mathlib.MeasureTheory.Integral.Pi /- integrals of products -/

/-!
# The modes of a box

A solute that diffuses in a box and crosses none of its walls is a sum of *modes*,

  `e_n(x) = ∏ᵢ cos(nᵢ π (xᵢ - aᵢ) / ℓᵢ)`,

one for each triple `n` of whole numbers, where `ℓᵢ = bᵢ - aᵢ` are the sides of the box. Diffusion
takes the mode `n` down at the rate `Σᵢ (nᵢ π / ℓᵢ)²`, times the diffusivity, and mixes it with no
other.

A mode is flat at the walls, so by the divergence theorem of the box

  `∫ ⟪∇φ, ∇e_n⟫ = (Σᵢ (nᵢ π / ℓᵢ)²) ∫ φ e_n`

for every smooth `φ`, whatever it does at the walls: `integral_gradient_boxMode`. This is how the
weak law of a signal, which is stated for test fields, says what each mode does. Different modes are
orthogonal, `integral_boxMode_mul_boxMode`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

/-! ### Products of functions of one coordinate -/

/-- **A product of functions of one coordinate each.** -/
noncomputable def separated (f : Fin 3 → ℝ → ℝ) (x : ℝ³) : ℝ :=
  ∏ i, f i (x i)

/-- A product of smooth functions is smooth. -/
theorem contDiff_separated {f : Fin 3 → ℝ → ℝ} (smooth : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (separated f) :=
  contDiff_prod fun i _ => (smooth i).comp (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff

/-- **The partial derivative** of a product along an axis is the product with the derivative of the
factor of that axis. -/
theorem fderiv_separated {f : Fin 3 → ℝ → ℝ} {f' : ℝ → ℝ} (i : Fin 3) (x : ℝ³)
    (differentiable : ∀ j, DifferentiableAt ℝ (f j) (x j))
    (derivative : HasDerivAt (f i) (f' (x i)) (x i)) :
    fderiv ℝ (separated f) x (EuclideanSpace.single i 1) =
      separated (Function.update f i f') x := by
  have each (j : Fin 3) : HasFDerivAt (fun y : ℝ³ => f j (y j))
      (deriv (f j) (x j) • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ)) x :=
    (differentiable j).hasDerivAt.comp_hasFDerivAt x
      (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).hasFDerivAt
  have whole := HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => each j
  unfold separated
  rw [whole.fderiv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Function.update_self, ← derivative.deriv]
    have rest : ∏ j ∈ Finset.univ.erase i, Function.update f i f' j (x j) =
        ∏ j ∈ Finset.univ.erase i, f j (x j) :=
      Finset.prod_congr rfl fun j j_mem => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase j_mem)]
    rw [rest]
    simp [mul_comm]
  · intro j _ other
    simp [other]
  · simp

/-! ### The modes -/

variable (a b : Fin 3 → ℝ)

/-- **How fast a mode turns** along an axis, `nᵢ π / ℓᵢ`. -/
noncomputable def waveNumber (n : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  n i * Real.pi / (b i - a i)

/-- **How fast diffusion takes a mode down**, per unit of the diffusivity. -/
noncomputable def modeRate (n : Fin 3 → ℕ) : ℝ :=
  ∑ i, waveNumber a b n i ^ 2

/-- **The modes of a box.** -/
noncomputable def boxMode (n : Fin 3 → ℕ) : ℝ³ → ℝ :=
  separated fun i z => Real.cos (waveNumber a b n i * (z - a i))

variable {a b}

/-- A rate is not negative. -/
theorem modeRate_nonneg (n : Fin 3 → ℕ) : 0 ≤ modeRate a b n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A mode is smooth. -/
theorem contDiff_boxMode (n : Fin 3 → ℕ) : ContDiff ℝ ∞ (boxMode a b n) :=
  contDiff_separated fun i => by fun_prop

/-- A mode is at most one. -/
theorem abs_boxMode_le (n : Fin 3 → ℕ) (x : ℝ³) : |boxMode a b n x| ≤ 1 := by
  unfold boxMode separated
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _

/-! ### Green's identity -/

/-- The partial derivatives of a mode, as a product. -/
private noncomputable def slope (a b : Fin 3 → ℝ) (n : Fin 3 → ℕ) (i : Fin 3) : ℝ³ → ℝ :=
  separated (Function.update (fun i z => Real.cos (waveNumber a b n i * (z - a i))) i
    fun z => -(waveNumber a b n i * Real.sin (waveNumber a b n i * (z - a i))))

private theorem gradient_boxMode (n : Fin 3 → ℕ) (x : ℝ³) (i : Fin 3) :
    (∇ (boxMode a b n) x) i = slope a b n i x := by
  rw [gradient_apply]
  refine fderiv_separated i x (fun j => by fun_prop) ?_
  have inner : HasDerivAt (fun z => waveNumber a b n i * (z - a i)) (waveNumber a b n i) (x i) := by
    simpa using ((hasDerivAt_id (x i)).sub_const (a i)).const_mul (waveNumber a b n i)
  convert inner.cos using 1
  ring

/-- **A mode is flat at the walls**: its slope across a wall is zero there. -/
theorem gradient_boxMode_wall (ordered : ∀ i, a i < b i) (n : Fin 3 → ℕ) (x : ℝ³) (i : Fin 3)
    (wall : x i = a i ∨ x i = b i) : (∇ (boxMode a b n) x) i = 0 := by
  rw [gradient_boxMode]
  unfold slope separated
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self]
  rcases wall with low | high
  · simp [low]
  · have side : b i - a i ≠ 0 := (sub_pos.mpr (ordered i)).ne'
    rw [high, waveNumber, div_mul_cancel₀ _ side, Real.sin_nat_mul_pi, mul_zero, neg_zero]

/-- The gradient of a mode is smooth. -/
theorem contDiff_gradient_boxMode (n : Fin 3 → ℕ) : ContDiff ℝ ∞ (∇ (boxMode a b n)) :=
  (InnerProductSpace.toDual ℝ ℝ³).symm.toContinuousLinearEquiv.contDiff.comp
    ((contDiff_boxMode n).fderiv_right (by simp))

/-- **A mode is an eigenfunction of diffusion.** -/
theorem div_gradient_boxMode (n : Fin 3 → ℕ) (x : ℝ³) :
    div (∇ (boxMode a b n)) x = -(modeRate a b n * boxMode a b n x) := by
  have differentiable : DifferentiableAt ℝ (∇ (boxMode a b n)) x :=
    (contDiff_gradient_boxMode n).differentiable (by simp) x
  have each (i : Fin 3) : fderiv ℝ (∇ (boxMode a b n)) x (EuclideanSpace.single i 1) i =
      -(waveNumber a b n i ^ 2 * boxMode a b n x) := by
    have chain := ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt).comp x
      differentiable.hasFDerivAt
    have component : (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ) ∘ ∇ (boxMode a b n) = slope a b n i :=
      funext fun y => gradient_boxMode n y i
    rw [component] at chain
    have same : fderiv ℝ (∇ (boxMode a b n)) x (EuclideanSpace.single i 1) i =
        fderiv ℝ (slope a b n i) x (EuclideanSpace.single i 1) := by
      rw [chain.fderiv]
      rfl
    have inner : HasDerivAt (fun z => waveNumber a b n i * (z - a i)) (waveNumber a b n i)
        (x i) := by
      simpa using ((hasDerivAt_id (x i)).sub_const (a i)).const_mul (waveNumber a b n i)
    rw [same]
    refine (fderiv_separated (f' := fun z => -(waveNumber a b n i ^ 2 *
      Real.cos (waveNumber a b n i * (z - a i)))) i x (fun j => ?_) ?_).trans ?_
    · by_cases same : j = i
      · subst same
        rw [Function.update_self]
        fun_prop
      · rw [Function.update_of_ne same]
        fun_prop
    · rw [Function.update_self]
      convert (inner.sin.const_mul (waveNumber a b n i)).neg using 1
      ring
    · rw [Function.update_idem]
      unfold separated boxMode separated
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have rest : ∏ j ∈ Finset.univ.erase i, Function.update
          (fun i z => Real.cos (waveNumber a b n i * (z - a i))) i (fun z =>
            -(waveNumber a b n i ^ 2 * Real.cos (waveNumber a b n i * (z - a i)))) j (x j) =
          ∏ j ∈ Finset.univ.erase i, Real.cos (waveNumber a b n j * (x j - a j)) :=
        Finset.prod_congr rfl fun j j_mem => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase j_mem)]
      rw [rest]
      ring
  unfold div modeRate
  rw [Finset.sum_congr rfl fun i _ => each i, Finset.sum_neg_distrib, Finset.sum_mul]

/-- A continuous function can be integrated over a box. -/
theorem integrableOn_boxRegion {E : Type*} [NormedAddCommGroup E] {f : ℝ³ → E}
    (continuous : Continuous f) : IntegrableOn f (boxRegion a b) := by
  have compact : IsCompact (toCoordinates ⁻¹' Icc a b) :=
    toCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  refine (continuous.continuousOn.integrableOn_compact compact).mono_set ?_
  exact fun x x_mem => ⟨fun i => (x_mem i).1.le, fun i => (x_mem i).2.le⟩

/-- **Green's identity for a mode.** For a smooth field, whatever it does at the walls,
`∫ ⟪∇φ, ∇e_n⟫ = (Σᵢ (nᵢ π / ℓᵢ)²) ∫ φ e_n`. -/
theorem integral_gradient_boxMode (ordered : ∀ i, a i < b i) (n : Fin 3 → ℕ) {φ : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ φ) :
    ∫ x in boxRegion a b, ⟪∇ φ x, ∇ (boxMode a b n) x⟫ =
      modeRate a b n * ∫ x in boxRegion a b, φ x * boxMode a b n x := by
  have flat := contDiff_gradient_boxMode (a := a) (b := b) n
  have field_smooth : ContDiff ℝ ∞ fun x => φ x • ∇ (boxMode a b n) x := smooth.smul flat
  have divergence (x : ℝ³) : div (fun x => φ x • ∇ (boxMode a b n) x) x =
      ⟪∇ φ x, ∇ (boxMode a b n) x⟫ - modeRate a b n * (φ x * boxMode a b n x) := by
    have := div_comp_smul (g := id) (g' := fun _ => 1) (H := φ) (F := ∇ (boxMode a b n)) (x := x)
      (hasDerivAt_id _) (smooth.differentiable (by simp) x) (flat.differentiable (by simp) x)
    simp only [id, one_mul] at this
    rw [this, div_gradient_boxMode]
    ring
  have gradient_continuous : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (smooth.continuous_fderiv (by simp))
  have first : Continuous fun x => ⟪∇ φ x, ∇ (boxMode a b n) x⟫ :=
    gradient_continuous.inner flat.continuous
  have second : Continuous fun x => modeRate a b n * (φ x * boxMode a b n x) :=
    continuous_const.mul (smooth.continuous.mul (contDiff_boxMode n).continuous)
  have total := box_divergence ordered (fun x => φ x • ∇ (boxMode a b n) x)
    (field_smooth.of_le (by simp)).contDiffOn field_smooth.continuous.continuousOn (by
      simp only [divergence]
      exact integrableOn_boxRegion (first.sub second))
  have none : ∀ i : Fin 3, ∀ c, c = a i ∨ c = b i → ∀ y : Fin 2 → ℝ,
      (φ (toCoordinates.symm (i.insertNth c y)) •
        ∇ (boxMode a b n) (toCoordinates.symm (i.insertNth c y))) i = 0 := by
    intro i c wall y
    have same : toCoordinates.symm (i.insertNth c y) i = c := facePoint_apply_same i c y
    rw [PiLp.smul_apply, gradient_boxMode_wall ordered n _ i (by rwa [same]), smul_zero]
  simp only [none _ _ (.inl rfl), none _ _ (.inr rfl), integral_zero, sub_zero,
    Finset.sum_const_zero, divergence] at total
  rw [integral_sub (integrableOn_boxRegion first) (integrableOn_boxRegion second),
    integral_const_mul] at total
  linarith

/-! ### Orthogonality -/

/-- **The integral of a product over a box** is the product of the integrals along the axes. -/
theorem integral_separated (ordered : ∀ i, a i < b i) (f : Fin 3 → ℝ → ℝ) :
    ∫ x in boxRegion a b, separated f x = ∏ i, ∫ z in a i..b i, f i z := by
  have preserving : MeasurePreserving (toCoordinates : ℝ³ → Fin 3 → ℝ) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have embedding : MeasurableEmbedding (toCoordinates : ℝ³ → Fin 3 → ℝ) :=
    toCoordinates.toHomeomorph.measurableEmbedding
  rw [boxRegion_eq_preimage]
  refine (preserving.setIntegral_preimage_emb embedding (fun y => ∏ i, f i (y i)) _).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [intervalIntegral.integral_of_le (ordered i).le, integral_Ioc_eq_integral_Ioo]

/-- **The square of a mode**, integrated over the box. -/
noncomputable def modeSquare (a b : Fin 3 → ℝ) (n : Fin 3 → ℕ) : ℝ :=
  ∏ i, if n i = 0 then b i - a i else (b i - a i) / 2

/-- It is positive. -/
theorem modeSquare_pos (ordered : ∀ i, a i < b i) (n : Fin 3 → ℕ) : 0 < modeSquare a b n :=
  Finset.prod_pos fun i _ => by
    have := sub_pos.mpr (ordered i)
    split_ifs <;> positivity

/-- **Different modes are orthogonal.** -/
theorem integral_boxMode_mul_boxMode (ordered : ∀ i, a i < b i) (n m : Fin 3 → ℕ) :
    ∫ x in boxRegion a b, boxMode a b n x * boxMode a b m x =
      if n = m then modeSquare a b n else 0 := by
  have product (x : ℝ³) : boxMode a b n x * boxMode a b m x = separated (fun i z =>
      Real.cos (waveNumber a b n i * (z - a i)) * Real.cos (waveNumber a b m i * (z - a i))) x := by
    unfold boxMode separated
    exact Finset.prod_mul_distrib.symm
  simp only [product]
  rw [integral_separated ordered]
  have each (i : Fin 3) : ∫ z in a i..b i, Real.cos (waveNumber a b n i * (z - a i)) *
      Real.cos (waveNumber a b m i * (z - a i)) =
        if n i = m i then (if n i = 0 then b i - a i else (b i - a i) / 2) else 0 := by
    have side := sub_pos.mpr (ordered i)
    have shift := intervalIntegral.integral_comp_sub_right (a := a i) (b := b i) (fun z =>
      Real.cos (waveNumber a b n i * z) * Real.cos (waveNumber a b m i * z)) (a i)
    rw [shift, sub_self]
    have form (k : Fin 3 → ℕ) (z : ℝ) : waveNumber a b k i * z =
        ((k i : ℤ) : ℝ) * Real.pi * z / (b i - a i) := by
      unfold waveNumber
      push_cast
      ring
    simp only [form]
    rw [integral_cos_mul_cos side]
    by_cases same : n i = m i
    · by_cases zero : n i = 0
      · simp [same ▸ zero, zero]
      · have : ¬ ((n i : ℤ) = -(m i : ℤ)) := by omega
        simp [same, same ▸ zero]
    · have : ¬ ((n i : ℤ) = -(m i : ℤ)) := by omega
      simp [same, this]
  rw [Finset.prod_congr rfl fun i _ => each i]
  split_ifs with same
  · subst same
    simp [modeSquare]
  · obtain ⟨i, other⟩ := Function.ne_iff.mp same
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [other])

end MicroSimulator

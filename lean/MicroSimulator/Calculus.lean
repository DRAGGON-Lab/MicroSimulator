module

public import Mathlib.Analysis.Calculus.ContDiff.Comp /- ContDiffAt.fderiv_right -/
public import Mathlib.Analysis.Calculus.FDeriv.Add /- fderiv_add -/
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM /- fderiv_clm_apply -/
public import Mathlib.Analysis.Calculus.FDeriv.Mul /- HasFDerivAt.smul -/
public import Mathlib.Analysis.Calculus.Gradient.Basic /- ∇ -/
public import Mathlib.Analysis.InnerProductSpace.Laplacian /- Δ -/
public import Mathlib.Analysis.InnerProductSpace.PiL2 /- EuclideanSpace -/

/-!
# The calculus of fields on `ℝⁿ`

Fields are functions on `ℝ^n`, Euclidean space of dimension `n`: `ℝ²` is the plane of a shallow
device and `ℝ³` the space a device and its cells occupy. The gradient `∇ p` of a pressure and the
Laplacian `Δ u` of a velocity are Mathlib's. The divergence of `u : ℝⁿ → ℝⁿ` is defined here as
the sum of the partial derivative of each component along its own axis,

  `div u = ∂u₁/∂x₁ + ⋯ + ∂uₙ/∂xₙ`.

In Lean the derivative of `u` at `x` is the linear map `fderiv ℝ u x`, the `i`-th unit vector is
`EuclideanSpace.single i 1`, and applying the first to the second gives the partial derivative of
`u` along axis `i`, whose `i`-th component is the term of the sum.

Four identities are what the model uses.

* The divergence is linear.
* The components of a gradient are the partial derivatives, `(∇f)_i = ∂f/∂x_i`.
* The divergence obeys a product rule, `div (g(H) F) = g'(H) ⟪∇H, F⟫ + g(H) div F`.
* The divergence of a gradient is the Laplacian, `div (∇f) = Δf`, for a function that is twice
  continuously differentiable. It joins the two ways of writing diffusion: as the Laplacian of a
  concentration, and as the divergence of the flux `-D ∇c`, which is the form that conserves.
-/

@[expose] public section

open Laplacian
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

/-- `ℝ^n`, Euclidean space of dimension `n`. Mathlib calls it `EuclideanSpace ℝ (Fin n)`. Its
points are functions from `Fin n = {0, …, n - 1}` to `ℝ`, and `‖·‖` is the Euclidean norm. -/
scoped notation "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

/-- `ℝ²`, the plane over which a shallow device is described. It is the same term as `ℝ^2`. -/
scoped notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- `ℝ³`, the space that a device and its cells occupy. It is the same term as `ℝ^3`. -/
scoped notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Divergence.** `div u = ∂u₁/∂x₁ + ⋯ + ∂uₙ/∂xₙ` for a vector field `u` on `ℝⁿ`. -/
noncomputable def div {n : ℕ} (u : ℝ^n → ℝ^n) (x : ℝ^n) : ℝ :=
  ∑ i, fderiv ℝ u x (EuclideanSpace.single i 1) i

variable {n : ℕ} {f : ℝ^n → ℝ} {x : ℝ^n}

/-- The divergence of a sum is the sum of the divergences. -/
theorem div_add {u w : ℝ^n → ℝ^n} (differentiable_u : DifferentiableAt ℝ u x)
    (differentiable_w : DifferentiableAt ℝ w x) :
    div (fun y => u y + w y) x = div u x + div w x := by
  unfold div
  rw [fderiv_fun_add differentiable_u differentiable_w, ← Finset.sum_add_distrib]
  rfl

/-- The divergence of a difference is the difference of the divergences. -/
theorem div_sub {u w : ℝ^n → ℝ^n} (differentiable_u : DifferentiableAt ℝ u x)
    (differentiable_w : DifferentiableAt ℝ w x) :
    div (fun y => u y - w y) x = div u x - div w x := by
  unfold div
  rw [fderiv_fun_sub differentiable_u differentiable_w, ← Finset.sum_sub_distrib]
  rfl

/-- The divergence of a constant multiple is the multiple of the divergence. -/
theorem div_const_smul {u : ℝ^n → ℝ^n} (a : ℝ)
    (differentiable_u : DifferentiableAt ℝ u x) :
    div (fun y => a • u y) x = a * div u x := by
  unfold div
  rw [fderiv_fun_const_smul differentiable_u, Finset.mul_sum]
  rfl

/-- **The components of a gradient are the partial derivatives.** -/
theorem gradient_apply (y : ℝ^n) (i : Fin n) :
    (∇ f y) i = fderiv ℝ f y (EuclideanSpace.single i 1) := by
  have pairing :
      ⟪∇ f y, EuclideanSpace.single i (1 : ℝ)⟫ = fderiv ℝ f y (EuclideanSpace.single i 1) :=
    InnerProductSpace.toDual_symm_apply
  rw [← pairing, EuclideanSpace.inner_single_right]
  simp

/-- The gradient of a twice continuously differentiable function is differentiable. -/
theorem differentiableAt_gradient (smooth : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (∇ f) x := by
  have differentiable : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (smooth.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact ((InnerProductSpace.toDual ℝ (ℝ^n)).symm.toContinuousLinearEquiv.differentiableAt).comp x
    differentiable

/-- **The divergence of a gradient is the Laplacian**, `div (∇f) = Δf`. -/
theorem div_gradient (smooth : ContDiffAt ℝ 2 f x) : div (∇ f) x = Δ f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.basisFun_apply]
  unfold div
  refine Finset.sum_congr rfl fun i _ => ?_
  have differentiable : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (smooth.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have component : (fun y => (∇ f y) i) = fun y => fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y => gradient_apply y i
  have projected : fderiv ℝ (∇ f) x (EuclideanSpace.single i 1) i =
      fderiv ℝ (fun y => (∇ f y) i) x (EuclideanSpace.single i 1) := by
    have chain := ((EuclideanSpace.proj i : ℝ^n →L[ℝ] ℝ).hasFDerivAt).comp x
      (differentiableAt_gradient smooth).hasFDerivAt
    have derivative := chain.fderiv
    simp only [Function.comp_def] at derivative
    rw [show (fun y => (∇ f y) i) = fun y => (EuclideanSpace.proj i : ℝ^n →L[ℝ] ℝ) (∇ f y)
      from rfl, derivative]
    rfl
  rw [projected, component, fderiv_clm_apply differentiable (differentiableAt_const _)]
  simp

/-- **The product rule for the divergence**, for a scalar that depends on position through a
function `H`: `div (g(H) F) = g'(H) ⟪∇H, F⟫ + g(H) div F`. -/
theorem div_comp_smul {g g' : ℝ → ℝ} {H : ℝ^n → ℝ} {F : ℝ^n → ℝ^n}
    (differentiable_g : HasDerivAt g (g' (H x)) (H x)) (differentiable_H : DifferentiableAt ℝ H x)
    (differentiable_F : DifferentiableAt ℝ F x) :
    div (fun y => g (H y) • F y) x = g' (H x) * ⟪∇ H x, F x⟫ + g (H x) * div F x := by
  have scalar : HasFDerivAt (fun y => g (H y)) (g' (H x) • fderiv ℝ H x) x :=
    differentiable_g.comp_hasFDerivAt x differentiable_H.hasFDerivAt
  have product : HasFDerivAt (fun y => g (H y) • F y)
      (g (H x) • fderiv ℝ F x + (g' (H x) • fderiv ℝ H x).smulRight (F x)) x :=
    scalar.smul differentiable_F.hasFDerivAt
  have pairing : ⟪∇ H x, F x⟫ = ∑ i, fderiv ℝ H x (EuclideanSpace.single i 1) * F x i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradient_apply]
    simp [mul_comm]
  unfold div
  rw [product.fderiv, pairing, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

end MicroSimulator

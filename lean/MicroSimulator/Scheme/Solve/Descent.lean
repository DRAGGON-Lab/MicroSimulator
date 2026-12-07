module

public import Mathlib.Algebra.Order.Star.Real /- the order of ℝ -/
public import Mathlib.Data.Matrix.Mul /- Matrix.mulVec, dotProduct -/
public import Mathlib.Tactic.Linarith /- nlinarith -/
public import Mathlib.Tactic.Ring /- ring -/

/-!
# Why the iterations descend

The pressure, momentum, and transport systems are each `A x = b` for a symmetric positive
operator `A`, and the solvers reach the solution by repeating a cheap step. Two facts say why the
steps are admissible, whatever the grid.

Write the *energy* `E(x) = ½ x · A x - b · x` and the *residual* `r = b - A x`. The solution is
where the energy is least and the residual vanishes.

* *A step with an exact length never raises the energy.* Along any direction `p`,

    `E(x + t p) = E(x) - t (p · r) + ½ t² (p · A p)`,

  which is least at `t = (p · r) / (p · A p)`, where it has fallen by `(p · r)² / (2 p · A p)`,
  and there the new residual is perpendicular to `p`. The conjugate-gradient kernels compute
  their step length as `(r · z) / (p · A p)` with `z` the preconditioned residual and
  `p = z + β p'` the new direction. That is this exact length when `r` is perpendicular to the
  direction before, `p'`, which the step before leaves it; the induction over the iterations is
  not stated here.

* *A damped step contracts the error.* If `α |z|² ≤ z · A z` and `|A z| ≤ β |z|`, the step
  `x + ω r` multiplies the squared error by at most `1 - 2 ω α + ω² β²`, which at `ω = α / β²`
  is `1 - α² / β²`, slow where the operator is poorly conditioned. This is the plain damped
  step. The smoother of the multigrid cycle is a different one: it divides the residual by the
  diagonal and damps by a fixed `0.8`, and this bound says nothing about it at that weight.

How fast conjugate gradients and multigrid converge is not proved here, and neither is the
contraction of the smoother the engine uses.

The engine takes its conjugate-gradient steps in `flow_pcg_step_length` and `flow_pcg_step`, in
`cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`, and in
`preconditioned_conjugate_gradient`, in `cpp/core/conjugate_gradient.hpp`.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

variable {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b : n → ℝ)

/-- **The energy** of a symmetric positive system, `E(x) = ½ x · A x - b · x`. -/
noncomputable def energy (x : n → ℝ) : ℝ :=
  1 / 2 * (x ⬝ᵥ A *ᵥ x) - b ⬝ᵥ x

/-- **The residual**, `r = b - A x`. -/
def residual (x : n → ℝ) : n → ℝ :=
  b - A *ᵥ x

variable {A b} {x p : n → ℝ} {t α β ω : ℝ}

/-- A symmetric operator can be moved across a dot product. -/
theorem dotProduct_mulVec_comm (symmetric : Aᵀ = A) (x y : n → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, symmetric, dotProduct_comm]

/-- **The energy along a direction** is a parabola in the step length. -/
theorem energy_add_smul (symmetric : Aᵀ = A) (x p : n → ℝ) (t : ℝ) :
    energy A b (x + t • p) =
      energy A b x - t * (p ⬝ᵥ residual A b x) + 1 / 2 * t ^ 2 * (p ⬝ᵥ A *ᵥ p) := by
  have crossed := dotProduct_mulVec_comm symmetric x p
  simp only [energy, residual, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_sub]
  rw [crossed, dotProduct_comm b p]
  ring

/-- **The exact step length**, `t = (p · r) / (p · A p)`. -/
noncomputable def exactStep (A : Matrix n n ℝ) (b x p : n → ℝ) : ℝ :=
  p ⬝ᵥ residual A b x / (p ⬝ᵥ A *ᵥ p)

/-- **What an exact step gains.** The energy falls by `(p · r)² / (2 p · A p)`. -/
theorem energy_exactStep (symmetric : Aᵀ = A) (curved : 0 < p ⬝ᵥ A *ᵥ p) :
    energy A b (x + exactStep A b x p • p) =
      energy A b x - (p ⬝ᵥ residual A b x) ^ 2 / (2 * (p ⬝ᵥ A *ᵥ p)) := by
  rw [energy_add_smul symmetric, exactStep]
  field_simp
  ring

/-- **An exact step never raises the energy.** -/
theorem energy_exactStep_le (symmetric : Aᵀ = A) (curved : 0 < p ⬝ᵥ A *ᵥ p) :
    energy A b (x + exactStep A b x p • p) ≤ energy A b x := by
  rw [energy_exactStep symmetric curved]
  have gained : 0 ≤ (p ⬝ᵥ residual A b x) ^ 2 / (2 * (p ⬝ᵥ A *ᵥ p)) := by positivity
  linarith

/-- **No other length along the direction does better.** -/
theorem energy_exactStep_le_energy (symmetric : Aᵀ = A) (curved : 0 < p ⬝ᵥ A *ᵥ p) (t : ℝ) :
    energy A b (x + exactStep A b x p • p) ≤ energy A b (x + t • p) := by
  rw [energy_exactStep symmetric curved, energy_add_smul symmetric]
  have completed : (p ⬝ᵥ residual A b x) ^ 2 / (2 * (p ⬝ᵥ A *ᵥ p)) -
      t * (p ⬝ᵥ residual A b x) + 1 / 2 * t ^ 2 * (p ⬝ᵥ A *ᵥ p) =
      (p ⬝ᵥ residual A b x - t * (p ⬝ᵥ A *ᵥ p)) ^ 2 / (2 * (p ⬝ᵥ A *ᵥ p)) := by
    field_simp
    ring
  have square_nonneg : 0 ≤ (p ⬝ᵥ residual A b x - t * (p ⬝ᵥ A *ᵥ p)) ^ 2 /
      (2 * (p ⬝ᵥ A *ᵥ p)) := by positivity
  linarith

/-- **After an exact step the residual is perpendicular to the direction.** -/
theorem dotProduct_residual_exactStep (curved : 0 < p ⬝ᵥ A *ᵥ p) :
    p ⬝ᵥ residual A b (x + exactStep A b x p • p) = 0 := by
  have stepped : p ⬝ᵥ residual A b (x + exactStep A b x p • p) =
      p ⬝ᵥ residual A b x - exactStep A b x p * (p ⬝ᵥ A *ᵥ p) := by
    simp only [residual, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [stepped, exactStep, div_mul_cancel₀ _ curved.ne', sub_self]

/-- **A damped step contracts the error.** For an operator bounded below by `α` and above by
`β`, the error `z` of an iterate becomes `z - ω A z` under the step `x + ω r`, and
`|z - ω A z|² ≤ (1 - 2 ω α + ω² β²) |z|²`. -/
theorem damped_step_contracts (ω_nonneg : 0 ≤ ω)
    (coercive : ∀ z : n → ℝ, α * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z)
    (bounded : ∀ z : n → ℝ, (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ β ^ 2 * (z ⬝ᵥ z)) (z : n → ℝ) :
    (z - ω • A *ᵥ z) ⬝ᵥ (z - ω • A *ᵥ z) ≤ (1 - 2 * ω * α + ω ^ 2 * β ^ 2) * (z ⬝ᵥ z) := by
  have expanded : (z - ω • A *ᵥ z) ⬝ᵥ (z - ω • A *ᵥ z) =
      z ⬝ᵥ z - 2 * ω * (z ⬝ᵥ A *ᵥ z) + ω ^ 2 * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (A *ᵥ z) z]
    ring
  have lower := mul_le_mul_of_nonneg_left (coercive z) ω_nonneg
  have upper := mul_le_mul_of_nonneg_left (bounded z) (sq_nonneg ω)
  rw [expanded]
  nlinarith

/-- **The best damping** `ω = α / β²` contracts the squared error by `1 - α² / β²`. -/
theorem contraction_best_damping (β_pos : 0 < β) :
    1 - 2 * (α / β ^ 2) * α + (α / β ^ 2) ^ 2 * β ^ 2 = 1 - α ^ 2 / β ^ 2 := by
  field_simp
  ring

end MicroSimulator

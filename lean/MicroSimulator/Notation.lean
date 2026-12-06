module

public import Mathlib.Analysis.Calculus.FDeriv.Basic /- fderiv -/
public import Mathlib.Analysis.InnerProductSpace.PiL2 /- EuclideanSpace -/

/-!
# Notation

General notation used throughout the library, so that statements read as they do on paper. It is
scoped to the `MicroSimulator` namespace: `open scoped MicroSimulator` turns it on.

* `ℝ^n`, Euclidean space of dimension `n`
* `ℝ²`, the plane of a shallow device, and `ℝ³`, the space a device occupies
* `div u`, the divergence of a vector field

The gradient `∇ p` of a pressure and the Laplacian `Δ u` of a velocity are Mathlib's, and a module
that uses them opens `Gradient` and `InnerProductSpace`.

The divergence of `u : ℝⁿ → ℝⁿ` at `x` is the sum of the partial derivative of each component
along its own axis,

  `div u = ∂u₁/∂x₁ + ⋯ + ∂uₙ/∂xₙ`.

In Lean the derivative of `u` at `x` is the linear map `fderiv ℝ u x`, the `i`-th unit vector is
`EuclideanSpace.single i 1`, and applying the first to the second gives the partial derivative of
`u` along axis `i`, whose `i`-th component is the term of the sum.
-/

@[expose] public section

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

end MicroSimulator

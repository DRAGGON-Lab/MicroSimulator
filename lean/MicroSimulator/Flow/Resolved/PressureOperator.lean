module

public import MicroSimulator.Flow.Resolved.Divergence /- D -/
public import Mathlib.Basic.Real.Basic /- ℝ -/

/-!
# The pressure operator

Where the fluid moves in proportion to the pressure gradient, `u = -m ∇p` with a *mobility* `m` on
each face, the conservation of volume becomes an equation for the pressure alone, with the operator

  `P = D diag(m) Dᵀ`.

It holds exactly for a shallow or a porous layer. The solver uses it for the full flow equations
too, with the inverse of the diagonal of `A` for `m`, to choose the direction of its next step.

`P` is symmetric, and its energy `p · P p` is a sum of squares, `dotProduct_P`. So the method of
conjugate gradients, which divides by that energy, applies.
-/

@[expose] public section

open Matrix

namespace MicroSimulator.FluidGrid

/-- **The pressure operator**, `P = D diag(m) Dᵀ`. -/
def P {K : Type*} [Field K] (g : FluidGrid K) (m : g.shape.Face → K) :
    Matrix g.shape.Sites g.shape.Sites K :=
  of fun s t => ∑ x, g.D s x * m x * g.D t x

/-- **The pressure operator is the product of the three matrices.** -/
theorem P_eq {K : Type*} [Field K] (g : FluidGrid K) (m : g.shape.Face → K) :
    g.P m = g.D * diagonal m * g.Dᵀ := by
  ext s t
  rw [P, of_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_diagonal, transpose_apply]

/-- **The pressure operator is symmetric.** -/
theorem transpose_P {K : Type*} [Field K] (g : FluidGrid K) (m : g.shape.Face → K) :
    (g.P m)ᵀ = g.P m := by
  simp [P_eq, transpose_mul, Matrix.mul_assoc]

/-- **The energy of a pressure** is what its gradient drives through the mobilities,
`p · P p = Σ_x m_x (Dᵀ p)_x²`. -/
theorem dotProduct_P (g : FluidGrid ℝ) (m : g.shape.Face → ℝ) (p : g.shape.Sites → ℝ) :
    p ⬝ᵥ g.P m *ᵥ p = ∑ x, m x * (g.Dᵀ *ᵥ p) x ^ 2 := by
  rw [P_eq, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    ← mulVec_mulVec]
  exact Finset.sum_congr rfl fun x _ => by rw [mulVec_diagonal]; ring

/-- **The energy is never negative.** -/
theorem dotProduct_P_nonneg (g : FluidGrid ℝ) {m : g.shape.Face → ℝ} (m_nonneg : ∀ x, 0 ≤ m x)
    (p : g.shape.Sites → ℝ) : 0 ≤ p ⬝ᵥ g.P m *ᵥ p := by
  rw [dotProduct_P]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (m_nonneg x) (sq_nonneg _)

section Examples

variable (g : FluidGrid ℚ)

/-- **`P p`**, worked out on a grid, with the entries of `P`: its diagonal, less its entry for the
next site below and above along each axis, and the sum of its row, which is what a site gives up
through the edge of the grid. -/
def pressureOperatorOf (name : String) (p : g.shape.Sites → ℚ) : Example :=
  let m (x : g.shape.Face) : ℚ := (scatter 13 x.1 x.2 / 8 + 1 / 4) * g.h x.1 ^ 2
  let toward (up : Bool) (axis : Fin 3) (t : g.shape.Sites) : ℚ :=
    (Lattice.shift t axis up).elim 0 fun s => -g.P m t s
  let scale := productScale [g.P m] p
  g.worked name [("mobility", .faces m), ("given up at the edge", .sites fun t => ∑ s, g.P m t s),
      ("diagonal", .sites fun t => g.P m t t),
      ("below along x", .sites (toward false 0)), ("below along y", .sites (toward false 1)),
      ("below along z", .sites (toward false 2)), ("above along x", .sites (toward true 0)),
      ("above along y", .sites (toward true 1)), ("above along z", .sites (toward true 2)),
      ("pressure", .sites p)]
    [("P p", ⟨.sites (g.P m *ᵥ p), .sites scale⟩),
      ("energy", ⟨.number (p ⬝ᵥ g.P m *ᵥ p), .number (∑ t, |p t| * scale t)⟩)]

/-- **The worked examples of the pressure operator**: a pressure on each grid, and each site alone
on the smallest. -/
def pressureOperatorExamples : List Example :=
  examples.map (fun (name, g) => g.pressureOperatorOf name g.pressure) ++
    (smallCorner.shape.sites.map fun t =>
      smallCorner.pressureOperatorOf "one site alone" (unitAt t))

end Examples

end MicroSimulator.FluidGrid

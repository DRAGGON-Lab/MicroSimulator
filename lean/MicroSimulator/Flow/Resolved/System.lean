module

public import MicroSimulator.Flow.Resolved.Divergence /- D, G -/
public import MicroSimulator.Flow.Resolved.Momentum /- A, posDef_A -/
public import MicroSimulator.Flow.Resolved.WeightedContinuity /- StaggeredGrid, its one velocity -/
public import Mathlib.Data.Matrix.Block /- fromBlocks -/

/-!
# The flow equations

The flow solver finds a velocity `u` on the faces and a pressure `p` at the sites with

  `A u + G p = f`,   `D u = 0`,

the balance of momentum at each face and the conservation of volume at each site. `A` is the
momentum operator of `Momentum`, and `D` and `G = -Dᵀ` are the divergence and the gradient of
`Divergence`. For every forcing `f` these equations have exactly one velocity, `existsUnique_flow`,
as long as something holds the fluid: a wall, drag or inertia.

The solver works with both equations as one matrix. It scales the second by a number `c`, to bring
the two to a similar size, and multiplies each velocity in it by the share `W` of the face that is
open:

  `[ A    G ]`
  `[ cDW  0 ]`.

With every face fully open the scale changes nothing: the matrix has the same solutions,
`blockMatrix_mulVec_eq_iff`.

The worked examples give the equations of a whole solve, for a flow along `x`, and leave the answer
to the solver: its velocity and pressure have to satisfy them.
-/

@[expose] public section

open Matrix

namespace MicroSimulator.FluidGrid

/-- **The matrix of the flow equations**, with the continuity rows scaled by `c` and the open share
`W` of each face. -/
def blockMatrix {K : Type*} [Field K] (g : FluidGrid K) (drag W : g.shape.Face → K) (c : K) :
    Matrix (g.shape.Face ⊕ g.shape.Sites) (g.shape.Face ⊕ g.shape.Sites) K :=
  fromBlocks (g.A drag) g.G (c • (g.D * diagonal W)) 0

section Theorems

variable {g : FluidGrid ℝ} {drag : g.shape.Face → ℝ}

/-- **The flow equations of a grid**, with the facts that determine a flow. -/
noncomputable def flowEquations (nonneg : ∀ x, 0 ≤ g.hold x + g.dragOn drag x)
    (held : g.IsHeld drag) : StaggeredGrid g.shape.Face g.shape.Sites where
  A := g.A drag
  D := g.D
  posDef_A := posDef_A nonneg held

/-- **The flow equations have exactly one velocity for every forcing.** -/
theorem existsUnique_flow (nonneg : ∀ x, 0 ≤ g.hold x + g.dragOn drag x) (held : g.IsHeld drag)
    (f : g.shape.Face → ℝ) :
    ∃! u, ∃ p, g.A drag *ᵥ u + g.G *ᵥ p = f ∧ g.D *ᵥ u = 0 := by
  obtain ⟨u, ⟨p, flow⟩, unique⟩ :=
    StaggeredGrid.existsUnique_velocity (grid := flowEquations nonneg held) f
  exact ⟨u, ⟨p, flow.momentum, flow.incompressible⟩,
    fun v ⟨q, momentum, incompressible⟩ => unique v ⟨q, momentum, incompressible⟩⟩

/-- **The solver's matrix has the solutions of the flow equations**, at any scale but zero. -/
theorem blockMatrix_mulVec_eq_iff {c : ℝ} (c_ne_zero : c ≠ 0) (f u : g.shape.Face → ℝ)
    (p : g.shape.Sites → ℝ) :
    g.blockMatrix drag 1 c *ᵥ Sum.elim u p = Sum.elim f 0 ↔
      g.A drag *ᵥ u + g.G *ᵥ p = f ∧ g.D *ᵥ u = 0 := by
  have all_open : diagonal (1 : g.shape.Face → ℝ) = 1 := diagonal_one
  rw [blockMatrix, all_open, Matrix.mul_one, fromBlocks_mulVec, Sum.elim_eq_iff]
  simp [smul_mulVec, c_ne_zero]

end Theorems

section Examples

variable (g : FluidGrid ℚ)

/-- The scale of the continuity rows in the examples: the inverse of the smallest spacing. -/
def exampleScale : ℚ := 1 / min (min (g.h 0) (g.h 1)) (g.h 2)

/-- **The whole matrix applied to a velocity and a pressure**, worked out on a grid. -/
def blockOf (name : String) : Example :=
  let W := g.openShare
  let c := g.exampleScale
  let unknowns := Sum.elim g.velocity g.pressure
  let product := g.blockMatrix g.exampleDrag W c *ᵥ unknowns
  let scale := productScale
    ((g.partsOfA g.exampleDrag).map (fromBlocks · 0 0 0) ++
      [fromBlocks 0 g.G (c • (g.D * diagonal W)) 0]) unknowns
  g.worked name [("drag", .faces g.exampleDrag), ("open share", .faces W), ("scale", .number c),
      ("velocity", .faces g.velocity), ("pressure", .sites g.pressure)]
    [("A u + G p", ⟨.faces (product ∘ .inl), .faces (scale ∘ .inl)⟩),
      ("c D W u", ⟨.sites (product ∘ .inr), .sites (scale ∘ .inr)⟩)]

/-- **The worked examples of the whole matrix.** -/
def blockExamples : List Example :=
  examples.map fun (name, g) => g.blockOf name

/-- **The equations of a flow along an axis** with a given drag at each site, driven by a pressure
that falls by one from a spacing's half before the inlet to as far beyond the outlet. The pressure
solved for is the correction to that even fall. -/
def solveOf (name : String) (axis : Fin 3) (drag : g.shape.Sites → ℚ) : Example :=
  let M := g.blockMatrix (g.meanBeside drag) 1 g.exampleScale
  let push := 1 / ((g.shape.dim axis + 1) * g.h axis)
  { g.worked name [("drag", .sites drag), ("axis", .number axis.val)] [] with
    equations := g.shape.places.map fun i =>
      { terms := g.shape.places.filterMap fun j => if M i j = 0 then none else some (M i j, j)
        right := i.elim (fun x => if x.1 = axis ∧ g.carries x then push else 0) 0 } }

/-- **The worked examples of a solve**: two open channels one site deep, whose flow is the profile
of `DiscretePoiseuille`, and a channel with an obstacle and a drag that varies. -/
def solveExamples : List Example := [
  (device ⟨5, 4, 1⟩ ![1, 1 / 2, 1] fun _ _ _ => false).solveOf "a channel along x" 0 0,
  (around ⟨3, 6, 1⟩ ![1 / 2, 1, 1] (fun _ => false) (·.1 == 1)).solveOf "a channel along y" 1 0,
  let g := device ⟨5, 4, 2⟩ ![1, 1 / 2, 1] fun x y _ => x == 2 && y == 1
  g.solveOf "an obstacle in a bed" 0 fun t => scatter 13 4 t / 4]

end Examples

end MicroSimulator.FluidGrid

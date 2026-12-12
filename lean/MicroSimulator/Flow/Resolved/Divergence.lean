module

public import MicroSimulator.Grid.Examples /- FluidGrid, the example grids -/
public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/
public import Mathlib.Tactic.Ring /- ring -/

/-!
# The divergence and the pressure gradient

The *divergence* `D` gives what the faces of a fluid site carry out of it: along each axis, the
velocity of its upper face less that of its lower face, over the spacing. The flow of an
incompressible fluid has none.

The *pressure gradient* is defined here as the negative transpose of the divergence,

  `G = -Dᵀ`,

so that the pressure does no work on a flow without divergence, `p · D u = -(G p) · u`. This is what
makes the flow equations symmetric. `G_mulVec` shows that it is the gradient one expects: on a face
that carries flow, the pressure above it less the pressure below it, over the spacing, with no
pressure read from a solid site or from beyond the edge of the grid. The pressure held at a port
enters as a force.
-/

@[expose] public section

open Matrix

namespace MicroSimulator.FluidGrid

variable {K : Type*} [Field K] (g : FluidGrid K)

/-- **The divergence**: `1 / h` at a fluid site for its upper face along each axis, and `-1 / h` for
its lower face, of the faces that carry flow. -/
def D : Matrix g.shape.Sites g.shape.Face K := fun t x =>
  if g.fluid t ∧ g.carries x then
    ((if x.2 = g.shape.upperFace x.1 t then 1 else 0) -
      (if x.2 = g.shape.lowerFace x.1 t then 1 else 0)) / g.h x.1
  else 0

/-- **The pressure gradient**, `G = -Dᵀ`. -/
def G : Matrix g.shape.Face g.shape.Sites K :=
  -g.Dᵀ

/-- **The pressure on one side of a face**: that of the site there, if it is fluid, and zero
otherwise. -/
def pressureAt (p : g.shape.Sites → K) (side : Option g.shape.Sites) : K :=
  (side.filter g.fluid).elim 0 p

/-- **The gradient is the difference of the pressures beside a face**, over the spacing. -/
theorem G_mulVec (p : g.shape.Sites → K) {x : g.shape.Face} (carries : g.carries x) :
    (g.G *ᵥ p) x =
      (g.pressureAt p (g.shape.upperSite x.1 x.2) - g.pressureAt p (g.shape.lowerSite x.1 x.2)) /
        g.h x.1 := by
  have picked : ∀ side : Option g.shape.Sites,
      g.pressureAt p side = ∑ t, if side = some t ∧ g.fluid t then p t else 0 := by
    intro side
    cases side with
    | none => simp [pressureAt]
    | some s =>
      by_cases fluid : g.fluid s <;>
        simp [pressureAt, Option.filter, fluid, ite_and, Finset.sum_ite_eq]
  rw [picked, picked, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  change -g.D t x * p t = _
  simp only [D, carries, and_true, Shape.upperSite_eq_some, Shape.lowerSite_eq_some]
  by_cases fluid : g.fluid t
  · simp only [fluid, and_true, ↓reduceIte]
    split_ifs <;> ring
  · simp [fluid]

section Examples

variable (g : FluidGrid ℚ)

/-- **`D W u`**, worked out on a grid, with `W` the open share of each face. -/
def divergenceOf (name : String) (u : g.shape.Face → ℚ) : Example :=
  g.worked name [("open share", .faces g.openShare), ("velocity", .faces u)]
    [("D W u", ⟨.sites (g.D *ᵥ (g.openShare * u)),
      .sites (productScale [g.D] (g.openShare * u))⟩)]

/-- **`G p`**, worked out on a grid. -/
def gradientOf (name : String) (p : g.shape.Sites → ℚ) : Example :=
  g.worked name [("pressure", .sites p)]
    [("G p", ⟨.faces (g.G *ᵥ p), .faces (productScale [g.G] p)⟩)]

/-- **The worked examples of the divergence**: a flow on each grid, and each face alone on the
smallest. -/
def divergenceExamples : List Example :=
  examples.map (fun (name, g) => g.divergenceOf name g.velocity) ++
    smallCorner.carryingFaces.map fun x => smallCorner.divergenceOf "one face alone" (unitAt x)

/-- **The worked examples of the gradient.** The pressures are given in the solid too. -/
def gradientExamples : List Example :=
  examples.map fun (name, g) => g.gradientOf name g.pressure

end Examples

end MicroSimulator.FluidGrid

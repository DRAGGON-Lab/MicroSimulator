module

public import MicroSimulator.Grid.Examples /- FluidGrid, the example grids -/
public import MicroSimulator.WeightedGraph /- laplacian, posDef -/

/-!
# The momentum operator

In slow flow three forces on the fluid at a face balance the pressure: the viscous pull of the
fluid beside it, the pull of nearby walls, and the drag of the cells and of porous material.
Divided by the viscosity, all three are linear in the velocities `u`, and together they are the
*momentum operator*

  `A = L + diag(hold) + diag(drag)`.

*Viscosity* is the second difference of the velocity along each axis. It joins a face to the next
face of the same component by the weight `1 / h²` where both carry flow, so it is the Laplacian `L`
of a weighted graph of faces, `WeightedGraph`.

*Walls* hold the fluid still. Where the next face carries no flow the difference is against zero,
and that adds to the face's own coefficient, its `hold`. Along the face's own axis the zero stands
on the next face, one spacing away, and adds `1 / h²`. Across it the zero stands where the wall is:
one spacing away if the next face touches fluid, and half a spacing away, adding `2 / h²`, if it is
inside a solid or beyond the edge of the grid. At an inlet or an outlet the flow leaves freely
along its own axis, and nothing is added.

*Drag* is given for each face. It also carries the inertia of a time step, and it corrects `hold`
where a wall stands at some other distance, so it may be negative as long as `hold + drag` is not.

An axis one site deep has no neighbors to differ from, and is passed over.

`A` is symmetric, and `posDef_A` proves it positive definite when every face is joined through the
flow to one that something holds. That fails only for fluid that touches no wall, has no drag and
has no inertia, which nothing keeps from drifting. `Flow.Resolved.System` uses it to show that the
flow equations have exactly one velocity.
-/

@[expose] public section

open Matrix Relation

namespace MicroSimulator.FluidGrid

variable {K : Type*} [Field K] (g : FluidGrid K)

/-- **The viscous weight between two faces**: `1 / h²` where one is the next from the other along an
axis more than one site deep, and both carry flow. -/
def w (x y : g.shape.Face) : K :=
  ∑ d : Lattice.Direction,
    if g.shape.dim d.1 ≠ 1 ∧ Shape.step x d = some y ∧ g.carries x ∧ g.carries y then
      1 / g.h d.1 ^ 2
    else 0

/-- **How strongly a wall holds a face** from one direction, as a multiple of `1 / h²`. -/
def holdToward {K : Type*} [Zero K] [One K] [OfNat K 2] (g : FluidGrid K) (x : g.shape.Face)
    (d : Lattice.Direction) : K :=
  if g.shape.dim d.1 = 1 then 0
  else match Shape.step x d with
    | some y => if g.carries y then 0 else if d.1 = x.1 ∨ g.touchesFluid y then 1 else 2
    | none => if d.1 = x.1 then 0 else 2

/-- **What the walls add to a face's coefficient.** A face that carries no flow is given one, which
holds its velocity at zero. -/
def hold (x : g.shape.Face) : K :=
  if g.carries x then ∑ d, g.holdToward x d / g.h d.1 ^ 2 else 1

/-- **The drag on the faces that carry flow.** -/
def dragOn (drag : g.shape.Face → K) (x : g.shape.Face) : K :=
  if g.carries x then drag x else 0

/-- **The momentum operator**, `A = L + diag(hold) + diag(drag)`. -/
def A (drag : g.shape.Face → K) : Matrix g.shape.Face g.shape.Face K :=
  WeightedGraph.laplacian g.w + diagonal g.hold + diagonal (g.dragOn drag)

section Theorems

variable {g : FluidGrid ℝ} {drag : g.shape.Face → ℝ}

/-- The viscous weights are symmetric, because a step can be retraced. -/
theorem w_symm (x y : g.shape.Face) : g.w x y = g.w y x := by
  let reverse : Lattice.Direction ≃ Lattice.Direction :=
    ⟨fun d => (d.1, !d.2), fun d => (d.1, !d.2), fun d => by simp, fun d => by simp⟩
  refine Fintype.sum_equiv reverse _ _ fun d => ?_
  have retraced : Shape.step x d = some y ↔ Shape.step y (d.1, !d.2) = some x := Shape.step_symm
  simp only [reverse, Equiv.coe_fn_mk, retraced, and_comm (a := g.carries x = true)]

/-- The viscous weights are not negative. -/
theorem w_nonneg (x y : g.shape.Face) : 0 ≤ g.w x y :=
  Finset.sum_nonneg fun d _ => by split_ifs <;> positivity

/-- A wall never lowers a face's coefficient. -/
theorem hold_nonneg (x : g.shape.Face) : 0 ≤ g.hold x := by
  unfold hold
  split_ifs
  · refine Finset.sum_nonneg fun d _ => div_nonneg ?_ (sq_nonneg _)
    unfold holdToward
    cases Shape.step x d <;> dsimp only <;> split_ifs <;> norm_num
  · exact zero_le_one

/-- **Every face is held**: it is joined, through faces that carry flow, to one that a wall, drag or
inertia holds. -/
def IsHeld (g : FluidGrid ℝ) (drag : g.shape.Face → ℝ) : Prop :=
  ∀ x, ∃ y, ReflTransGen (fun a b => 0 < g.w a b) x y ∧ 0 < g.hold y + g.dragOn drag y

/-- **The momentum operator is positive definite** where the walls and the drag together never push
a face, and every face is held. -/
theorem posDef_A (nonneg : ∀ x, 0 ≤ g.hold x + g.dragOn drag x) (held : g.IsHeld drag) :
    (g.A drag).PosDef := by
  rw [A, add_assoc, diagonal_add]
  exact WeightedGraph.posDef w_symm w_nonneg nonneg held

/-- **A positive drag holds every face.** -/
theorem isHeld_of_drag_pos (positive : ∀ x, 0 < drag x) : g.IsHeld drag := fun x =>
  ⟨x, ReflTransGen.refl, by
    by_cases carries : g.carries x
    · simpa [dragOn, carries] using add_pos_of_nonneg_of_pos (hold_nonneg x) (positive x)
    · simp [dragOn, hold, carries]⟩

/-- A face that carries no flow keeps its own value. -/
theorem A_mulVec_of_not_carries {x : g.shape.Face} (idle : g.carries x = false)
    (u : g.shape.Face → ℝ) : (g.A drag *ᵥ u) x = u x := by
  simp [A, add_mulVec, WeightedGraph.laplacian_mulVec, mulVec_diagonal, w, hold, dragOn, idle]

end Theorems

section Examples

variable (g : FluidGrid ℚ)

/-- A drag for the examples: negative on some of the faces a wall holds. -/
def exampleDrag (x : g.shape.Face) : ℚ :=
  scatter 17 x.1 x.2 / 4 - if 0 < g.hold x then 1 / 4 else 0

/-- The parts of `A`: viscosity, walls and drag. -/
def partsOfA (drag : g.shape.Face → ℚ) : List (Matrix g.shape.Face g.shape.Face ℚ) :=
  [WeightedGraph.laplacian g.w, diagonal g.hold, diagonal (g.dragOn drag)]

/-- The parts of `A` add up to it. -/
theorem sum_partsOfA (drag : g.shape.Face → ℚ) : (g.partsOfA drag).sum = g.A drag := by
  simp [partsOfA, A, add_assoc]

/-- **`A u`**, worked out on a grid. -/
def momentumOf (name : String) (u : g.shape.Face → ℚ) : Example :=
  g.worked name [("drag", .faces g.exampleDrag), ("velocity", .faces u)]
    [("A u", ⟨.faces (g.A g.exampleDrag *ᵥ u),
      .faces (productScale (g.partsOfA g.exampleDrag) u)⟩)]

/-- **The worked examples of the momentum operator**: a flow on each grid, and on the smallest the
flow through each face alone, which reads out the column of `A` of every face that carries flow. -/
def momentumExamples : List Example :=
  examples.map (fun (name, g) => g.momentumOf name g.velocity) ++
    smallCorner.carryingFaces.map fun x => smallCorner.momentumOf "one face alone" (unitAt x)

end Examples

end MicroSimulator.FluidGrid

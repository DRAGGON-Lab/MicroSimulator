module

public import MicroSimulator.Flow.Kernels.Resolved.Momentum.Spec /- Flow.Kernels.momentum -/
public import MicroSimulator.Flow.Scheme.Resolved.MomentumKernel /- FaceLattice, momentumValue -/

/-!
# The momentum operator of the specification is the engine's stencil

`Flow.Kernels.momentum` specifies the momentum operator over any arithmetic, as the kernels evaluate
it: one direction at a time, from a flat description of the grid and its masks. `MomentumKernel`
states the operator over `ℝ` for the faces of one velocity component, as a `FaceLattice`, and
proves that it is the stencil `L + diag(e)` of `Stencil`, which is positive definite wherever
every face is held.

This module joins the two. Inputs that meet the operator's conditions, `IsMomentumInput`, give a
`FaceLattice` for each component, and over `ℝ` the specification is that lattice's operator at
every face. So the theorems of `Stencil`, `StaggeredGrid`, and `Solvability` hold of the
specification the kernels are tested against:

* on a field that vanishes on the faces that carry no flow, the operator is the stencil;
* the stencil is positive definite wherever every face is joined to one that is held.

The conditions are what the engine's assembly guarantees: positive spacings, faces that carry
flow exist, and the coefficient of each face that carries flow, its drag and what the operator's
own arithmetic adds, is not negative. The drag of a single face may be negative, where the grid
states a wall farther than the operator's own.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Matrix Flow.Kernels Engine _root_.MicroSimulator.Lattice

variable {grid : Grid ℝ} {active present : FaceField grid.shape Bool}
  {faceDrag : FaceField grid.shape ℝ}

/-- **The conditions of the momentum operator**: what the engine's assembly guarantees of the
grid, the masks, and the drag it hands the operator. -/
structure IsMomentumInput (grid : Grid ℝ) (active present : FaceField grid.shape Bool)
    (faceDrag : FaceField grid.shape ℝ) : Prop where
  /-- the spacings are positive -/
  spacing_pos : ∀ axis, 0 < grid.spacing axis
  /-- a face that carries flow exists -/
  present_of_active : ∀ component i, active component i = true → present component i = true
  /-- the coefficient of a face that carries flow, its drag and what the operator's own
  arithmetic adds, is not negative -/
  coefficient_nonneg : ∀ component i, active component i = true →
    0 ≤ faceDrag component i + ∑ d : Direction,
      hold component (fun j => active component j = true) (fun j => present component j = true)
        i d / grid.spacing d.1 ^ 2

/-- **The faces of one component** as a `FaceLattice`, from inputs that meet the operator's
conditions. -/
def faceLattice (valid : IsMomentumInput grid active present faceDrag) (component : Fin 3) :
    FaceLattice (grid.shape.faceDim component 0) (grid.shape.faceDim component 1)
      (grid.shape.faceDim component 2) where
  component := component
  h := grid.spacing
  active j := active component j = true
  present j := present component j = true
  drag := faceDrag component
  h_pos := valid.spacing_pos
  coefficient_nonneg := valid.coefficient_nonneg component
  present_of_active := valid.present_of_active component

variable (valid : IsMomentumInput grid active present faceDrag) (input : FaceField grid.shape ℝ)
  (component : Fin 3)

include valid in
/-- **The value read in a direction** is the one the lattice's operator reads. -/
theorem neighbor_eq (i : grid.shape.Faces component) (d : Direction) :
    neighbor grid input present component i d =
      (faceLattice valid component).neighborValue (input component) i d := by
  unfold neighbor FaceLattice.neighborValue
  cases shift i d.1 d.2 with
  | none => rfl
  | some j =>
    dsimp only
    by_cases along : d.1 = component
    · simp only [along, ↓reduceIte, faceLattice]
    · by_cases present_j : present component j = true
      · simp only [along, present_j, ↓reduceIte, faceLattice]
      · simp only [along, present_j, Bool.false_eq_true, ↓reduceIte, faceLattice]

include valid in
/-- **One direction of the specification** takes away what the lattice's operator does in that
direction. -/
theorem momentumStep_eq (i : grid.shape.Faces component) (value : ℝ) (d : Direction) :
    momentumStep grid input present component i value d =
      value - (if siteCount (grid.shape.faceDim component 0) (grid.shape.faceDim component 1)
          (grid.shape.faceDim component 2) component d.1 = 1 then 0
        else ((faceLattice valid component).neighborValue (input component) i d -
          input component i) / (faceLattice valid component).h d.1 ^ 2) := by
  rw [Shape.siteCount_faceDim, ← neighbor_eq valid]
  unfold momentumStep Grid.inverseSpacingSquared
  simp only [faceLattice]
  split_ifs <;> ring

include valid in
/-- **The specification is the lattice's operator.** Over `ℝ`, at every face of every component,
the momentum operator the kernels are tested against is the operator of `MomentumKernel`. -/
theorem momentum_eq_momentumValue (i : grid.shape.Faces component) :
    momentum grid input active present faceDrag component i =
      (faceLattice valid component).momentumValue (input component) i := by
  unfold momentum FaceLattice.momentumValue
  have same_active : (faceLattice valid component).active i ↔ active component i = true :=
    Iff.rfl
  by_cases active_i : active component i = true
  · have lattice_active : (faceLattice valid component).active i := same_active.mpr active_i
    simp only [active_i, lattice_active, ↓reduceIte, directions, List.foldl_cons, List.foldl_nil,
      momentumStep_eq valid input component i, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool]
    simp only [faceLattice]
    ring_nf
  · have lattice_inactive : ¬ (faceLattice valid component).active i :=
      fun held => active_i (same_active.mp held)
    simp only [active_i, lattice_inactive, Bool.false_eq_true, ↓reduceIte]

include valid in
/-- **The specification is the stencil.** On a field that vanishes on the faces that carry no
flow, the momentum operator is the operator `L + diag(e)` of `Stencil`. -/
theorem momentum_eq_stencil (vanishes : ∀ j, active component j = false → input component j = 0)
    (i : grid.shape.Faces component) :
    momentum grid input active present faceDrag component i =
      ((faceLattice valid component).pressureGrid.stencil (faceLattice valid component).e
        *ᵥ input component) i := by
  rw [momentum_eq_momentumValue valid]
  refine FaceLattice.momentumValue_eq_stencil (fun j inactive => vanishes j ?_) i
  simpa [faceLattice] using inactive

include valid in
/-- **The stencil of the specification is positive definite**, where every face is joined,
through faces that carry flow, to one whose own coefficient is positive. -/
theorem posDef_stencil
    (reaches : ∀ i, ∃ k, Relation.ReflTransGen
        (fun a b => 0 < (faceLattice valid component).w a b) i k ∧
      0 < (faceLattice valid component).e k) :
    ((faceLattice valid component).pressureGrid.stencil
      (faceLattice valid component).e).PosDef :=
  FaceLattice.posDef_stencil reaches

end Flow.Kernels

end MicroSimulator

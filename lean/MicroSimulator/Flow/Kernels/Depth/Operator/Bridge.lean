module

public import MicroSimulator.Flow.Kernels.Depth.Operator.Spec /- Flow.Kernels.depthOperator -/
public import MicroSimulator.Flow.Scheme.Resolved.Solvability /- exists_transpose_mulVec_eq -/
public import MicroSimulator.Flow.Scheme.Resolved.Stencil /- PressureGrid.stencil, posDef_stencil -/
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse /- mulVec_surjective_iff_isUnit -/
public import Mathlib.LinearAlgebra.Matrix.PosDef /- PosDef.isUnit -/

/-!
# The depth-averaged operator of the specification is a pressure grid

`Flow.Kernels.depthOperator` specifies the operator of the depth-averaged system over any
arithmetic, as the kernels evaluate it: over the active sites, through a list of six neighbors
for each, one direction at a time. `PressureGrid` states the system of the shallow solver over
`ℝ`, the outflow `(L p)_i = Σ_j w_ij (p_i - p_j)` of a symmetric grid of conductances, and
`Stencil` proves that `L + diag(e)` is positive definite where every column is joined to one
whose own coefficient is positive.

This module joins the two. The *weight* between two active sites is the sum, over the slots of
the first that name the second, of the slot's conductance over the square of the spacing along
its axis. Inputs that meet the operator's conditions, `IsDepthInput`, make it symmetric and not
negative, so they give a `PressureGrid` of the active sites, and over `ℝ`

  `depthOperator x = L x + diag(b) x`,

the stencil of that grid with the boundary conductances on the diagonal. So the theorems of
`PressureGrid`, `Stencil`, and `Solvability` hold of the specification the kernels are tested
against:

* the operator is symmetric, and positive definite where every active site is joined, through
  faces that conduct, to one with a boundary conductance; there it has exactly one solution for
  every right side, the pressure the solve converges to;
* the operator has a solution for every right side orthogonal to what it annihilates, whether or
  not it is definite.

The conditions are what the engine's assembly, the constructor of `DepthAveragedFlowSystem` in
`cpp/core/flow_depth_system.hpp`, guarantees: positive spacings, conductances that are not
negative, and neighbors that retrace one another. Where a site names a neighbor in a direction,
the neighbor names the site in the reverse direction, with the same conductance, since the
assembly gives both slots the harmonic mean of the two mobilities, which does not depend on
their order (`harmonicMean_comm`).
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Matrix Flow.Kernels Engine _root_.MicroSimulator.Lattice

variable {n : ℕ}

/-- **The conditions of the depth-averaged operator**: what the engine's assembly guarantees of
the spacings, the neighbors, and the conductances it hands the operator. -/
structure IsDepthInput (grid : Grid ℝ) (neighbor : Fin n → Direction → Option (Fin n))
    (conductance : Fin n → Direction → ℝ) (boundaryConductance : Fin n → ℝ) : Prop where
  /-- the spacings are positive -/
  spacing_pos : ∀ axis, 0 < grid.spacing axis
  /-- the conductance to a neighbor is not negative -/
  conductance_nonneg : ∀ i d j, neighbor i d = some j → 0 ≤ conductance i d
  /-- the conductance to the boundary is not negative -/
  boundary_nonneg : ∀ i, 0 ≤ boundaryConductance i
  /-- a neighbor names the site in the reverse direction -/
  neighbor_reverse : ∀ i d j, neighbor i d = some j → neighbor j (reverse d) = some i
  /-- with the same conductance -/
  conductance_reverse : ∀ i d j, neighbor i d = some j →
    conductance j (reverse d) = conductance i d

/-- **The weight between two active sites**: over the directions in which the first names the
second, the conductance over the square of the spacing. -/
noncomputable def depthWeight (grid : Grid ℝ) (neighbor : Fin n → Direction → Option (Fin n))
    (conductance : Fin n → Direction → ℝ) (i j : Fin n) : ℝ :=
  ∑ d : Direction,
    if neighbor i d = some j then conductance i d * grid.inverseSpacingSquared d.1 else 0

variable {grid : Grid ℝ} {neighbor : Fin n → Direction → Option (Fin n)}
  {conductance : Fin n → Direction → ℝ} {boundaryConductance : Fin n → ℝ}

/-- **The weight is symmetric**: each direction in which `i` names `j` is the reverse of one in
which `j` names `i`, with the same conductance along the same axis. -/
theorem depthWeight_symm (valid : IsDepthInput grid neighbor conductance boundaryConductance)
    (i j : Fin n) :
    depthWeight grid neighbor conductance i j = depthWeight grid neighbor conductance j i := by
  have involutive : Function.Involutive reverse := reverse_reverse
  have term : ∀ d : Direction,
      (if neighbor i d = some j then conductance i d * grid.inverseSpacingSquared d.1 else 0) =
        if neighbor j (reverse d) = some i then
          conductance j (reverse d) * grid.inverseSpacingSquared (reverse d).1
        else 0 := by
    intro d
    by_cases named : neighbor i d = some j
    · simp only [named, valid.neighbor_reverse i d j named, ↓reduceIte,
        valid.conductance_reverse i d j named]
      rfl
    · have unnamed : neighbor j (reverse d) ≠ some i := fun back =>
        named (by simpa [reverse_reverse] using valid.neighbor_reverse j (reverse d) i back)
      simp only [named, unnamed, ↓reduceIte]
  unfold depthWeight
  rw [Finset.sum_congr rfl fun d _ => term d]
  exact Equiv.sum_comp involutive.toPerm
    (fun d => if neighbor j d = some i then
      conductance j d * grid.inverseSpacingSquared d.1 else 0)

/-- **The weight is not negative.** -/
theorem depthWeight_nonneg (valid : IsDepthInput grid neighbor conductance boundaryConductance)
    (i j : Fin n) : 0 ≤ depthWeight grid neighbor conductance i j := by
  refine Finset.sum_nonneg fun d _ => ?_
  split_ifs with named
  · have spacing := valid.spacing_pos d.1
    have inverse_pos : 0 < grid.inverseSpacingSquared d.1 := by
      unfold Grid.inverseSpacingSquared
      positivity
    exact mul_nonneg (valid.conductance_nonneg i d j named) inverse_pos.le
  · exact le_rfl

/-- **The active sites as a pressure grid**, from inputs that meet the operator's conditions. -/
noncomputable def depthGrid (valid : IsDepthInput grid neighbor conductance boundaryConductance) :
    PressureGrid (Fin n) where
  w := depthWeight grid neighbor conductance
  w_symm := depthWeight_symm valid
  w_nonneg := depthWeight_nonneg valid

variable (valid : IsDepthInput grid neighbor conductance boundaryConductance)

/-- **What a direction adds**, over `ℝ`: nothing where the slot names no neighbor, and the
conductance over the square of the spacing times the difference where it names one. -/
private theorem depthStep_eq (input : Fin n → ℝ) (i : Fin n) (value : ℝ) (d : Direction) :
    depthStep grid input neighbor conductance i value d =
      value + ∑ j, (if neighbor i d = some j then
        conductance i d * grid.inverseSpacingSquared d.1 else 0) * (input i - input j) := by
  unfold depthStep
  cases neighbor i d with
  | none => simp
  | some k =>
    simp only [Option.some.injEq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]

include valid in
/-- **The specification is the outflow plus the boundary term.** Over `ℝ`, at every active site,
the depth-averaged operator the kernels are tested against is the outflow of the pressure grid
of the active sites, plus the boundary conductance times the site's value. -/
theorem depthOperator_eq_outflow (input : Fin n → ℝ) (i : Fin n) :
    depthOperator grid input neighbor conductance boundaryConductance i =
      (depthGrid valid).outflow input i + boundaryConductance i * input i := by
  have outflow : (depthGrid valid).outflow input i =
      ∑ d : Direction, ∑ j, (if neighbor i d = some j then
        conductance i d * grid.inverseSpacingSquared d.1 else 0) * (input i - input j) := by
    unfold PressureGrid.outflow
    simp only [depthGrid, depthWeight, Finset.sum_mul]
    exact Finset.sum_comm
  rw [outflow]
  simp only [depthOperator, directions, List.foldl_cons, List.foldl_nil, depthStep_eq,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  ring

include valid in
/-- **The specification is the stencil.** Over `ℝ` the depth-averaged operator is the stencil
`L + diag(b)` of the pressure grid of the active sites, with the boundary conductances on the
diagonal. -/
theorem depthOperator_eq_stencil (input : Fin n → ℝ) (i : Fin n) :
    depthOperator grid input neighbor conductance boundaryConductance i =
      ((depthGrid valid).stencil boundaryConductance *ᵥ input) i := by
  rw [depthOperator_eq_outflow valid, PressureGrid.stencil, add_mulVec, Pi.add_apply,
    PressureGrid.laplacian_mulVec, mulVec_diagonal]

/-- **The stencil of the specification is symmetric.** -/
theorem transpose_depthGrid_stencil :
    ((depthGrid valid).stencil boundaryConductance)ᵀ =
      (depthGrid valid).stencil boundaryConductance := by
  rw [PressureGrid.stencil, transpose_add, PressureGrid.transpose_laplacian, diagonal_transpose]

/-- **The stencil of the specification is positive definite**, where every active site is
joined, through faces that conduct, to one with a boundary conductance. -/
theorem posDef_depthGrid_stencil
    (reaches : ∀ i, ∃ k, Relation.ReflTransGen (fun a b => 0 < (depthGrid valid).w a b) i k ∧
      0 < boundaryConductance k) :
    ((depthGrid valid).stencil boundaryConductance).PosDef :=
  PressureGrid.posDef_stencil_of_reaches valid.boundary_nonneg reaches

include valid in
/-- **The depth-averaged system has exactly one solution** for every right side, where every
active site is joined, through faces that conduct, to one with a boundary conductance. -/
theorem existsUnique_depthOperator_eq
    (reaches : ∀ i, ∃ k, Relation.ReflTransGen (fun a b => 0 < (depthGrid valid).w a b) i k ∧
      0 < boundaryConductance k)
    (b : Fin n → ℝ) :
    ∃! p : Fin n → ℝ,
      ∀ i, depthOperator grid p neighbor conductance boundaryConductance i = b i := by
  have unit := (posDef_depthGrid_stencil valid reaches).isUnit
  have applied : ∀ p : Fin n → ℝ,
      (∀ i, depthOperator grid p neighbor conductance boundaryConductance i = b i) ↔
        (depthGrid valid).stencil boundaryConductance *ᵥ p = b := by
    intro p
    simp only [depthOperator_eq_stencil valid, funext_iff]
  obtain ⟨p, solves⟩ := mulVec_surjective_iff_isUnit.mpr unit b
  refine ⟨p, (applied p).mpr solves, fun q solves_q => ?_⟩
  exact mulVec_injective_iff_isUnit.mpr unit (((applied q).mp solves_q).trans solves.symm)

include valid in
/-- **The depth-averaged system has a solution** for every right side orthogonal to each vector
the operator annihilates. -/
theorem exists_depthOperator_eq (b : Fin n → ℝ)
    (orthogonal : ∀ w : Fin n → ℝ,
      (∀ i, depthOperator grid w neighbor conductance boundaryConductance i = 0) → b ⬝ᵥ w = 0) :
    ∃ p : Fin n → ℝ,
      ∀ i, depthOperator grid p neighbor conductance boundaryConductance i = b i := by
  obtain ⟨p, solves⟩ := exists_transpose_mulVec_eq ((depthGrid valid).stencil boundaryConductance)
    b fun w annihilated => orthogonal w fun i => by
      rw [depthOperator_eq_stencil valid, annihilated]
      rfl
  rw [transpose_depthGrid_stencil] at solves
  exact ⟨p, fun i => by rw [depthOperator_eq_stencil valid, solves]⟩

end Flow.Kernels

end MicroSimulator

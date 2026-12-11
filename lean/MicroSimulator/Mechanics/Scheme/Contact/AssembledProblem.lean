module

public import MicroSimulator.Mechanics.Scheme.Contact.Rows /- ContactRow, ContactBody -/
public import Mathlib.Analysis.SpecialFunctions.Exp /- Real.continuous_exp -/

/-!
# The contact problem the engine assembles

`Rows` states the rows and the bodies the contact step builds and the gap its solve computes, and
`Complementarity` states a contact problem and proves that it has a solution, that with springs
it has exactly one, and that its solutions minimize a convex energy. This module builds the
`ContactProblem` of a set of rows and bodies, so that those theorems are about the solve.

## The problem

For rows `rows`, bodies `bodies`, a load response `f`, and a substep of length `dt`, the problem
has

* the *separation* `A_jk = Σ_b (⟪J_jb, moved_b J_kb⟫ + ⟪T_jb, turned_b T_kb⟫)`, scatter, mobility,
  and gather, for the force `J_jb` and the torque `T_jb` of row `j` on cell `b`. It is the matrix
  of `separationRate`;
* the levers `Λ_bj`, the lever of row `j` on cell `b`;
* the elongation rate `ρ_b = max(nominal_b, 0)`. The solve applies the load response only to a
  cell whose nominal rate is positive, and a cell whose rate is not positive changes its length
  at that rate whatever its load, which is a constant of the gap;
* the rate of yield `e_b` and the load held, those of the body;
* the gap as the substep begins,

    `φ_j = offset_j + dt drift_j - dt Σ_b Λ_bj min(nominal_b, 0)`,

  the offset of the row, the motion its cells have without contact, and the lengths of the cells
  that shrink;
* the compliance and the bounds of each row.

The module proves that the gap of this problem is the gap the solve computes, `contactRowGap`
under the responses `contactRespondBody` of the cells, for every vector of multipliers. A growth
factor that agrees with `f` only on loads that are not negative gives the same gap within the
bounds, where no load is negative.

## What the rows and bodies must satisfy

`IsContactSystem` collects the hypotheses. The engine's validation, `validate_contact_system`,
checks that the substep has a length, that every row is valid, and that the mobilities of every
body are valid. Two hypotheses it does not check.

* *The axis of a body is no longer than a unit vector.* The separation is positive semidefinite
  only then. The validation asks only that the axis is finite.
* *The rate of yield of a body is not negative.* A body handed to the solve has no yield, and
  the step builds a rate of yield that is not negative from a compliance and a length at rest
  that are not: `stepBodies_elastic_nonneg`.

## Existence and uniqueness

Where the load response is continuous and every row has a positive compliance, the problem has
exactly one solution. The three responses of `LoadResponse` are continuous, and every row the
step builds is a spring: `stepMakeRow_compliance_pos` for a contact,
`stepLinkRows_contactLink_compliance_pos` for a link, and `stepAppend_compliance` for an appended
row.

The engine computes the response of a cell in `contact_respond_body` and the gap of a row in
`contact_row_gap`, in `cpp/cpu/kernels/contact_solve.hpp`, `cpp/cuda/kernels/contact_solve.cuh`,
and `cpp/metal/kernels/contact_solve.metal`, and states what a system must satisfy in
`validate_contact_system`, in `cpp/core/contact_dynamics.cpp`.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

open Numerics

/-! ## The load responses are continuous -/

namespace LoadResponse

/-- No response is continuous. -/
theorem continuous_none : Continuous LoadResponse.none :=
  continuous_const

/-- The linear response is continuous. -/
theorem continuous_linear {F_free F_stall : ℝ} (free_lt_stall : F_free < F_stall) :
    Continuous (linear F_free F_stall free_lt_stall) :=
  continuous_const.max
    (continuous_const.min ((continuous_const.sub continuous_id).div_const _))

/-- The exponential response is continuous. -/
theorem continuous_exponential {s : ℝ} (s_nonneg : 0 ≤ s) :
    Continuous (exponential s s_nonneg) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id).neg

end LoadResponse

/-! ## The rows and bodies of the step -/

section Step

variable {κ : Type*}

/-- **The rows of a link group are springs.** -/
theorem stepLinkRows_contactLink_compliance_pos {group : LinkGroup} {point : ℝ³} {slot : κ}
    {pole : ℝ} {cells : κ → StepCell} {axis : Fin 3} :
    0 < (stepLinkRows (contactLink group point slot pole) cells axis).compliance :=
  one_div_pos.mpr group.stiffness_pos

/-- **Appending keeps the compliance of a row.** -/
theorem stepAppend_compliance {row : ContactRow κ} {response : κ → ContactResponse} {dt : ℝ} :
    (stepAppend row response dt).compliance = row.compliance :=
  rfl

variable {cell : StepCell} {growthRate restLength compression axialCompliance dt : ℝ}
  {driftLinear driftAngular : ℝ³} {fluid : FluidDrag} {fixed : Bool}

/-- **The axis of a body is that of its cell.** -/
theorem stepBodies_axis :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid fixed).axis = cell.p := by
  cases fixed <;> rfl

/-- **The rate of yield the step builds is not negative**, where the compliance of a cell's
length and its length at rest are not. -/
theorem stepBodies_elastic_nonneg (compliance_nonneg : 0 ≤ axialCompliance)
    (rest_nonneg : 0 ≤ cell.l + compression) :
    0 ≤ (stepBodies cell growthRate restLength compression driftLinear driftAngular
      axialCompliance dt fluid fixed).elastic := by
  have elastic : (stepBodies cell growthRate restLength compression driftLinear driftAngular
      axialCompliance dt fluid fixed).elastic =
      if 0 < dt then axialCompliance * (cell.l + compression) / dt else 0 := by
    cases fixed <;> rfl
  rw [elastic]
  split_ifs with dt_pos
  · exact div_nonneg (mul_nonneg compliance_nonneg rest_nonneg) dt_pos.le
  · exact le_rfl

variable {body : ContactBody} {surfaceFriction pressed totalLength radius : ℝ}

/-- **Surfaces leave the axis of a body as it is.** -/
theorem stepSurface_axis :
    (stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
      fixed).axis = body.axis := by
  unfold stepSurface
  split_ifs <;> rfl

/-- **Surfaces leave the rate of yield of a body as it is.** -/
theorem stepSurface_elastic :
    (stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
      fixed).elastic = body.elastic := by
  unfold stepSurface
  split_ifs <;> rfl

end Step

/-! ## The levers and the response of a cell -/

section Levers

variable {ι κ : Type*} [DecidableEq κ] {row : ContactRow κ}

/-- The lever of a valid row on a cell is not negative. -/
theorem ContactRow.IsValid.leverOn_nonneg (valid : row.IsValid) (b : κ) : 0 ≤ row.leverOn b := by
  have first := valid.firstLever_nonneg
  have second := valid.secondLever_nonneg
  unfold ContactRow.leverOn
  split_ifs <;> linarith

/-- **A row with a lever only pushes**: a valid row that loads a cell has a lower bound that is
not negative. -/
theorem ContactRow.IsValid.lower_nonneg_of_leverOn_ne_zero (valid : row.IsValid) {b : κ}
    (lever : row.leverOn b ≠ 0) : 0 ≤ row.lower := by
  rcases valid.pushes with lower_zero | ⟨first_zero, second_zero⟩
  · exact lower_zero.ge
  · have lever_zero : row.leverOn b = 0 := by
      unfold ContactRow.leverOn
      rw [first_zero, second_zero, ite_self, ite_self, add_zero]
    exact absurd lever_zero lever

variable [Fintype ι] {rows : ι → ContactRow κ} {body : ContactBody} {g : ι → ℝ} {b : κ}

/-- **The rate at which a cell's length changes**, with the two branches of the kernel as one
expression: the load response on the part of the nominal rate that is positive, the part that is
not, and the yield. -/
theorem lengthRate_contactRespondBody (factor : ℝ → ℝ) :
    (contactRespondBody rows body factor g b).lengthRate =
      max body.nominal 0 * factor (contactLoad rows g b) + min body.nominal 0
        - body.elastic * (contactLoad rows g b - body.held) := by
  change (if 0 < body.nominal then body.nominal * factor (contactLoad rows g b)
    else body.nominal) - body.elastic * (contactLoad rows g b - body.held) = _
  split_ifs with elongates
  · rw [max_eq_left elongates.le, min_eq_right elongates.le, add_zero]
  · rw [max_eq_right (not_lt.mp elongates), min_eq_left (not_lt.mp elongates), zero_mul, zero_add]

end Levers

/-! ## The separation as a matrix -/

namespace ContactBody

variable {ι : Type*} [Fintype ι] (body : ContactBody)

/-- The power of a force against the velocity a sum of forces gives. -/
private theorem inner_moved_sum (F' : ℝ³) (g : ι → ℝ) (F : ι → ℝ³) :
    ⟪F', body.moved (∑ k, g k • F k)⟫ = ∑ k, ⟪F', body.moved (F k)⟫ * g k := by
  have across : ⟪F', ∑ k, g k • F k⟫ = ∑ k, g k * ⟪F', F k⟫ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
  have along : ⟪body.axis, ∑ k, g k • F k⟫ = ∑ k, g k * ⟪body.axis, F k⟫ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
  rw [body.inner_moved, across, along]
  simp only [body.inner_moved, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The power of a torque against the angular velocity a sum of torques gives. -/
private theorem inner_turned_sum (T' : ℝ³) (g : ι → ℝ) (T : ι → ℝ³) :
    ⟪T', body.turned (∑ k, g k • T k)⟫ = ∑ k, ⟪T', body.turned (T k)⟫ * g k := by
  have across : ⟪T', ∑ k, g k • T k⟫ = ∑ k, g k * ⟪T', T k⟫ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
  have along : ⟪body.axis, ∑ k, g k • T k⟫ = ∑ k, g k * ⟪body.axis, T k⟫ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
  rw [body.inner_turned, across, along]
  simp only [body.inner_turned, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end ContactBody

section Separation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (rows : ι → ContactRow κ) (bodies : κ → ContactBody)

/-- **The separation as a matrix**, `A_jk`: the rate at which row `j` opens under the motion a
unit multiplier on row `k` gives the cells. -/
noncomputable def separationMatrix : Matrix ι ι ℝ :=
  Matrix.of fun j k =>
    ∑ b, (⟪(rows j).linearOn b, (bodies b).moved ((rows k).linearOn b)⟫
      + ⟪(rows j).angularOn b, (bodies b).turned ((rows k).angularOn b)⟫)

/-- **The matrix of the separation applies it**: `A g` is `separationRate`. -/
theorem separationMatrix_mulVec (g : ι → ℝ) :
    separationMatrix rows bodies *ᵥ g = separationRate rows bodies g := by
  funext j
  change ∑ k, (∑ b, (⟪(rows j).linearOn b, (bodies b).moved ((rows k).linearOn b)⟫
      + ⟪(rows j).angularOn b, (bodies b).turned ((rows k).angularOn b)⟫)) * g k =
    ∑ b, (⟪(rows j).linearOn b, (bodies b).moved (∑ k, g k • (rows k).linearOn b)⟫
      + ⟪(rows j).angularOn b, (bodies b).turned (∑ k, g k • (rows k).angularOn b)⟫)
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ContactBody.inner_moved_sum, ContactBody.inner_turned_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => add_mul _ _ _

omit [Fintype ι] in
/-- **The separation is symmetric**, whatever the mobilities are. -/
theorem transpose_separationMatrix :
    (separationMatrix rows bodies)ᵀ = separationMatrix rows bodies := by
  ext j k
  change ∑ b, (⟪(rows k).linearOn b, (bodies b).moved ((rows j).linearOn b)⟫
      + ⟪(rows k).angularOn b, (bodies b).turned ((rows j).angularOn b)⟫) =
    ∑ b, (⟪(rows j).linearOn b, (bodies b).moved ((rows k).linearOn b)⟫
      + ⟪(rows j).angularOn b, (bodies b).turned ((rows k).angularOn b)⟫)
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(bodies b).inner_moved_comm, (bodies b).inner_turned_comm]

omit [Fintype ι] in
/-- **The separation is positive semidefinite**, where the mobilities of every cell are valid and
its axis is no longer than a unit vector. -/
theorem posSemidef_separationMatrix [Finite ι] (valid : ∀ b, (bodies b).IsValid)
    (norm_axis : ∀ b, ‖(bodies b).axis‖ ≤ 1) : (separationMatrix rows bodies).PosSemidef := by
  have := Fintype.ofFinite ι
  have hermitian : (separationMatrix rows bodies).IsHermitian :=
    (conjTranspose_eq_transpose_of_trivial _).trans (transpose_separationMatrix rows bodies)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hermitian fun x => ?_
  rw [star_trivial, separationMatrix_mulVec]
  exact sum_mul_separationRate_self_nonneg rows bodies valid norm_axis x

end Separation

/-! ## The problem -/

section Problem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **What the rows and bodies of a solve must satisfy** to give a contact problem. The first
three conditions are those of `validate_contact_system`, in `cpp/core/contact_dynamics.cpp`. The
last two it does not check. -/
structure IsContactSystem (rows : ι → ContactRow κ) (bodies : κ → ContactBody) (dt : ℝ) :
    Prop where
  /-- the substep has a length -/
  dt_pos : 0 < dt
  /-- every row passes the validation -/
  rows_valid : ∀ j, (rows j).IsValid
  /-- the mobilities of every body pass the validation -/
  bodies_valid : ∀ b, (bodies b).IsValid
  /-- the axis of every body is no longer than a unit vector, which the validation does not
  check -/
  norm_axis : ∀ b, ‖(bodies b).axis‖ ≤ 1
  /-- the length of a body yields to its load as a spring's does, which the validation does not
  check -/
  elastic_nonneg : ∀ b, 0 ≤ (bodies b).elastic

variable {rows : ι → ContactRow κ} {bodies : κ → ContactBody} {dt : ℝ}

/-- **The contact problem of the rows and bodies of a solve**, for the load response `f` and a
substep of length `dt`. Its gap is the one the engine computes with `contact_respond_body` and
`contact_row_gap`, in `cpp/cpu/kernels/contact_solve.hpp`, `cpp/cuda/kernels/contact_solve.cuh`,
and `cpp/metal/kernels/contact_solve.metal`. -/
noncomputable def assembledProblem (rows : ι → ContactRow κ) (bodies : κ → ContactBody)
    (f : LoadResponse) (dt : ℝ) (system : IsContactSystem rows bodies dt) :
    ContactProblem ι κ where
  h := dt
  φ j := (rows j).offset + dt * driftRate bodies (rows j)
    - dt * ∑ b, (rows j).leverOn b * min (bodies b).nominal 0
  A := separationMatrix rows bodies
  Λ := Matrix.of fun b j => (rows j).leverOn b
  ρ b := max (bodies b).nominal 0
  f _ := f
  elastic b := (bodies b).elastic
  held b := (bodies b).held
  c j := (rows j).compliance
  lower j := (rows j).lower
  upper j := (rows j).upper
  h_pos := system.dt_pos
  posSemidef_A := posSemidef_separationMatrix rows bodies system.bodies_valid system.norm_axis
  Λ_nonneg b j := (system.rows_valid j).leverOn_nonneg b
  ρ_nonneg _ := le_max_right _ _
  elastic_nonneg := system.elastic_nonneg
  c_nonneg j := (system.rows_valid j).compliance_nonneg
  within_bounds := exists_within_bounds_of_isValid system.rows_valid
  pushes _ j lever := (system.rows_valid j).lower_nonneg_of_leverOn_ne_zero lever

variable {f : LoadResponse} {system : IsContactSystem rows bodies dt}

/-- **The load of the problem is the load the solve scatters.** -/
theorem load_assembledProblem (g : ι → ℝ) :
    (assembledProblem rows bodies f dt system).load g = contactLoad rows g := by
  funext b
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The gap of the problem is the gap the engine computes**: `contactRowGap` under the
responses of the cells to the multipliers. -/
theorem gap_assembledProblem (g : ι → ℝ) (j : ι) :
    (assembledProblem rows bodies f dt system).gap g j =
      contactRowGap (rows j) (fun b => contactRespondBody rows (bodies b) f g b) (g j) dt := by
  have separation : ((assembledProblem rows bodies f dt system).A *ᵥ g) j =
      separationRate rows bodies g j :=
    congrFun (separationMatrix_mulVec rows bodies g) j
  have growth : ((assembledProblem rows bodies f dt system).Λᵀ *ᵥ
      (assembledProblem rows bodies f dt system).elongation g) j =
      ∑ b, (rows j).leverOn b * (max (bodies b).nominal 0 * f (contactLoad rows g b)) := by
    rw [← load_assembledProblem (f := f) (system := system)]
    rfl
  have yielding : ((assembledProblem rows bodies f dt system).Λᵀ *ᵥ
      (assembledProblem rows bodies f dt system).yieldRate g) j =
      ∑ b, (rows j).leverOn b
        * ((bodies b).elastic * (contactLoad rows g b - (bodies b).held)) := by
    rw [← load_assembledProblem (f := f) (system := system)]
    rfl
  have lengths :
      ∑ b, (rows j).leverOn b * (contactRespondBody rows (bodies b) f g b).lengthRate =
        ∑ b, (rows j).leverOn b * (max (bodies b).nominal 0 * f (contactLoad rows g b))
          + ∑ b, (rows j).leverOn b * min (bodies b).nominal 0
          - ∑ b, (rows j).leverOn b
            * ((bodies b).elastic * (contactLoad rows g b - (bodies b).held)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lengthRate_contactRespondBody]
    ring
  unfold ContactProblem.gap
  rw [separation, growth, yielding, contactRowGap_eq, lengths]
  change (rows j).offset + dt * driftRate bodies (rows j)
      - dt * ∑ b, (rows j).leverOn b * min (bodies b).nominal 0
      + dt * separationRate rows bodies g j
      - dt * ∑ b, (rows j).leverOn b * (max (bodies b).nominal 0 * f (contactLoad rows g b))
      + dt * ∑ b, (rows j).leverOn b
        * ((bodies b).elastic * (contactLoad rows g b - (bodies b).held))
      + (rows j).compliance * g j = _
  ring

/-- **Within the bounds no cell is pulled**: the load the solve scatters is not negative. -/
theorem contactLoad_nonneg {g : ι → ℝ}
    (within : g ∈ (assembledProblem rows bodies f dt system).feasible) (b : κ) :
    0 ≤ contactLoad rows g b := by
  have load_nonneg := ContactProblem.load_nonneg within b
  rwa [load_assembledProblem] at load_nonneg

/-- **A growth factor need agree with the load response only on loads that are not negative.**
Within the bounds, the gap of the problem is the gap the engine computes with any such factor. -/
theorem gap_assembledProblem_of_eqOn {factor : ℝ → ℝ} (agrees : Set.EqOn factor f (Set.Ici 0))
    {g : ι → ℝ} (within : g ∈ (assembledProblem rows bodies f dt system).feasible) (j : ι) :
    (assembledProblem rows bodies f dt system).gap g j =
      contactRowGap (rows j) (fun b => contactRespondBody rows (bodies b) factor g b) (g j)
        dt := by
  have same : (fun b => contactRespondBody rows (bodies b) factor g b) =
      fun b => contactRespondBody rows (bodies b) f g b := by
    funext b
    unfold contactRespondBody
    rw [agrees (contactLoad_nonneg within b)]
  rw [same, gap_assembledProblem]

/-- **The engine's problem has a solution**, where the load response is continuous and every row
is a spring. -/
theorem exists_isSolution_assembledProblem (continuous : ContinuousOn f (Set.Ici 0))
    (springs : ∀ j, 0 < (rows j).compliance) :
    ∃ g, (assembledProblem rows bodies f dt system).IsSolution g :=
  ContactProblem.exists_isSolution (fun _ => continuous) springs

/-- **The engine's problem has exactly one solution**, where the load response is continuous and
every row is a spring. -/
theorem existsUnique_isSolution_assembledProblem (continuous : ContinuousOn f (Set.Ici 0))
    (springs : ∀ j, 0 < (rows j).compliance) :
    ∃! g, (assembledProblem rows bodies f dt system).IsSolution g :=
  ContactProblem.existsUnique_isSolution (fun _ => continuous) springs

end Problem

end MicroSimulator

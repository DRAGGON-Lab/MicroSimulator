import MicroSimulator.Mechanics.Scheme.Contact.AssembledProblem

/-!
# The contact problem the engine assembles

The contact problem of the rows and bodies of a solve, used from outside the library.
-/

open MicroSimulator Numerics Matrix
open scoped RealInnerProductSpace

/-- No response is continuous. -/
example : Continuous LoadResponse.none :=
  LoadResponse.continuous_none

/-- The linear response is continuous. -/
example (free stall : ℝ) (free_lt_stall : free < stall) :
    Continuous (LoadResponse.linear free stall free_lt_stall) :=
  LoadResponse.continuous_linear free_lt_stall

/-- The exponential response is continuous. -/
example (s : ℝ) (s_nonneg : 0 ≤ s) : Continuous (LoadResponse.exponential s s_nonneg) :=
  LoadResponse.continuous_exponential s_nonneg

/-- The rows of a link group are springs. -/
example {κ : Type*} (group : LinkGroup) (point : ℝ³) (slot : κ) (pole : ℝ)
    (cells : κ → StepCell) (axis : Fin 3) :
    0 < (stepLinkRows (contactLink group point slot pole) cells axis).compliance :=
  stepLinkRows_contactLink_compliance_pos

/-- Appending keeps the compliance of a row. -/
example {κ : Type*} (row : ContactRow κ) (response : κ → ContactResponse) (dt : ℝ) :
    (stepAppend row response dt).compliance = row.compliance :=
  stepAppend_compliance

/-- The axis of a body is that of its cell. -/
example (cell : StepCell) (growthRate restLength compression : ℝ) (driftLinear driftAngular : ℝ³)
    (axialCompliance dt : ℝ) (fluid : FluidDrag) (fixed : Bool) :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid fixed).axis = cell.p :=
  stepBodies_axis

/-- The rate of yield the step builds is not negative. -/
example (cell : StepCell) (growthRate restLength compression : ℝ) (driftLinear driftAngular : ℝ³)
    (axialCompliance dt : ℝ) (fluid : FluidDrag) (fixed : Bool)
    (compliance_nonneg : 0 ≤ axialCompliance) (rest_nonneg : 0 ≤ cell.l + compression) :
    0 ≤ (stepBodies cell growthRate restLength compression driftLinear driftAngular
      axialCompliance dt fluid fixed).elastic :=
  stepBodies_elastic_nonneg compliance_nonneg rest_nonneg

/-- Surfaces leave the axis and the rate of yield of a body as they are. -/
example (body : ContactBody) (fluid : FluidDrag) (surfaceFriction pressed totalLength radius : ℝ)
    (driftLinear driftAngular : ℝ³) (fixed : Bool) :
    (stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
        fixed).axis = body.axis ∧
      (stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
        fixed).elastic = body.elastic :=
  ⟨stepSurface_axis, stepSurface_elastic⟩

/-- The lever of a valid row on a cell is not negative. -/
example {κ : Type*} [DecidableEq κ] (row : ContactRow κ) (valid : row.IsValid) (b : κ) :
    0 ≤ row.leverOn b :=
  valid.leverOn_nonneg b

/-- A valid row that loads a cell only pushes. -/
example {κ : Type*} [DecidableEq κ] (row : ContactRow κ) (valid : row.IsValid) (b : κ)
    (lever : row.leverOn b ≠ 0) : 0 ≤ row.lower :=
  valid.lower_nonneg_of_leverOn_ne_zero lever

/-- The rate at which a cell's length changes, as one expression. -/
example {ι κ : Type*} [Fintype ι] [DecidableEq κ] (rows : ι → ContactRow κ) (body : ContactBody)
    (factor : ℝ → ℝ) (g : ι → ℝ) (b : κ) :
    (contactRespondBody rows body factor g b).lengthRate =
      max body.nominal 0 * factor (contactLoad rows g b) + min body.nominal 0
        - body.elastic * (contactLoad rows g b - body.held) :=
  lengthRate_contactRespondBody factor

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (rows : ι → ContactRow κ)
  (bodies : κ → ContactBody) (f : LoadResponse) (dt : ℝ)

/-- The matrix of the separation applies it. -/
example (g : ι → ℝ) : separationMatrix rows bodies *ᵥ g = separationRate rows bodies g :=
  separationMatrix_mulVec rows bodies g

/-- The separation is symmetric. -/
example : (separationMatrix rows bodies)ᵀ = separationMatrix rows bodies :=
  transpose_separationMatrix rows bodies

/-- The separation is positive semidefinite. -/
example (valid : ∀ b, (bodies b).IsValid) (norm_axis : ∀ b, ‖(bodies b).axis‖ ≤ 1) :
    (separationMatrix rows bodies).PosSemidef :=
  posSemidef_separationMatrix rows bodies valid norm_axis

variable (system : IsContactSystem rows bodies dt)

/-- The load of the problem is the load the solve scatters. -/
example (g : ι → ℝ) : (assembledProblem rows bodies f dt system).load g = contactLoad rows g :=
  load_assembledProblem g

/-- The gap of the problem is the gap the engine computes. -/
example (g : ι → ℝ) (j : ι) :
    (assembledProblem rows bodies f dt system).gap g j =
      contactRowGap (rows j) (fun b => contactRespondBody rows (bodies b) f g b) (g j) dt :=
  gap_assembledProblem g j

/-- Within the bounds no cell is pulled. -/
example (g : ι → ℝ) (within : g ∈ (assembledProblem rows bodies f dt system).feasible) (b : κ) :
    0 ≤ contactLoad rows g b :=
  contactLoad_nonneg within b

/-- A growth factor need agree with the load response only on loads that are not negative. -/
example (factor : ℝ → ℝ) (agrees : Set.EqOn factor f (Set.Ici 0)) (g : ι → ℝ)
    (within : g ∈ (assembledProblem rows bodies f dt system).feasible) (j : ι) :
    (assembledProblem rows bodies f dt system).gap g j =
      contactRowGap (rows j) (fun b => contactRespondBody rows (bodies b) factor g b) (g j) dt :=
  gap_assembledProblem_of_eqOn agrees within j

/-- The engine's problem has a solution. -/
example (continuous : ContinuousOn f (Set.Ici 0)) (springs : ∀ j, 0 < (rows j).compliance) :
    ∃ g, (assembledProblem rows bodies f dt system).IsSolution g :=
  exists_isSolution_assembledProblem continuous springs

/-- The engine's problem has exactly one solution. -/
example (continuous : ContinuousOn f (Set.Ici 0)) (springs : ∀ j, 0 < (rows j).compliance) :
    ∃! g, (assembledProblem rows bodies f dt system).IsSolution g :=
  existsUnique_isSolution_assembledProblem continuous springs

/-- With the linear response, the problem of rows that are springs has exactly one solution. -/
example (free stall : ℝ) (free_lt_stall : free < stall)
    (springs : ∀ j, 0 < (rows j).compliance) :
    ∃! g, (assembledProblem rows bodies (LoadResponse.linear free stall free_lt_stall) dt
      system).IsSolution g :=
  existsUnique_isSolution_assembledProblem
    (LoadResponse.continuous_linear free_lt_stall).continuousOn springs

/-- The solve's residual of every row is zero exactly at the solution of the engine's problem. -/
example (g : ι → ℝ) (within : g ∈ (assembledProblem rows bodies f dt system).feasible) :
    (assembledProblem rows bodies f dt system).IsSolution g ↔
      ∀ j, contactRowResidual (g j)
        (contactRowGap (rows j) (fun b => contactRespondBody rows (bodies b) f g b) (g j) dt)
        (rows j).lower (rows j).upper = 0 := by
  simp only [← gap_assembledProblem (f := f) (system := system)]
  exact ContactProblem.isSolution_iff_residual_eq_zero within

end

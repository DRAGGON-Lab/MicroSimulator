import MicroSimulator.Mechanics.Scheme.GrowthUnderLoad

/-!
# Growth under load

The growth factor of the contact solve as a load response, and the length, the length at rest,
and the compression an accepted substep writes back, used from outside the library.
-/

open MicroSimulator Numerics Matrix
open scoped RealInnerProductSpace

/-- The factor is not negative, under every law and at every load. -/
example (law : GrowthLoadLaw) (sensitivity freeLoad stallLoad load : ℝ) :
    0 ≤ contactGrowthFactor law sensitivity freeLoad stallLoad load :=
  contactGrowthFactor_nonneg

/-- The factor is at most one, under every law and at every load. -/
example (law : GrowthLoadLaw) (sensitivity freeLoad stallLoad load : ℝ)
    (sensitivity_nonneg : 0 ≤ sensitivity) :
    contactGrowthFactor law sensitivity freeLoad stallLoad load ≤ 1 :=
  contactGrowthFactor_le_one sensitivity_nonneg

/-- The factor never increases with the load. -/
example (law : GrowthLoadLaw) (sensitivity freeLoad stallLoad : ℝ)
    (sensitivity_nonneg : 0 ≤ sensitivity) (free_lt_stall : freeLoad < stallLoad) :
    Antitone (contactGrowthFactor law sensitivity freeLoad stallLoad) :=
  antitone_contactGrowthFactor sensitivity_nonneg free_lt_stall

/-- The factor is one at zero load and at every tensile load. -/
example (law : GrowthLoadLaw) (sensitivity freeLoad stallLoad load : ℝ)
    (free_nonneg : 0 ≤ freeLoad) (free_lt_stall : freeLoad < stallLoad) (load_nonpos : load ≤ 0) :
    contactGrowthFactor law sensitivity freeLoad stallLoad load = 1 :=
  contactGrowthFactor_of_nonpos free_nonneg free_lt_stall load_nonpos

/-- The factor is continuous in the load. -/
example (law : GrowthLoadLaw) (sensitivity freeLoad stallLoad : ℝ) :
    Continuous (contactGrowthFactor law sensitivity freeLoad stallLoad) :=
  continuous_contactGrowthFactor

/-- Each law of the kernel is a load response whose function is the kernel's factor. -/
example (law : GrowthLoadLaw) (sensitivity freeLoad stallLoad load : ℝ)
    (sensitivity_nonneg : 0 ≤ sensitivity) (free_lt_stall : freeLoad < stallLoad) :
    contactGrowthResponse law sensitivity freeLoad stallLoad sensitivity_nonneg free_lt_stall load
      = contactGrowthFactor law sensitivity freeLoad stallLoad load :=
  rfl

/-- The linear law of the kernel is the linear response. -/
example (sensitivity freeLoad stallLoad load : ℝ) (free_lt_stall : freeLoad < stallLoad) :
    contactGrowthFactor .linear sensitivity freeLoad stallLoad load =
      LoadResponse.linear freeLoad stallLoad free_lt_stall load :=
  contactGrowthFactor_linear_eq free_lt_stall

/-- Under the linear law elongation stops exactly at and beyond the stall load. -/
example (sensitivity freeLoad stallLoad load : ℝ) (free_lt_stall : freeLoad < stallLoad) :
    contactGrowthFactor .linear sensitivity freeLoad stallLoad load = 0 ↔ stallLoad ≤ load :=
  contactGrowthFactor_linear_eq_zero_iff free_lt_stall

/-- The exponential law of the kernel is the exponential response where no load is negative. -/
example (sensitivity freeLoad stallLoad load : ℝ) (sensitivity_nonneg : 0 ≤ sensitivity)
    (load_nonneg : 0 ≤ load) :
    contactGrowthFactor .exponential sensitivity freeLoad stallLoad load =
      LoadResponse.exponential sensitivity sensitivity_nonneg load :=
  contactGrowthFactor_exponential_eq sensitivity_nonneg load_nonneg

/-- Under a tensile load the kernel's exponential law is below the exponential response. -/
example (sensitivity freeLoad stallLoad load : ℝ) (sensitivity_pos : 0 < sensitivity)
    (load_neg : load < 0) :
    contactGrowthFactor .exponential sensitivity freeLoad stallLoad load <
      LoadResponse.exponential sensitivity sensitivity_pos.le load :=
  contactGrowthFactor_exponential_lt sensitivity_pos load_neg

/-- The gap of the assembled problem is the gap the solve computes with the kernel's factor. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (rows : ι → ContactRow κ)
    (bodies : κ → ContactBody) (dt : ℝ) (system : IsContactSystem rows bodies dt)
    (law : GrowthLoadLaw) (sensitivity freeLoad stallLoad : ℝ)
    (sensitivity_nonneg : 0 ≤ sensitivity) (free_lt_stall : freeLoad < stallLoad) (g : ι → ℝ)
    (j : ι) :
    (assembledProblem rows bodies
      (contactGrowthResponse law sensitivity freeLoad stallLoad sensitivity_nonneg free_lt_stall)
      dt system).gap g j =
      contactRowGap (rows j)
        (fun b => contactRespondBody rows (bodies b)
          (contactGrowthFactor law sensitivity freeLoad stallLoad) g b) (g j) dt :=
  gap_assembledProblem_contactGrowthFactor sensitivity_nonneg free_lt_stall g j

/-- Under each law of the kernel the engine's problem has exactly one solution. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (rows : ι → ContactRow κ)
    (bodies : κ → ContactBody) (dt : ℝ) (system : IsContactSystem rows bodies dt)
    (law : GrowthLoadLaw) (sensitivity freeLoad stallLoad : ℝ)
    (sensitivity_nonneg : 0 ≤ sensitivity) (free_lt_stall : freeLoad < stallLoad)
    (springs : ∀ j, 0 < (rows j).compliance) :
    ∃! g, (assembledProblem rows bodies
      (contactGrowthResponse law sensitivity freeLoad stallLoad sensitivity_nonneg free_lt_stall)
      dt system).IsSolution g :=
  existsUnique_isSolution_contactGrowthResponse sensitivity_nonneg free_lt_stall springs

/-- The growth an accepted substep finds is the growth the solve applied. -/
example (nominal yieldRate heldLoad load : ℝ) (factor : ℝ → ℝ) :
    stepAcceptGrown (contactLengthRate nominal factor yieldRate heldLoad load) yieldRate heldLoad
        load =
      contactGrowthRate nominal factor load :=
  stepAcceptGrown_contactLengthRate

/-- The length an accepted substep writes. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) :
    (s.step axialCompliance dt nominal factor load).l =
      s.rest + dt * contactGrowthRate nominal factor load - axialCompliance * s.rest * load :=
  LoadedLength.l_step dt_pos yields

/-- The compression an accepted substep writes. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) :
    (s.step axialCompliance dt nominal factor load).compression =
      max (axialCompliance * s.rest * load) 0 :=
  LoadedLength.compression_step dt_pos yields

/-- The length at rest advances by the growth alone. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load) :
    (s.step axialCompliance dt nominal factor load).rest =
      s.rest + dt * contactGrowthRate nominal factor load :=
  LoadedLength.rest_step dt_pos yields load_nonneg

/-- Growth never reverses. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load)
    (nominal_nonneg : 0 ≤ nominal) (factor_nonneg : 0 ≤ factor load) :
    s.rest ≤ (s.step axialCompliance dt nominal factor load).rest :=
  LoadedLength.rest_le_rest_step dt_pos yields load_nonneg nominal_nonneg factor_nonneg

/-- Growth never exceeds the nominal rate. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load)
    (nominal_nonneg : 0 ≤ nominal) (factor_le_one : factor load ≤ 1) :
    (s.step axialCompliance dt nominal factor load).rest ≤ s.rest + dt * nominal :=
  LoadedLength.rest_step_le dt_pos yields load_nonneg nominal_nonneg factor_le_one

/-- A stalled cell's length at rest does not change. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load)
    (nominal_nonneg : 0 ≤ nominal) (stalled : factor load = 0) :
    (s.step axialCompliance dt nominal factor load).rest = s.rest :=
  LoadedLength.rest_step_of_stalled dt_pos yields load_nonneg nominal_nonneg stalled

/-- Under each law of the kernel the length at rest stays within the growth of a substep. -/
example (s : LoadedLength) (law : GrowthLoadLaw)
    (axialCompliance dt nominal sensitivity freeLoad stallLoad load : ℝ) (dt_pos : 0 < dt)
    (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load)
    (nominal_nonneg : 0 ≤ nominal) (sensitivity_nonneg : 0 ≤ sensitivity) :
    (s.step axialCompliance dt nominal
      (contactGrowthFactor law sensitivity freeLoad stallLoad) load).rest ∈
      Set.Icc s.rest (s.rest + dt * nominal) :=
  LoadedLength.rest_step_contactGrowthFactor_mem dt_pos yields load_nonneg nominal_nonneg
    sensitivity_nonneg

/-- Under a tensile load the length at rest the step keeps is the stretched length. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonpos : load ≤ 0) :
    (s.step axialCompliance dt nominal factor load).rest =
      s.rest + dt * contactGrowthRate nominal factor load - axialCompliance * s.rest * load :=
  LoadedLength.rest_step_of_nonpos dt_pos yields load_nonpos

/-- The length written, against the yielding length, with its remainder. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load) :
    (s.step axialCompliance dt nominal factor load).l =
      lengthUnderLoad (s.step axialCompliance dt nominal factor load).rest load
          axialCompliance⁻¹
        + dt * contactGrowthRate nominal factor load * (axialCompliance * load) :=
  LoadedLength.l_step_eq_lengthUnderLoad dt_pos yields load_nonneg

/-- A stalled cell has exactly its yielding length. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load)
    (nominal_nonneg : 0 ≤ nominal) (stalled : factor load = 0) :
    (s.step axialCompliance dt nominal factor load).l =
      lengthUnderLoad s.rest load axialCompliance⁻¹ :=
  LoadedLength.l_step_of_stalled dt_pos yields load_nonneg nominal_nonneg stalled

/-- The length written is at most the length at rest written. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) :
    (s.step axialCompliance dt nominal factor load).l ≤
      (s.step axialCompliance dt nominal factor load).rest :=
  LoadedLength.l_step_le_rest_step dt_pos yields

/-- The change of the length is the growth term less the elastic term. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ) :
    (s.step axialCompliance dt nominal factor load).l - s.l =
      dt * contactGrowthRate nominal factor load
        - dt * (s.elastic axialCompliance dt * (load - s.held axialCompliance)) :=
  LoadedLength.l_step_sub_l

/-- The elastic term is the change of the compression. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load) :
    (s.step axialCompliance dt nominal factor load).compression - s.compression =
      dt * (s.elastic axialCompliance dt * (load - s.held axialCompliance)) :=
  LoadedLength.compression_step_sub_compression dt_pos yields load_nonneg

/-- The load the new compression holds. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load)
    (yields_after : 0 < axialCompliance
      * (s.step axialCompliance dt nominal factor load).rest) :
    (s.step axialCompliance dt nominal factor load).held axialCompliance =
      load * s.rest / (s.step axialCompliance dt nominal factor load).rest :=
  LoadedLength.held_step dt_pos yields load_nonneg yields_after

/-- A cell freed of its load recovers its length at rest. -/
example (s : LoadedLength) (axialCompliance dt nominal : ℝ) (factor : ℝ → ℝ) (dt_pos : 0 < dt)
    (yields : 0 < axialCompliance * s.rest) :
    s.step axialCompliance dt nominal factor 0 =
      { l := s.rest + dt * contactGrowthRate nominal factor 0, compression := 0 } :=
  LoadedLength.step_of_load_eq_zero dt_pos yields

/-- The states that repeat. -/
example (s : LoadedLength) (axialCompliance dt nominal load : ℝ) (factor : ℝ → ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (load_nonneg : 0 ≤ load) :
    s.step axialCompliance dt nominal factor load = s ↔
      contactGrowthRate nominal factor load = 0
        ∧ s.compression = axialCompliance * s.rest * load :=
  LoadedLength.step_eq_self_iff dt_pos yields load_nonneg

/-- The length the step writes back is the length the contact problem moved. -/
example {ι κ : Type*} [Fintype ι] [DecidableEq κ] (cell : StepCell)
    (growthRate restLength compression axialCompliance dt : ℝ) (driftLinear driftAngular : ℝ³)
    (fluid : FluidDrag) (fixed : Bool) (rows : ι → ContactRow κ) (factor : ℝ → ℝ) (g : ι → ℝ)
    (b : κ) :
    ((⟨cell.l, compression⟩ : LoadedLength).step axialCompliance dt (growthRate * restLength)
      factor (contactLoad rows g b)).l =
      cell.l + (contactRespondBody rows
        (stepBodies cell growthRate restLength compression driftLinear driftAngular
          axialCompliance dt fluid fixed) factor g b).lengthRate * dt :=
  l_step_eq_add_lengthRate rows factor g b

/-- A rod at its stall load between two walls is at rest. -/
example (p : ℝ³) (compliance sensitivity freeLoad stallLoad dt : ℝ) (body : ContactBody)
    (sensitivity_nonneg : 0 ≤ sensitivity) (free_nonneg : 0 ≤ freeLoad)
    (free_lt_stall : freeLoad < stallLoad)
    (system : IsContactSystem (twoWallRows p (-(compliance * stallLoad)) compliance)
      (fun _ => body) dt)
    (no_drift : body.driftLinear = 0) (elongates : 0 ≤ body.nominal)
    (holds : body.held = stallLoad) :
    (assembledProblem (twoWallRows p (-(compliance * stallLoad)) compliance) (fun _ => body)
      (contactGrowthResponse .linear sensitivity freeLoad stallLoad sensitivity_nonneg
        free_lt_stall) dt system).IsSolution (fun _ => stallLoad) :=
  isSolution_twoWallRows sensitivity_nonneg free_nonneg free_lt_stall system no_drift elongates
    holds

/-- The stall load is the only solution for the rod between two walls. -/
example (p : ℝ³) (compliance sensitivity freeLoad stallLoad dt : ℝ) (body : ContactBody)
    (sensitivity_nonneg : 0 ≤ sensitivity) (free_nonneg : 0 ≤ freeLoad)
    (free_lt_stall : freeLoad < stallLoad)
    (system : IsContactSystem (twoWallRows p (-(compliance * stallLoad)) compliance)
      (fun _ => body) dt)
    (no_drift : body.driftLinear = 0) (elongates : 0 ≤ body.nominal)
    (holds : body.held = stallLoad) (springs : 0 < compliance) (g : Fin 2 → ℝ)
    (solution : (assembledProblem (twoWallRows p (-(compliance * stallLoad)) compliance)
      (fun _ => body)
      (contactGrowthResponse .linear sensitivity freeLoad stallLoad sensitivity_nonneg
        free_lt_stall) dt system).IsSolution g) :
    g = fun _ => stallLoad :=
  eq_of_isSolution_twoWallRows sensitivity_nonneg free_nonneg free_lt_stall system no_drift
    elongates holds springs solution

/-- The rod at rest between two walls keeps its length and its compression. -/
example (s : LoadedLength) (axialCompliance dt nominal sensitivity freeLoad stallLoad : ℝ)
    (dt_pos : 0 < dt) (yields : 0 < axialCompliance * s.rest) (free_nonneg : 0 ≤ freeLoad)
    (free_lt_stall : freeLoad < stallLoad) (nominal_nonneg : 0 ≤ nominal)
    (pressed : s.compression = axialCompliance * s.rest * stallLoad) :
    s.step axialCompliance dt nominal
      (contactGrowthFactor .linear sensitivity freeLoad stallLoad) stallLoad = s :=
  LoadedLength.step_linear_of_compression_eq dt_pos yields free_nonneg free_lt_stall
    nominal_nonneg pressed

/-- A cell at rest has its yielding length. -/
example (s : LoadedLength) (axialCompliance load : ℝ)
    (pressed : s.compression = axialCompliance * s.rest * load) :
    s.l = lengthUnderLoad s.rest load axialCompliance⁻¹ :=
  LoadedLength.l_of_compression_eq pressed

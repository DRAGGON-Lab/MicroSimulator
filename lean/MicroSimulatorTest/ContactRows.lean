import MicroSimulator.Mechanics.Scheme.Contact.Rows

/-!
# The rows of the contact step

The rows the contact step assembles and the gap it computes, used from outside the library.
-/

open MicroSimulator Numerics
open scoped RealInnerProductSpace

/-- A lever is not negative. -/
example (x p point outward : ℝ³) (l : ℝ) : 0 ≤ stepLengthLever x l p point outward :=
  stepLengthLever_nonneg

/-- A lever is at most one half. -/
example (x p point outward : ℝ³) (l : ℝ) (norm_p : ‖p‖ ≤ 1) (norm_outward : ‖outward‖ ≤ 1) :
    stepLengthLever x l p point outward ≤ 1 / 2 :=
  stepLengthLever_le_half norm_p norm_outward

/-- The compliance of a touch is positive where those of walls and of cells are. -/
example {κ : Type*} (second : Option κ) (wall contact : ℝ) (wall_pos : 0 < wall)
    (contact_pos : 0 < contact) : 0 < stepCompliance second wall contact :=
  stepCompliance_pos wall_pos contact_pos

/-- A contact has the bounds zero and infinity. -/
example {κ : Type*} (touch : ContactTouch κ) (cells : κ → StepCell) (wall contact recovery : ℝ) :
    (stepMakeRow touch cells wall contact recovery).lower = 0 ∧
      (stepMakeRow touch cells wall contact recovery).upper = ⊤ :=
  ⟨stepMakeRow_lower, stepMakeRow_upper⟩

/-- The offset of a contact is its separation, held to the recovery limit. -/
example {κ : Type*} (touch : ContactTouch κ) (cells : κ → StepCell) (wall contact recovery : ℝ) :
    (stepMakeRow touch cells wall contact recovery).offset = max touch.separation (-recovery) :=
  stepMakeRow_offset

/-- Every contact is a spring. -/
example {κ : Type*} (touch : ContactTouch κ) (cells : κ → StepCell) (wall contact recovery : ℝ)
    (wall_pos : 0 < wall) (contact_pos : 0 < contact) (recovery_pos : 0 < recovery) :
    0 < (stepMakeRow touch cells wall contact recovery).compliance :=
  stepMakeRow_compliance_pos wall_pos contact_pos recovery_pos

/-- The recovery limit leaves the force of an overlap as it is. -/
example {κ : Type*} (touch : ContactTouch κ) (cells : κ → StepCell) (wall contact recovery : ℝ)
    (recovery_pos : 0 < recovery) :
    (stepMakeRow touch cells wall contact recovery).offset
        / (stepMakeRow touch cells wall contact recovery).compliance =
      touch.separation / stepCompliance touch.second wall contact :=
  stepMakeRow_offset_div_compliance recovery_pos

/-- The rows of contacts pass the engine's validation. -/
example {κ : Type*} (touch : ContactTouch κ) (cells : κ → StepCell) (wall contact recovery : ℝ)
    (wall_nonneg : 0 ≤ wall) (contact_nonneg : 0 ≤ contact) (recovery_nonneg : 0 ≤ recovery) :
    (stepMakeRow touch cells wall contact recovery).IsValid :=
  stepMakeRow_isValid wall_nonneg contact_nonneg recovery_nonneg

/-- The bounds of a link's row are opposite. -/
example {κ : Type*} (link : ContactLink κ) (cells : κ → StepCell) (axis : Fin 3) :
    (stepLinkRows link cells axis).upper = -(stepLinkRows link cells axis).lower :=
  stepLinkRows_upper

/-- A link's row has no lever. -/
example {κ : Type*} (link : ContactLink κ) (cells : κ → StepCell) (axis : Fin 3) :
    (stepLinkRows link cells axis).firstLever = 0 ∧
      (stepLinkRows link cells axis).secondLever = 0 :=
  stepLinkRows_lever

/-- The rows of links pass the engine's validation. -/
example {κ : Type*} (link : ContactLink κ) (cells : κ → StepCell) (axis : Fin 3)
    (compliance_nonneg : 0 ≤ link.compliance) (lower_nonpos : link.lower ≤ 0) :
    (stepLinkRows link cells axis).IsValid :=
  stepLinkRows_isValid compliance_nonneg lower_nonpos

/-- The host gives a link's rows the compliance of the group. -/
example {κ : Type*} (group : LinkGroup) (point : ℝ³) (slot : κ) (pole : ℝ) :
    (contactLink group point slot pole).compliance = group.compliance :=
  contactLink_compliance

/-- The host bounds a link's rows by the capacity of the group. -/
example {κ : Type*} (group : LinkGroup) (point : ℝ³) (slot : κ) (pole : ℝ) :
    (contactLink group point slot pole).lower = -group.capacity :=
  contactLink_lower

/-- The rows of a link group pass the engine's validation. -/
example {κ : Type*} (group : LinkGroup) (point : ℝ³) (slot : κ) (pole : ℝ)
    (cells : κ → StepCell) (axis : Fin 3) :
    (stepLinkRows (contactLink group point slot pole) cells axis).IsValid :=
  stepLinkRows_contactLink_isValid

/-- Appending keeps a row valid. -/
example {κ : Type*} (row : ContactRow κ) (response : κ → ContactResponse) (dt : ℝ)
    (valid : row.IsValid) : (stepAppend row response dt).IsValid :=
  stepAppend_isValid valid

/-- An appended row predicts the gap the move left. -/
example {κ : Type*} (row : ContactRow κ) (response : κ → ContactResponse) (dt : ℝ) :
    contactRowGap (stepAppend row response dt) response 0 dt = row.offset :=
  contactRowGap_stepAppend

/-- Valid rows have a multiplier within their bounds. -/
example {ι κ : Type*} (rows : ι → ContactRow κ) (valid : ∀ j, (rows j).IsValid) :
    ∃ g : ι → ℝ, ∀ j, (rows j).lower ≤ g j ∧ g j ≤ (rows j).upper :=
  exists_within_bounds_of_isValid valid

/-- The bounds of a valid row are in order. -/
example {κ : Type*} (row : ContactRow κ) (valid : row.IsValid) : row.lower ≤ row.upper :=
  valid.lower_le_upper

/-- A cell that fluid drags has valid mobilities. -/
example (body : ContactBody) (fluid : FluidDrag) (friction totalLength radius : ℝ)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (spin_pos : 0 < fluid.spin)
    (tumble_pos : 0 < fluid.tumble) (friction_nonneg : 0 ≤ friction) :
    (stepResisted body fluid friction totalLength radius).IsValid :=
  stepResisted_isValid along_pos across_pos spin_pos tumble_pos friction_nonneg

/-- The body of every cell is valid as a substep begins. -/
example (cell : StepCell) (growthRate restLength compression : ℝ) (driftLinear driftAngular : ℝ³)
    (axialCompliance dt : ℝ) (fluid : FluidDrag) (fixed : Bool) (along_pos : 0 < fluid.along)
    (across_pos : 0 < fluid.across) (spin_pos : 0 < fluid.spin) (tumble_pos : 0 < fluid.tumble) :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid fixed).IsValid :=
  stepBodies_isValid along_pos across_pos spin_pos tumble_pos

/-- A fixed cell has no mobility. -/
example (cell : StepCell) (growthRate restLength compression : ℝ) (driftLinear driftAngular : ℝ³)
    (axialCompliance dt : ℝ) (fluid : FluidDrag) (F : ℝ³) :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid true).moved F = 0 :=
  stepBodies_fixed_moved F

/-- Surfaces leave the mobilities of a cell valid. -/
example (body : ContactBody) (fluid : FluidDrag) (surfaceFriction pressed totalLength radius : ℝ)
    (driftLinear driftAngular : ℝ³) (fixed : Bool) (valid : body.IsValid)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (spin_pos : 0 < fluid.spin)
    (tumble_pos : 0 < fluid.tumble) (totalLength_nonneg : 0 ≤ totalLength) :
    (stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
      fixed).IsValid :=
  stepSurface_isValid valid along_pos across_pos spin_pos tumble_pos totalLength_nonneg

/-- Walls press on a cell and never pull. -/
example {ι κ : Type*} [Fintype ι] [DecidableEq κ] (rows : ι → ContactRow κ)
    (valid : ∀ j, (rows j).IsValid) (b : κ) : 0 ≤ stepPressed rows b :=
  stepPressed_nonneg valid b

/-- The power of a force against the velocity another gives. -/
example (body : ContactBody) (F' F : ℝ³) :
    ⟪F', body.moved F⟫ = body.translational * ⟪F', F⟫
      + body.axialTranslational * (⟪body.axis, F'⟫ * ⟪body.axis, F⟫) :=
  body.inner_moved F' F

/-- The power of a torque against the angular velocity another gives. -/
example (body : ContactBody) (T' T : ℝ³) :
    ⟪T', body.turned T⟫ = body.transverse * ⟪T', T⟫
      + (body.axial - body.transverse) * (⟪body.axis, T'⟫ * ⟪body.axis, T⟫) :=
  body.inner_turned T' T

/-- The mobility of a cell is symmetric in its forces. -/
example (body : ContactBody) (F' F : ℝ³) : ⟪F', body.moved F⟫ = ⟪F, body.moved F'⟫ :=
  body.inner_moved_comm F' F

/-- The mobility of a cell is symmetric in its torques. -/
example (body : ContactBody) (T' T : ℝ³) : ⟪T', body.turned T⟫ = ⟪T, body.turned T'⟫ :=
  body.inner_turned_comm T' T

/-- A force never moves a cell against itself. -/
example (body : ContactBody) (valid : body.IsValid) (norm_axis : ‖body.axis‖ ≤ 1) (F : ℝ³) :
    0 ≤ ⟪F, body.moved F⟫ :=
  ContactBody.inner_moved_self_nonneg valid norm_axis F

/-- A torque never turns a cell against itself. -/
example (body : ContactBody) (valid : body.IsValid) (norm_axis : ‖body.axis‖ ≤ 1) (T : ℝ³) :
    0 ≤ ⟪T, body.turned T⟫ :=
  ContactBody.inner_turned_self_nonneg valid norm_axis T

/-- A row gathers from the cells it touches. -/
example {κ : Type*} [Fintype κ] [DecidableEq κ] (row : ContactRow κ)
    (response : κ → ContactResponse) :
    contactRowRate row response =
      ∑ b, (⟪row.linearOn b, (response b).linear⟫ + ⟪row.angularOn b, (response b).rotation⟫
        - row.leverOn b * (response b).lengthRate) :=
  contactRowRate_eq_sum row response

/-- Scatter, mobility, gather: the separation is the form `g' · Jᵀ M J g`. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (rows : ι → ContactRow κ)
    (bodies : κ → ContactBody) (g' g : ι → ℝ) :
    ∑ j, g' j * separationRate rows bodies g j =
      ∑ b, (⟪contactForce rows g' b, (bodies b).moved (contactForce rows g b)⟫
        + ⟪contactTorque rows g' b, (bodies b).turned (contactTorque rows g b)⟫) :=
  sum_mul_separationRate rows bodies g' g

/-- The separation is symmetric. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (rows : ι → ContactRow κ)
    (bodies : κ → ContactBody) (g' g : ι → ℝ) :
    ∑ j, g' j * separationRate rows bodies g j = ∑ j, g j * separationRate rows bodies g' j :=
  sum_mul_separationRate_comm rows bodies g' g

/-- The separation is positive semidefinite. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (rows : ι → ContactRow κ)
    (bodies : κ → ContactBody) (valid : ∀ b, (bodies b).IsValid)
    (norm_axis : ∀ b, ‖(bodies b).axis‖ ≤ 1) (g : ι → ℝ) :
    0 ≤ ∑ j, g j * separationRate rows bodies g j :=
  sum_mul_separationRate_self_nonneg rows bodies valid norm_axis g

/-- The gap the engine computes, in the terms of the contact problem. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (rows : ι → ContactRow κ)
    (bodies : κ → ContactBody) (factor : ℝ → ℝ) (g : ι → ℝ) (dt : ℝ) (j : ι) :
    contactRowGap (rows j) (fun b => contactRespondBody rows (bodies b) factor g b) (g j) dt =
      (rows j).offset + dt * separationRate rows bodies g j + dt * driftRate bodies (rows j)
        - dt * ∑ b, (rows j).leverOn b
          * (contactRespondBody rows (bodies b) factor g b).lengthRate
        + (rows j).compliance * g j :=
  contactRowGap_eq rows bodies factor g dt j

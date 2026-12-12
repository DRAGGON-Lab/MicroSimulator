import MicroSimulator.Mechanics.Scheme.Drag.DragOrdering

/-!
# Use of the ordering of a cell's drags

Each statement about the ordering, used from outside the library.
-/

open MicroSimulator Numerics Matrix
open scoped RealInnerProductSpace

/-- The form of an axial tensor is not negative exactly where its two eigenvalues are not. -/
example {p : ℝ³} {c d : ℝ} :
    (∀ F : ℝ³, 0 ≤ c * ⟪F, F⟫ + d * (⟪p, F⟫ * ⟪p, F⟫)) ↔ 0 ≤ c ∧ 0 ≤ c + d * ‖p‖ ^ 2 :=
  axialForm_nonneg_iff

/-- The form is not negative for an axis of every length exactly where `0 ≤ c` and `0 ≤ d`. -/
example {c d : ℝ} :
    (∀ p F : ℝ³, 0 ≤ c * ⟪F, F⟫ + d * (⟪p, F⟫ * ⟪p, F⟫)) ↔ 0 ≤ c ∧ 0 ≤ d :=
  forall_axialForm_nonneg_iff

/-- No force moves a cell against itself exactly where two eigenvalues are not negative. -/
example {body : ContactBody} :
    (∀ F, 0 ≤ ⟪F, body.moved F⟫) ↔
      0 ≤ body.translational
        ∧ 0 ≤ body.translational + body.axialTranslational * ‖body.axis‖ ^ 2 :=
  ContactBody.inner_moved_self_nonneg_iff

/-- No torque turns a cell against itself exactly where two eigenvalues are not negative. -/
example {body : ContactBody} :
    (∀ T, 0 ≤ ⟪T, body.turned T⟫) ↔
      0 ≤ body.transverse
        ∧ 0 ≤ body.transverse + (body.axial - body.transverse) * ‖body.axis‖ ^ 2 :=
  ContactBody.inner_turned_self_nonneg_iff

/-- An ordered body passes the validation. -/
example {body : ContactBody} (ordered : body.IsOrdered) : body.IsValid :=
  ordered.isValid

/-- A force never moves an ordered cell against itself, whatever the length of its axis. -/
example {body : ContactBody} (ordered : body.IsOrdered) (F : ℝ³) : 0 ≤ ⟪F, body.moved F⟫ :=
  ordered.inner_moved_self_nonneg F

/-- A torque never turns an ordered cell against itself, whatever the length of its axis. -/
example {body : ContactBody} (ordered : body.IsOrdered) (T : ℝ³) : 0 ≤ ⟪T, body.turned T⟫ :=
  ordered.inner_turned_self_nonneg T

/-- A body is ordered exactly where nothing works against it whatever axis it is given. -/
example {body : ContactBody} :
    body.IsOrdered ↔
      ∀ p F T : ℝ³, 0 ≤ ⟪F, { body with axis := p }.moved F⟫
        ∧ 0 ≤ ⟪T, { body with axis := p }.turned T⟫ :=
  ContactBody.isOrdered_iff_forall_axis

/-- The span from above, for every eccentricity. -/
example {e : ℝ} (e_pos : 0 < e) (e_lt_one : e < 1) :
    span e ≤ 2 * e + 2 / 3 * e ^ 3 + 2 / 5 * e ^ 5 + 2 / 7 * e ^ 7 / (1 - e ^ 2) :=
  span_le_tail e_pos e_lt_one

/-- A spheroid resists spin about its axis no more than tumbling. -/
example {e : ℝ} (e_pos : 0 < e) (e_lt_one : e < 1) : openSpin e ≤ openTumble e :=
  openSpin_le_openTumble e_pos e_lt_one

/-- The spin is to the tumble at most as the drag along the axis is to that across it. -/
example {e : ℝ} (e_pos : 0 < e) (e_lt_one : e < 1) :
    openSpin e * openAcross e ≤ openTumble e * openAlong e :=
  openSpin_mul_openAcross_le e_pos e_lt_one

/-- Close to a sphere a spheroid resists spin no more than tumbling. -/
example {s : ℝ} (s_nonneg : 0 ≤ s) : nearSpin s ≤ nearTumble s :=
  nearSpin_le_nearTumble s_nonneg

/-- Close to a sphere the spin is to the tumble at most as the drag along is to that across. -/
example {s : ℝ} (s_nonneg : 0 ≤ s) (s_le_one : s ≤ 1) :
    nearSpin s * nearAcross s ≤ nearTumble s * nearAlong s :=
  nearSpin_mul_nearAcross_le s_nonneg s_le_one

/-- The open drag the kernel computes is ordered at every aspect ratio at least one. -/
example {halfLength radius μ : ℝ} (radius_pos : 0 < radius) (radius_le : radius ≤ halfLength)
    (μ_pos : 0 < μ) : (stepSpheroidDrag halfLength radius μ).IsOrdered :=
  stepSpheroidDrag_isOrdered radius_pos radius_le μ_pos

/-- The open drag the kernel computes has `spin · across ≤ tumble · along`. -/
example {halfLength radius μ : ℝ} (radius_pos : 0 < radius) (radius_le : radius ≤ halfLength)
    (μ_pos : 0 < μ) :
    (stepSpheroidDrag halfLength radius μ).spin * (stepSpheroidDrag halfLength radius μ).across
      ≤ (stepSpheroidDrag halfLength radius μ).tumble
        * (stepSpheroidDrag halfLength radius μ).along :=
  stepSpheroidDrag_spin_mul_across_le radius_pos radius_le μ_pos

/-- The condition under which drags raised by different factors stay ordered for every bed. -/
example {along across spin tumble a c : ℝ} :
    (∀ bed, 0 ≤ bed → spin + spin * (a * bed) / along ≤ tumble + tumble * (c * bed) / across)
      ↔ spin ≤ tumble ∧ spin * a / along ≤ tumble * c / across :=
  crowded_spin_le_tumble_iff

/-- A crowd keeps an ordered drag ordered. -/
example {openFluid : FluidDrag} {crowding totalLength radius μ : ℝ}
    (ordered : openFluid.IsOrdered)
    (spin_mul_across_le : openFluid.spin * openFluid.across ≤ openFluid.tumble * openFluid.along)
    (μ_nonneg : 0 ≤ μ) (crowding_nonneg : 0 ≤ crowding)
    (shaft_nonneg : 0 ≤ totalLength - 2 * radius) (radius_nonneg : 0 ≤ radius) :
    (stepCrowdedDrag openFluid crowding totalLength radius μ).IsOrdered :=
  stepCrowdedDrag_isOrdered ordered spin_mul_across_le μ_nonneg crowding_nonneg shaft_nonneg
    radius_nonneg

/-- The drag `step_bodies` gives a cell is ordered. -/
example {cell : StepCell} {crowding μ : ℝ} (l_nonneg : 0 ≤ cell.l) (r_pos : 0 < cell.r)
    (μ_pos : 0 < μ) (crowding_nonneg : 0 ≤ crowding) :
    (stepFluidDrag cell crowding μ).IsOrdered :=
  stepFluidDrag_isOrdered l_nonneg r_pos μ_pos crowding_nonneg

/-- Friction keeps the mobilities ordered. -/
example {body : ContactBody} {fluid : FluidDrag} {friction totalLength radius : ℝ}
    (ordered : fluid.IsOrdered) (friction_nonneg : 0 ≤ friction)
    (long_enough : 3 * radius * radius ≤ totalLength * totalLength) :
    (stepResisted body fluid friction totalLength radius).IsOrdered :=
  stepResisted_isOrdered ordered friction_nonneg long_enough

/-- The body of every cell is ordered as a substep begins. -/
example {cell : StepCell} {growthRate restLength compression axialCompliance dt : ℝ}
    {driftLinear driftAngular : ℝ³} {fluid : FluidDrag} {fixed : Bool}
    (ordered : fluid.IsOrdered) (l_nonneg : 0 ≤ cell.l) (r_nonneg : 0 ≤ cell.r) :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid fixed).IsOrdered :=
  stepBodies_isOrdered ordered l_nonneg r_nonneg

/-- Surfaces leave the mobilities of a cell ordered. -/
example {body : ContactBody} {fluid : FluidDrag} {surfaceFriction pressed totalLength radius : ℝ}
    {driftLinear driftAngular : ℝ³} {fixed : Bool} (body_ordered : body.IsOrdered)
    (ordered : fluid.IsOrdered) (totalLength_nonneg : 0 ≤ totalLength)
    (long_enough : 3 * radius * radius ≤ totalLength * totalLength) :
    (stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
      fixed).IsOrdered :=
  stepSurface_isOrdered body_ordered ordered totalLength_nonneg long_enough

/-- The bodies the step builds from the kernel's drag are ordered. -/
example {cell : StepCell} {growthRate restLength compression axialCompliance dt : ℝ}
    {driftLinear driftAngular surfaceDriftLinear surfaceDriftAngular : ℝ³} {fixed : Bool}
    {μ crowding surfaceFriction pressed : ℝ} (l_nonneg : 0 ≤ cell.l) (r_pos : 0 < cell.r)
    (μ_pos : 0 < μ) (crowding_nonneg : 0 ≤ crowding) :
    (stepSurface
      (stepBodies cell growthRate restLength compression driftLinear driftAngular
        axialCompliance dt (stepFluidDrag cell crowding μ) fixed)
      (stepFluidDrag cell crowding μ) surfaceFriction pressed (cell.l + 2 * cell.r) cell.r
      surfaceDriftLinear surfaceDriftAngular fixed).IsOrdered :=
  stepSurface_stepBodies_isOrdered l_nonneg r_pos μ_pos crowding_nonneg

section Separation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {rows : ι → ContactRow κ} {bodies : κ → ContactBody} {dt : ℝ}

/-- Forces never bring ordered cells closer together, whatever the lengths of their axes. -/
example (ordered : ∀ b, (bodies b).IsOrdered) (g : ι → ℝ) :
    0 ≤ ∑ j, g j * separationRate rows bodies g j :=
  sum_mul_separationRate_self_nonneg_of_isOrdered rows bodies ordered g

/-- The separation of ordered bodies is positive semidefinite. -/
example (ordered : ∀ b, (bodies b).IsOrdered) : (separationMatrix rows bodies).PosSemidef :=
  posSemidef_separationMatrix_of_isOrdered rows bodies ordered

/-- Ordered bodies with their axes scaled to unit vectors are a contact system. -/
example (dt_pos : 0 < dt) (rows_valid : ∀ j, (rows j).IsValid)
    (ordered : ∀ b, (bodies b).IsOrdered) (elastic_nonneg : ∀ b, 0 ≤ (bodies b).elastic) :
    IsContactSystem rows (fun b => (bodies b).unitAxis) dt :=
  isContactSystem_unitAxis dt_pos rows_valid ordered elastic_nonneg

/-- The engine's gap, with axes of any length, is the gap of a contact problem. -/
example {f : LoadResponse} (system : IsContactSystem rows (fun b => (bodies b).unitAxis) dt)
    (g : ι → ℝ) (j : ι) :
    (assembledProblem rows (fun b => (bodies b).unitAxis) f dt system).gap g j =
      contactRowGap (rows j) (fun b => contactRespondBody rows (bodies b) f g b) (g j) dt :=
  gap_assembledProblem_unitAxis system g j

end Separation

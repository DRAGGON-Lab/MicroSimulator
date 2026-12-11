import MicroSimulator.Mechanics.Scheme.Drag.ResistedMotion

/-!
# The motion of a cell that fluid drags and surfaces rub

The friction, the mobilities, and the balance of the contact step, used from outside the library.
-/

open MicroSimulator Numerics Filter Topology
open scoped RealInnerProductSpace

/-- A crowd raises the torque about the axis as it raises the drag along it. -/
example (free : FluidDrag) (μ totalLength radius crowding : ℝ) (along_ne : free.along ≠ 0) :
    (stepCrowdedDrag free crowding totalLength radius μ).spin =
      free.spin * ((stepCrowdedDrag free crowding totalLength radius μ).along / free.along) :=
  stepCrowdedDrag_spin along_ne

/-- A crowd raises the torque across the axis as it raises the drag across it. -/
example (free : FluidDrag) (μ totalLength radius crowding : ℝ) (across_ne : free.across ≠ 0) :
    (stepCrowdedDrag free crowding totalLength radius μ).tumble =
      free.tumble * ((stepCrowdedDrag free crowding totalLength radius μ).across / free.across) :=
  stepCrowdedDrag_tumble across_ne

/-- The pressing force is the sum of the loads of the rows. -/
example {ι κ : Type*} [Fintype ι] [DecidableEq κ] (rows : ι → ContactRow κ) (b : κ) :
    stepPressed rows b = ∑ j, wallLoad (rows j) b :=
  stepPressed_eq_sum rows b

/-- The load of a wall contact before the first solve is its depth over the wall's compliance. -/
example {κ : Type*} [DecidableEq κ] (touch : ContactTouch κ) (cells : κ → StepCell)
    (wallCompliance contactCompliance recovery : ℝ) (recovery_pos : 0 < recovery)
    (wall : touch.second = none) (overlaps : touch.separation < 0) :
    wallLoad (stepMakeRow touch cells wallCompliance contactCompliance recovery) touch.first =
      -touch.separation / wallCompliance :=
  wallLoad_stepMakeRow recovery_pos wall overlaps

/-- The load of a valid row is not negative. -/
example {κ : Type*} [DecidableEq κ] (row : ContactRow κ) (b : κ) (valid : row.IsValid) :
    0 ≤ wallLoad row b :=
  wallLoad_nonneg valid

/-- The pressing force rises with each load. -/
example {ι κ : Type*} [Fintype ι] [DecidableEq κ] (rows rows' : ι → ContactRow κ) (b : κ)
    (heavier : ∀ j, wallLoad (rows j) b ≤ wallLoad (rows' j) b) :
    stepPressed rows b ≤ stepPressed rows' b :=
  stepPressed_mono heavier

/-- The friction is not negative. -/
example (f L pressed : ℝ) (f_nonneg : 0 ≤ f) (L_nonneg : 0 ≤ L) (pressed_nonneg : 0 ≤ pressed) :
    0 ≤ stepFriction f L pressed :=
  stepFriction_nonneg f_nonneg L_nonneg pressed_nonneg

/-- A cell that nothing presses is not rubbed. -/
example (f L : ℝ) : stepFriction f L 0 = 0 :=
  stepFriction_zero

/-- The friction rises with the pressing force. -/
example (f L pressed pressed' : ℝ) (f_nonneg : 0 ≤ f) (L_nonneg : 0 ≤ L)
    (heavier : pressed ≤ pressed') : stepFriction f L pressed ≤ stepFriction f L pressed' :=
  stepFriction_mono f_nonneg L_nonneg heavier

/-- The pressing force of a round with appended rows counts both. -/
example {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq κ] (rows : ι → ContactRow κ)
    (appended : ι' → ContactRow κ) (b : κ) :
    stepPressed (Sum.elim rows appended) b = stepPressed rows b + stepPressed appended b :=
  stepPressed_sumElim rows appended b

/-- An appended row counts its contact a second time. -/
example {κ : Type*} [DecidableEq κ] (row row' : ContactRow κ) (b : κ)
    (response : κ → ContactResponse) (dt : ℝ) (same_first : row.first = row'.first)
    (same_second : row.second = row'.second) (same_lower : row.lower = row'.lower)
    (same_compliance : row.compliance = row'.compliance)
    (predicted : row.offset - dt * contactRowRate row response = row'.offset) :
    wallLoad (stepAppend row response dt) b = wallLoad row' b :=
  wallLoad_stepAppend_of_predicted same_first same_second same_lower same_compliance predicted

/-- More friction moves a cell less along its axis. -/
example (fluid : FluidDrag) (s s' : ℝ) (along_pos : 0 < fluid.along) (s_nonneg : 0 ≤ s)
    (more : s < s') : fluid.mobilityAlong s' < fluid.mobilityAlong s :=
  FluidDrag.mobilityAlong_lt along_pos s_nonneg more

/-- The mobility of tumbling is positive. -/
example (fluid : FluidDrag) (s L r : ℝ) (tumble_pos : 0 < fluid.tumble) (s_nonneg : 0 ≤ s) :
    0 < fluid.mobilityTumble s L r :=
  FluidDrag.mobilityTumble_pos tumble_pos s_nonneg

/-- A little friction changes the mobility along the axis a little. -/
example (fluid : FluidDrag) (along_ne : fluid.along ≠ 0) :
    Tendsto fluid.mobilityAlong (𝓝 0) (𝓝 (1 / fluid.along)) :=
  FluidDrag.tendsto_mobilityAlong_zero along_ne

/-- The velocity the kernel gives is the velocity of the balance. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (s_nonneg : 0 ≤ s) (F : ℝ³) :
    (stepResisted body fluid s L r).velocity F =
      (resistedBalance body fluid s F unit_axis along_pos across_pos s_nonneg).v :=
  stepResisted_velocity_eq_v unit_axis along_pos across_pos s_nonneg F

/-- The velocity balances the forces. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (s_nonneg : 0 ≤ s) (F : ℝ³) :
    s • (stepResisted body fluid s L r).velocity F
        + axisDrag body.axis fluid.along fluid.across
          ((stepResisted body fluid s L r).velocity F - body.driftLinear) =
      F :=
  stepResisted_velocity_balance unit_axis along_pos across_pos s_nonneg F

/-- The balance of forces has no other solution. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (s_nonneg : 0 ≤ s) (F w : ℝ³)
    (balanced : s • w + axisDrag body.axis fluid.along fluid.across (w - body.driftLinear) = F) :
    w = (stepResisted body fluid s L r).velocity F :=
  eq_stepResisted_velocity_of_balance unit_axis along_pos across_pos s_nonneg F w balanced

/-- The velocity along the axis. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (s_nonneg : 0 ≤ s) (F : ℝ³) :
    ⟪body.axis, (stepResisted body fluid s L r).velocity F⟫ =
      (⟪body.axis, F⟫ + fluid.along * ⟪body.axis, body.driftLinear⟫) / (s + fluid.along) :=
  inner_axis_stepResisted_velocity unit_axis along_pos across_pos s_nonneg F

/-- The angular velocity balances the torques. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1)
    (spin_pos : 0 < fluid.spin) (tumble_pos : 0 < fluid.tumble) (s_nonneg : 0 ≤ s)
    (no_twist : ⟪body.axis, body.driftAngular⟫ = 0) (T : ℝ³) :
    axisDrag body.axis (1 / 2 * s * r * r) (s * (L * L + 3 * r * r) / 12)
          ((stepResisted body fluid s L r).angularVelocity T)
        + axisDrag body.axis fluid.spin fluid.tumble
          ((stepResisted body fluid s L r).angularVelocity T - body.driftAngular) =
      T :=
  stepResisted_angularVelocity_balance unit_axis spin_pos tumble_pos s_nonneg no_twist T

/-- The balance of torques has no other solution. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1)
    (spin_pos : 0 < fluid.spin) (tumble_pos : 0 < fluid.tumble) (s_nonneg : 0 ≤ s)
    (no_twist : ⟪body.axis, body.driftAngular⟫ = 0) (T ω : ℝ³)
    (balanced : axisDrag body.axis (1 / 2 * s * r * r) (s * (L * L + 3 * r * r) / 12) ω
      + axisDrag body.axis fluid.spin fluid.tumble (ω - body.driftAngular) = T) :
    ω = (stepResisted body fluid s L r).angularVelocity T :=
  eq_stepResisted_angularVelocity_of_balance unit_axis spin_pos tumble_pos s_nonneg no_twist T ω
    balanced

/-- The part of the angular velocity along the axis, as the kernel computes it. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1)
    (T : ℝ³) :
    ⟪body.axis, (stepResisted body fluid s L r).angularVelocity T⟫ =
      fluid.mobilitySpin s r * ⟪body.axis, T⟫
        + fluid.tumble * fluid.mobilityTumble s L r * ⟪body.axis, body.driftAngular⟫ :=
  inner_axis_stepResisted_spin unit_axis T

/-- A force alone never moves a cell against itself. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (norm_axis : ‖body.axis‖ ≤ 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (spin_pos : 0 < fluid.spin)
    (tumble_pos : 0 < fluid.tumble) (s_nonneg : 0 ≤ s) (still : body.driftLinear = 0) (F : ℝ³) :
    0 ≤ ⟪F, (stepResisted body fluid s L r).velocity F⟫ :=
  inner_stepResisted_velocity_self_nonneg norm_axis along_pos across_pos spin_pos tumble_pos
    s_nonneg still F

/-- More friction slows a cell under the same force. -/
example (body : ContactBody) (fluid : FluidDrag) (s s' L r : ℝ) (norm_axis : ‖body.axis‖ ≤ 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (s_nonneg : 0 ≤ s)
    (more : s ≤ s') (F : ℝ³) :
    ⟪F, (stepResisted body fluid s' L r).moved F⟫ ≤ ⟪F, (stepResisted body fluid s L r).moved F⟫ :=
  inner_stepResisted_moved_self_anti norm_axis along_pos across_pos s_nonneg more F

/-- Along its axis a pressed cell moves at a share of the fluid's speed. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1) :
    ⟪body.axis, (stepResisted body fluid s L r).driftLinear⟫ =
      fluid.along / (s + fluid.along) * ⟪body.axis, body.driftLinear⟫ :=
  inner_axis_stepResisted_driftLinear unit_axis

/-- Across its axis a pressed cell moves at a share of the fluid's velocity. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1) :
    (stepResisted body fluid s L r).driftLinear
        - ⟪body.axis, (stepResisted body fluid s L r).driftLinear⟫ • body.axis =
      (fluid.across / (s + fluid.across))
        • (body.driftLinear - ⟪body.axis, body.driftLinear⟫ • body.axis) :=
  stepResisted_driftLinear_across unit_axis

/-- A cell that nothing presses moves with the fluid. -/
example (body : ContactBody) (fluid : FluidDrag) (L r : ℝ) (along_ne : fluid.along ≠ 0)
    (across_ne : fluid.across ≠ 0) :
    (stepResisted body fluid 0 L r).driftLinear = body.driftLinear :=
  stepResisted_driftLinear_zero along_ne across_ne

/-- A pressed cell is never faster than the fluid that carries it. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (s_nonneg : 0 ≤ s) :
    ‖(stepResisted body fluid s L r).driftLinear‖ ≤ ‖body.driftLinear‖ :=
  norm_stepResisted_driftLinear_le unit_axis along_pos across_pos s_nonneg

/-- A flow does not move a cell that walls press hard enough. -/
example (body : ContactBody) (fluid : FluidDrag) (f L r : ℝ) (f_pos : 0 < f) (L_pos : 0 < L) :
    Tendsto (fun pressed => (stepResisted body fluid (stepFriction f L pressed) L r).driftLinear)
      atTop (𝓝 0) :=
  tendsto_stepResisted_driftLinear f_pos L_pos

/-- The fluid's force on a cell it carries past the walls that press on it. -/
example (body : ContactBody) (fluid : FluidDrag) (s L r : ℝ) (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (s_nonneg : 0 ≤ s) :
    (resistedBalance body fluid s 0 unit_axis along_pos across_pos s_nonneg).fluidForce =
      s • (stepResisted body fluid s L r).driftLinear :=
  resistedBalance_fluidForce unit_axis along_pos across_pos s_nonneg

/-- The body of a cell in the first round is that of its friction. -/
example (body : ContactBody) (fluid : FluidDrag) (f pressed L r : ℝ) (f_nonneg : 0 ≤ f)
    (pressed_nonneg : 0 ≤ pressed) :
    stepSurface (stepResisted body fluid 0 L r) fluid f pressed L r body.driftLinear
        body.driftAngular false =
      stepResisted body fluid (stepFriction f L pressed) L r :=
  stepSurface_stepResisted f_nonneg pressed_nonneg

/-- The body of a later round is that of the round's own pressing force. -/
example (body : ContactBody) (fluid : FluidDrag) (f pressed pressed' L r : ℝ)
    (driftLinear driftAngular : ℝ³) (fixed : Bool) (not_less : pressed ≤ pressed') :
    stepSurface (stepSurface body fluid f pressed L r driftLinear driftAngular fixed) fluid f
        pressed' L r driftLinear driftAngular fixed =
      stepSurface body fluid f pressed' L r driftLinear driftAngular fixed :=
  stepSurface_stepSurface not_less

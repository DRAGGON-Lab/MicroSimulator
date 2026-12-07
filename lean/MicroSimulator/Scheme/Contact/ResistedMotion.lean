module

public import MicroSimulator.Scheme.Contact.Drag /- crowdedAlong, crowdedAcross -/
public import MicroSimulator.Scheme.Contact.Rows /- stepResisted, stepSurface, stepPressed -/
public import Mathlib.Topology.Algebra.Order.Field /- Tendsto.div_atTop -/

/-!
# The motion of a cell that fluid drags and surfaces rub

`Model/Flow/Drag` states the balance of forces on a cell, and `Rows` the body the contact step
gives each cell. This module states what that body is: four mobilities, each the reciprocal of
the fluid's drag plus the friction of the surfaces that press on the cell, and it proves that the
velocity and the angular velocity the kernels compute from them are the solutions of the balance.

## The friction

A wall presses on a cell that overlaps it. The *load* of a wall's row on its cell is the row's
overlap over its compliance,

  `N = -offset / compliance`,

counted where the row has no second cell, pushes only, and has a negative offset. It is the force
the overlap has as the solve begins, and not the multiplier the solve finds. For the row of a
contact detected before the first solve it is `-φ / c`, the depth of the overlap over the
compliance of a wall, whatever the recovery limit. The force with which walls press on a cell is
the sum of the loads of all rows, `stepPressed` of `Rows`, and the *friction* of a cell of full
length `L`, caps included, is

  `s = f (L / 2) Σ N`,

for the surface friction `f`. It is not negative, it is zero where nothing presses, and it rises
with each load.

## The mobilities

For a cell of radius `r` the kernel adds to the fluid's four drags what the friction resists,

  `s + ζ_along`,   `s + ζ_across`,   `s r² / 2 + ζ_spin`,   `s (L² + 3 r²) / 12 + ζ_tumble`,

and the mobilities are the reciprocals. Each is positive, falls as the friction grows, and is the
fluid's own at no friction. The kernel stores the mobility across the axis and the difference of
that along it, so that a force `F` moves the cell at `t F + w ⟪p, F⟫ p`.

## The balance

With the fluid at velocity `u` and the contacts' force `F`, the velocity the kernel gives is the
velocity `v` of `DragBalance`, the one solution of

  `s v + Z (v - u) = F`,

and along the axis it is `(⟪p, F⟫ + ζ_along ⟪p, u⟫) / (s + ζ_along)`. The angular velocity `ω`
under a torque `T`, with the fluid turning the cell at `Ω`, is the one solution of

  `S ω + R (ω - Ω) = T`,

where `R` is the fluid's rotational drag and `S` the friction's, each acting about the axis with
one coefficient and across it with another. This holds where `Ω` has no part along the axis. The
kernel multiplies the whole of `Ω` by the share of the tumble, so a part of `Ω` along the axis
would be carried at the tumble's share and not at the spin's: `inner_axis_stepResisted_spin`
states what the kernel computes. The rate the flow hands the step is a cross product with the
axis, which has no such part.

A force never moves a cell against itself, and with more friction it moves the cell less.

## A cell in a flow

With no contact force a pressed cell moves at `Z u / (s + Z)`, component by component: with the
fluid where nothing presses, never faster than the fluid, and ever slower as the load grows. The
fluid then exerts on it the force `s v`, exactly what the friction resists.

## The rounds after the first

`step_bodies` runs once in a substep, with no friction. `step_surface` runs in every round, after
the rows of the round are indexed. It reads none of the mobilities the body has, so the body of a
round is that of the round's own pressing force, and it leaves a cell alone only where nothing
presses, which cannot follow a round where something did, because rows are appended and never
removed.

The pressing force of a later round is summed over all rows of the round, the appended ones
included. An appended row stands beside the row of the same contact, so the friction counts a
contact once for each of its rows. The offset of an appended row is the separation at the moved
cells lowered by the closing the last solve gave it. Where that is the offset the contact began
with, and the compliance is the same, the row adds the load of the first row a second time:
`wallLoad_stepAppend_of_predicted`. In general the appended load depends on the last solve, so
the friction of a later round is not a function of the starting overlaps alone.

## The crowded drags of rotation

A crowd raises the torque about the axis in the ratio in which it raises the drag along it, and
the torque across the axis in the ratio of the drag across it.

The engine computes these in `step_crowded_drag`, `step_resisted`, and `step_surface`, in
`cpp/cpu/kernels/contact_step.hpp`, `cpp/cuda/kernels/contact_step.cuh`, and
`cpp/metal/kernels/contact_step_kernels.metal`, and the host runs the surface kernel in every
round from `index_rows`, in `cpp/core/contact_dynamics.cpp`. The three backends hold the same
arithmetic.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ## The crowded drags -/

/-- **The drag of a cell among others.** `free` is the drag of open fluid on the cell, of
centerline `l` and radius `r`. The forces rise as `crowdedAlong` and `crowdedAcross`, the torque
about the axis in the ratio of the force along it, and the torque across the axis in the ratio of
the force across it. The engine computes it as `step_crowded_drag`. -/
noncomputable def stepCrowdedDrag (free : FluidDrag) (μ l r crowding : ℝ) : FluidDrag where
  along := crowdedAlong free.along μ l r crowding
  across := crowdedAcross free.across μ l r crowding
  spin := free.spin
    + free.spin * ((1 + 0.13 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding) / free.along
  tumble := free.tumble
    + free.tumble * ((1 + 0.72 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding)
      / free.across

section Crowded

variable {free : FluidDrag} {μ l r crowding : ℝ}

/-- **A crowd raises the torque about the axis as it raises the drag along it.** It is what
keeps the ratio of spin to translation that of the cell's shape. -/
theorem stepCrowdedDrag_spin (along_ne : free.along ≠ 0) :
    (stepCrowdedDrag free μ l r crowding).spin =
      free.spin * ((stepCrowdedDrag free μ l r crowding).along / free.along) := by
  change free.spin + free.spin * ((1 + 0.13 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding)
      / free.along
    = free.spin * ((free.along + (1 + 0.13 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding)
      / free.along)
  field_simp

/-- **A crowd raises the torque across the axis as it raises the drag across it.** -/
theorem stepCrowdedDrag_tumble (across_ne : free.across ≠ 0) :
    (stepCrowdedDrag free μ l r crowding).tumble =
      free.tumble * ((stepCrowdedDrag free μ l r crowding).across / free.across) := by
  change free.tumble
      + free.tumble * ((1 + 0.72 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding)
        / free.across
    = free.tumble
      * ((free.across + (1 + 0.72 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding)
        / free.across)
  field_simp

/-- **A cell that nothing crowds keeps the torque of open fluid about its axis.** -/
theorem stepCrowdedDrag_spin_zero : (stepCrowdedDrag free μ l r 0).spin = free.spin := by
  simp [stepCrowdedDrag, bedDrag]

/-- **A cell that nothing crowds keeps the torque of open fluid across its axis.** -/
theorem stepCrowdedDrag_tumble_zero : (stepCrowdedDrag free μ l r 0).tumble = free.tumble := by
  simp [stepCrowdedDrag, bedDrag]

/-- **A crowd only adds to the torque about the axis.** With `le_crowdedAlong` it keeps the
drags of a crowded cell positive, which the mobilities need. -/
theorem le_stepCrowdedDrag_spin (along_pos : 0 < free.along) (spin_nonneg : 0 ≤ free.spin)
    (μ_nonneg : 0 ≤ μ) (crowding_nonneg : 0 ≤ crowding) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r) :
    free.spin ≤ (stepCrowdedDrag free μ l r crowding).spin := by
  have bed := bedDrag_nonneg μ_nonneg crowding_nonneg l_nonneg r_nonneg
  have slender := (slenderness_mem (L := l + 2 * r) (r := r)).1
  have added : 0 ≤ free.spin
      * ((1 + 0.13 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding) / free.along :=
    div_nonneg (mul_nonneg spin_nonneg (mul_nonneg (by positivity) bed)) along_pos.le
  exact le_add_of_nonneg_right added

/-- **A crowd only adds to the torque across the axis.** -/
theorem le_stepCrowdedDrag_tumble (across_pos : 0 < free.across) (tumble_nonneg : 0 ≤ free.tumble)
    (μ_nonneg : 0 ≤ μ) (crowding_nonneg : 0 ≤ crowding) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r) :
    free.tumble ≤ (stepCrowdedDrag free μ l r crowding).tumble := by
  have bed := bedDrag_nonneg μ_nonneg crowding_nonneg l_nonneg r_nonneg
  have slender := (slenderness_mem (L := l + 2 * r) (r := r)).1
  have added : 0 ≤ free.tumble
      * ((1 + 0.72 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding) / free.across :=
    div_nonneg (mul_nonneg tumble_nonneg (mul_nonneg (by positivity) bed)) across_pos.le
  exact le_add_of_nonneg_right added

end Crowded

/-! ## The friction -/

/-- **The load of a wall's row on cell `b`**: the row's overlap over its compliance, for a row
of `b` that has no second cell, pushes only, and overlaps as the solve begins, and zero for any
other row. It is the term of one row in the sum `step_surface` forms. -/
noncomputable def wallLoad {κ : Type*} [DecidableEq κ] (row : ContactRow κ) (b : κ) : ℝ :=
  open scoped Classical in
  if row.first = b ∧ row.second = none ∧ row.lower = 0 ∧ row.offset < 0
    then -row.offset / row.compliance else 0

/-- **The friction of the surfaces that press on a cell**, `s = f (L / 2) Σ N`: the surface
friction, half the cell's full length, and the force with which walls press on it. The engine
computes it within `step_surface`. -/
noncomputable def stepFriction (surfaceFriction totalLength pressed : ℝ) : ℝ :=
  surfaceFriction * (1 / 2) * totalLength * pressed

section Friction

variable {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq κ] {row row' : ContactRow κ}
  {b : κ} {surfaceFriction totalLength pressed pressed' : ℝ}

/-- **The pressing force is the sum of the loads of the rows.** -/
theorem stepPressed_eq_sum (rows : ι → ContactRow κ) (b : κ) :
    stepPressed rows b = ∑ j, wallLoad (rows j) b :=
  rfl

/-- **The load of a wall's row that overlaps** is its overlap over its compliance. -/
theorem wallLoad_of_pressing (first : row.first = b) (wall : row.second = none)
    (pushes : row.lower = 0) (overlaps : row.offset < 0) :
    wallLoad row b = -row.offset / row.compliance := by
  unfold wallLoad
  split_ifs with pressing
  · rfl
  · exact absurd ⟨first, wall, pushes, overlaps⟩ pressing

/-- **A row between two cells rubs neither.** Contacts between cells are frictionless. -/
theorem wallLoad_of_second {second : κ} (between : row.second = some second) :
    wallLoad row b = 0 := by
  unfold wallLoad
  split_ifs with pressing
  · simp [between] at pressing
  · rfl

/-- **A wall the cell only rests against does not rub it.** -/
theorem wallLoad_of_resting (resting : 0 ≤ row.offset) : wallLoad row b = 0 := by
  unfold wallLoad
  split_ifs with pressing
  · exact absurd pressing.2.2.2 (not_lt.mpr resting)
  · rfl

/-- **A wall presses and never pulls**: the load of a valid row is not negative. -/
theorem wallLoad_nonneg (valid : row.IsValid) : 0 ≤ wallLoad row b := by
  unfold wallLoad
  split_ifs with pressing
  · exact div_nonneg (neg_nonneg.mpr pressing.2.2.2.le) valid.compliance_nonneg
  · exact le_rfl

/-- The load of a row depends on its cells, its lower bound, its offset, and its compliance. -/
theorem wallLoad_congr (same_first : row.first = row'.first)
    (same_second : row.second = row'.second) (same_lower : row.lower = row'.lower)
    (same_offset : row.offset = row'.offset) (same_compliance : row.compliance = row'.compliance) :
    wallLoad row b = wallLoad row' b := by
  unfold wallLoad
  rw [same_first, same_second, same_lower, same_offset, same_compliance]

/-- **The load of a wall contact before the first solve is its depth over the compliance of a
wall**, `-φ / c`, whatever the recovery limit. This is the `N` of the friction in the first
round. -/
theorem wallLoad_stepMakeRow {touch : ContactTouch κ} {cells : κ → StepCell}
    {wallCompliance contactCompliance recovery : ℝ} (recovery_pos : 0 < recovery)
    (wall : touch.second = none) (overlaps : touch.separation < 0) :
    wallLoad (stepMakeRow touch cells wallCompliance contactCompliance recovery) touch.first =
      -touch.separation / wallCompliance := by
  have offset_neg :
      (stepMakeRow touch cells wallCompliance contactCompliance recovery).offset < 0 := by
    rw [stepMakeRow_offset]
    exact max_lt overlaps (by linarith)
  have force := stepMakeRow_offset_div_compliance (touch := touch) (cells := cells)
    (wallCompliance := wallCompliance) (contactCompliance := contactCompliance) recovery_pos
  have of_wall : stepCompliance touch.second wallCompliance contactCompliance = wallCompliance := by
    simp [stepCompliance, wall]
  have load := wallLoad_of_pressing
    (row := stepMakeRow touch cells wallCompliance contactCompliance recovery) (b := touch.first)
    rfl wall rfl offset_neg
  rw [load, neg_div, force, of_wall, neg_div]

/-- **Walls press no cell that none of them overlaps.** -/
theorem stepPressed_eq_zero {rows : ι → ContactRow κ}
    (none_presses : ∀ j, wallLoad (rows j) b = 0) : stepPressed rows b = 0 := by
  rw [stepPressed_eq_sum]
  exact Finset.sum_eq_zero fun j _ => none_presses j

/-- **The pressing force rises with each load.** -/
theorem stepPressed_mono {rows rows' : ι → ContactRow κ}
    (heavier : ∀ j, wallLoad (rows j) b ≤ wallLoad (rows' j) b) :
    stepPressed rows b ≤ stepPressed rows' b := by
  rw [stepPressed_eq_sum, stepPressed_eq_sum]
  exact Finset.sum_le_sum fun j _ => heavier j

/-- **The pressing force of a round with appended rows** is that of the rows it had and that of
the appended rows, added. The friction of a later round counts both. -/
theorem stepPressed_sumElim (rows : ι → ContactRow κ) (appended : ι' → ContactRow κ) (b : κ) :
    stepPressed (Sum.elim rows appended) b = stepPressed rows b + stepPressed appended b := by
  rw [stepPressed_eq_sum, stepPressed_eq_sum, stepPressed_eq_sum, Fintype.sum_sum_type]
  rfl

/-- **The pressing force never falls from one round to the next**, where the appended rows are
valid. A cell that walls press in one round is pressed in every later one. -/
theorem stepPressed_le_sumElim (rows : ι → ContactRow κ) {appended : ι' → ContactRow κ}
    (valid : ∀ j, (appended j).IsValid) (b : κ) :
    stepPressed rows b ≤ stepPressed (Sum.elim rows appended) b := by
  rw [stepPressed_sumElim]
  exact le_add_of_nonneg_right (stepPressed_nonneg valid b)

/-- **The load of an appended row**, where it is a wall's row of `b` whose lowered offset is
negative: that offset over the row's compliance. It depends on the responses of the last solve. -/
theorem wallLoad_stepAppend_of_pressing {response : κ → ContactResponse} {dt : ℝ}
    (first : row.first = b) (wall : row.second = none) (pushes : row.lower = 0)
    (overlaps : row.offset - dt * contactRowRate row response < 0) :
    wallLoad (stepAppend row response dt) b =
      -(row.offset - dt * contactRowRate row response) / row.compliance :=
  wallLoad_of_pressing (row := stepAppend row response dt) first wall pushes overlaps

/-- **An appended row counts its contact a second time.** `row'` is the row a contact has, and
`row` the row of the same contact at the moved cells, with the same compliance. Where the move
changed the separation by what the row's rate predicts, the appended row has the load of the
first, so the friction of the next round holds that load twice. -/
theorem wallLoad_stepAppend_of_predicted {response : κ → ContactResponse} {dt : ℝ}
    (same_first : row.first = row'.first) (same_second : row.second = row'.second)
    (same_lower : row.lower = row'.lower) (same_compliance : row.compliance = row'.compliance)
    (predicted : row.offset - dt * contactRowRate row response = row'.offset) :
    wallLoad (stepAppend row response dt) b = wallLoad row' b :=
  wallLoad_congr (row := stepAppend row response dt) same_first same_second same_lower predicted
    same_compliance

/-- **The friction is not negative.** -/
theorem stepFriction_nonneg (surfaceFriction_nonneg : 0 ≤ surfaceFriction)
    (totalLength_nonneg : 0 ≤ totalLength) (pressed_nonneg : 0 ≤ pressed) :
    0 ≤ stepFriction surfaceFriction totalLength pressed := by
  unfold stepFriction
  positivity

/-- **A cell that nothing presses is not rubbed.** -/
theorem stepFriction_zero : stepFriction surfaceFriction totalLength 0 = 0 := by
  simp [stepFriction]

/-- **The friction rises with the pressing force**, and so with each load. -/
theorem stepFriction_mono (surfaceFriction_nonneg : 0 ≤ surfaceFriction)
    (totalLength_nonneg : 0 ≤ totalLength) (heavier : pressed ≤ pressed') :
    stepFriction surfaceFriction totalLength pressed
      ≤ stepFriction surfaceFriction totalLength pressed' := by
  unfold stepFriction
  exact mul_le_mul_of_nonneg_left heavier (by positivity)

end Friction

/-! ## The mobilities -/

namespace FluidDrag

variable (fluid : FluidDrag)

/-- **The mobility along the axis**, `1 / (s + ζ_along)`. -/
noncomputable def mobilityAlong (friction : ℝ) : ℝ :=
  1 / (friction + fluid.along)

/-- **The mobility across the axis**, `1 / (s + ζ_across)`. -/
noncomputable def mobilityAcross (friction : ℝ) : ℝ :=
  1 / (friction + fluid.across)

/-- **The mobility of spin about the axis**, `1 / (s r² / 2 + ζ_spin)`. -/
noncomputable def mobilitySpin (friction radius : ℝ) : ℝ :=
  1 / (1 / 2 * friction * radius * radius + fluid.spin)

/-- **The mobility of tumbling across the axis**, `1 / (s (L² + 3 r²) / 12 + ζ_tumble)`. -/
noncomputable def mobilityTumble (friction totalLength radius : ℝ) : ℝ :=
  1 / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble)

variable {fluid} {friction friction' totalLength radius : ℝ}

/-- What friction adds to the torque about the axis is not negative. -/
private theorem rubbedSpin_nonneg (friction_nonneg : 0 ≤ friction) :
    0 ≤ 1 / 2 * friction * radius * radius := by
  nlinarith [mul_nonneg friction_nonneg (mul_self_nonneg radius)]

/-- What friction adds to the torque across the axis is not negative. -/
private theorem rubbedTumble_nonneg (friction_nonneg : 0 ≤ friction) :
    0 ≤ friction * (totalLength * totalLength + 3 * radius * radius) / 12 :=
  div_nonneg (mul_nonneg friction_nonneg
    (by nlinarith [mul_self_nonneg totalLength, mul_self_nonneg radius])) (by norm_num)

/-- What friction adds to the torque about the axis rises with the friction. -/
private theorem rubbedSpin_mono (more : friction ≤ friction') :
    1 / 2 * friction * radius * radius ≤ 1 / 2 * friction' * radius * radius := by
  nlinarith [mul_nonneg (sub_nonneg.mpr more) (mul_self_nonneg radius)]

/-- What friction adds to the torque across the axis rises with the friction. -/
private theorem rubbedTumble_mono (more : friction ≤ friction') :
    friction * (totalLength * totalLength + 3 * radius * radius) / 12
      ≤ friction' * (totalLength * totalLength + 3 * radius * radius) / 12 := by
  have shape : 0 ≤ totalLength * totalLength + 3 * radius * radius := by
    nlinarith [mul_self_nonneg totalLength, mul_self_nonneg radius]
  have scaled := mul_le_mul_of_nonneg_right more shape
  linarith

/-- **Friction never stops a cell along its axis**: the mobility is positive. -/
theorem mobilityAlong_pos (along_pos : 0 < fluid.along) (friction_nonneg : 0 ≤ friction) :
    0 < fluid.mobilityAlong friction :=
  one_div_pos.mpr (by linarith)

/-- **Friction never stops a cell across its axis**: the mobility is positive. -/
theorem mobilityAcross_pos (across_pos : 0 < fluid.across) (friction_nonneg : 0 ≤ friction) :
    0 < fluid.mobilityAcross friction :=
  one_div_pos.mpr (by linarith)

/-- **Friction never stops a cell spinning**: the mobility is positive. -/
theorem mobilitySpin_pos (spin_pos : 0 < fluid.spin) (friction_nonneg : 0 ≤ friction) :
    0 < fluid.mobilitySpin friction radius :=
  one_div_pos.mpr (by linarith [rubbedSpin_nonneg (radius := radius) friction_nonneg])

/-- **Friction never stops a cell tumbling**: the mobility is positive. -/
theorem mobilityTumble_pos (tumble_pos : 0 < fluid.tumble) (friction_nonneg : 0 ≤ friction) :
    0 < fluid.mobilityTumble friction totalLength radius :=
  one_div_pos.mpr (by
    linarith [rubbedTumble_nonneg (totalLength := totalLength) (radius := radius) friction_nonneg])

/-- **More friction moves a cell less along its axis**, strictly. -/
theorem mobilityAlong_lt (along_pos : 0 < fluid.along) (friction_nonneg : 0 ≤ friction)
    (more : friction < friction') : fluid.mobilityAlong friction' < fluid.mobilityAlong friction :=
  one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- **More friction moves a cell less across its axis**, strictly. -/
theorem mobilityAcross_lt (across_pos : 0 < fluid.across) (friction_nonneg : 0 ≤ friction)
    (more : friction < friction') :
    fluid.mobilityAcross friction' < fluid.mobilityAcross friction :=
  one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- **More friction spins a cell no faster.** A cell of no radius is not slowed. -/
theorem mobilitySpin_le (spin_pos : 0 < fluid.spin) (friction_nonneg : 0 ≤ friction)
    (more : friction ≤ friction') :
    fluid.mobilitySpin friction' radius ≤ fluid.mobilitySpin friction radius :=
  one_div_le_one_div_of_le
    (by linarith [rubbedSpin_nonneg (radius := radius) friction_nonneg])
    (by linarith [rubbedSpin_mono (radius := radius) more])

/-- **More friction tumbles a cell no faster.** -/
theorem mobilityTumble_le (tumble_pos : 0 < fluid.tumble) (friction_nonneg : 0 ≤ friction)
    (more : friction ≤ friction') :
    fluid.mobilityTumble friction' totalLength radius
      ≤ fluid.mobilityTumble friction totalLength radius :=
  one_div_le_one_div_of_le
    (by
      linarith [rubbedTumble_nonneg (totalLength := totalLength) (radius := radius)
        friction_nonneg])
    (by linarith [rubbedTumble_mono (totalLength := totalLength) (radius := radius) more])

/-- **Without friction the mobility along the axis is the fluid's.** -/
theorem mobilityAlong_zero : fluid.mobilityAlong 0 = 1 / fluid.along := by
  simp [mobilityAlong]

/-- **Without friction the mobility across the axis is the fluid's.** -/
theorem mobilityAcross_zero : fluid.mobilityAcross 0 = 1 / fluid.across := by
  simp [mobilityAcross]

/-- **Without friction the mobility of spin is the fluid's.** -/
theorem mobilitySpin_zero : fluid.mobilitySpin 0 radius = 1 / fluid.spin := by
  simp [mobilitySpin]

/-- **Without friction the mobility of tumbling is the fluid's.** -/
theorem mobilityTumble_zero : fluid.mobilityTumble 0 totalLength radius = 1 / fluid.tumble := by
  simp [mobilityTumble]

/-- **A little friction changes the mobility along the axis a little**: it tends to the fluid's
as the friction goes to zero. -/
theorem tendsto_mobilityAlong_zero (along_ne : fluid.along ≠ 0) :
    Tendsto fluid.mobilityAlong (𝓝 0) (𝓝 (1 / fluid.along)) := by
  change Tendsto (fun friction : ℝ => 1 / (friction + fluid.along)) _ _
  have continuous : ContinuousAt (fun friction : ℝ => 1 / (friction + fluid.along)) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by simpa using along_ne)
  simpa using continuous.tendsto

/-- **A little friction changes the mobility across the axis a little.** -/
theorem tendsto_mobilityAcross_zero (across_ne : fluid.across ≠ 0) :
    Tendsto fluid.mobilityAcross (𝓝 0) (𝓝 (1 / fluid.across)) := by
  change Tendsto (fun friction : ℝ => 1 / (friction + fluid.across)) _ _
  have continuous : ContinuousAt (fun friction : ℝ => 1 / (friction + fluid.across)) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by simpa using across_ne)
  simpa using continuous.tendsto

/-- **A little friction changes the mobility of spin a little.** -/
theorem tendsto_mobilitySpin_zero (spin_ne : fluid.spin ≠ 0) :
    Tendsto (fun friction => fluid.mobilitySpin friction radius) (𝓝 0) (𝓝 (1 / fluid.spin)) := by
  change Tendsto (fun friction : ℝ => 1 / (1 / 2 * friction * radius * radius + fluid.spin)) _ _
  have continuous : ContinuousAt
      (fun friction : ℝ => 1 / (1 / 2 * friction * radius * radius + fluid.spin)) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by simpa using spin_ne)
  simpa using continuous.tendsto

/-- **A little friction changes the mobility of tumbling a little.** -/
theorem tendsto_mobilityTumble_zero (tumble_ne : fluid.tumble ≠ 0) :
    Tendsto (fun friction => fluid.mobilityTumble friction totalLength radius) (𝓝 0)
      (𝓝 (1 / fluid.tumble)) := by
  change Tendsto (fun friction : ℝ =>
    1 / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble)) _ _
  have continuous : ContinuousAt (fun friction : ℝ =>
      1 / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble)) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by simpa using tumble_ne)
  simpa using continuous.tendsto

end FluidDrag

/-! ## The motion -/

namespace ContactBody

/-- **The velocity of a cell under a force**: what the force gives it and what it has without
contact. `contact_respond_body` forms this sum. -/
noncomputable def velocity (body : ContactBody) (F : ℝ³) : ℝ³ :=
  body.moved F + body.driftLinear

/-- **The angular velocity of a cell under a torque**: what the torque gives it and what it has
without contact. `contact_respond_body` forms this sum. -/
noncomputable def angularVelocity (body : ContactBody) (T : ℝ³) : ℝ³ :=
  body.turned T + body.driftAngular

end ContactBody

/-- **A drag that acts about an axis and across it**: `about` times the part of `w` along the
unit vector `p`, and `across` times the rest. -/
noncomputable def axisDrag (p : ℝ³) (about across : ℝ) (w : ℝ³) : ℝ³ :=
  about • (⟪p, w⟫ • p) + across • (w - ⟪p, w⟫ • p)

section Motion

variable {body : ContactBody} {fluid : FluidDrag} {friction friction' totalLength radius : ℝ}

/-- **The balance of forces on a cell of the contact step**: the cell's axis, the fluid's two
drags, the friction, the fluid's velocity that `body` holds as its drift, and the force `F` of
the contacts. -/
noncomputable def resistedBalance (body : ContactBody) (fluid : FluidDrag) (friction : ℝ) (F : ℝ³)
    (unit_axis : ‖body.axis‖ = 1) (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across)
    (friction_nonneg : 0 ≤ friction) : DragBalance where
  p := body.axis
  ζAlong := fluid.along
  ζAcross := fluid.across
  s := friction
  u := body.driftLinear
  F := F
  unit_p := unit_axis
  ζAlong_pos := along_pos
  ζAcross_pos := across_pos
  s_nonneg := friction_nonneg

/-- The kernel stores the mobility across the axis. -/
theorem stepResisted_translational :
    (stepResisted body fluid friction totalLength radius).translational =
      fluid.mobilityAcross friction :=
  rfl

/-- The mobility along the axis is the two the kernel stores, added. -/
theorem stepResisted_along :
    (stepResisted body fluid friction totalLength radius).translational
        + (stepResisted body fluid friction totalLength radius).axialTranslational =
      fluid.mobilityAlong friction := by
  change 1 / (friction + fluid.across)
    + (1 / (friction + fluid.along) - 1 / (friction + fluid.across)) = 1 / (friction + fluid.along)
  ring

/-- The kernel stores the mobility of tumbling. -/
theorem stepResisted_transverse :
    (stepResisted body fluid friction totalLength radius).transverse =
      fluid.mobilityTumble friction totalLength radius :=
  rfl

/-- The kernel stores the mobility of spin. -/
theorem stepResisted_axial :
    (stepResisted body fluid friction totalLength radius).axial =
      fluid.mobilitySpin friction radius :=
  rfl

/-- **The velocity `step_resisted` gives a cell**, written out. -/
theorem stepResisted_velocity (F : ℝ³) :
    (stepResisted body fluid friction totalLength radius).velocity F =
      (1 / (friction + fluid.across)) • F
        + ((1 / (friction + fluid.along) - 1 / (friction + fluid.across)) * ⟪body.axis, F⟫)
          • body.axis
        + ((fluid.across / (friction + fluid.across)) • body.driftLinear
          + ((fluid.along / (friction + fluid.along) - fluid.across / (friction + fluid.across))
            * ⟪body.axis, body.driftLinear⟫) • body.axis) :=
  rfl

/-- **The angular velocity `step_resisted` gives a cell**, written out. -/
theorem stepResisted_angularVelocity (T : ℝ³) :
    (stepResisted body fluid friction totalLength radius).angularVelocity T =
      (1 / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble)) • T
        + ((1 / (1 / 2 * friction * radius * radius + fluid.spin)
            - 1 / (friction * (totalLength * totalLength + 3 * radius * radius) / 12
              + fluid.tumble)) * ⟪body.axis, T⟫) • body.axis
        + (fluid.tumble
            / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble))
          • body.driftAngular :=
  rfl

/-- The part along a unit vector `p` of `a x + b ⟪p, x⟫ p`. -/
private theorem inner_axis_combination {p x : ℝ³} (unit_p : ‖p‖ = 1) (a b : ℝ) :
    ⟪p, a • x + (b * ⟪p, x⟫) • p⟫ = (a + b) * ⟪p, x⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    unit_p]
  ring

/-- **The velocity the kernel gives is the velocity of the balance.** It makes every theorem of
`DragBalance` a theorem about the contact step. -/
theorem stepResisted_velocity_eq_v (unit_axis : ‖body.axis‖ = 1) (along_pos : 0 < fluid.along)
    (across_pos : 0 < fluid.across) (friction_nonneg : 0 ≤ friction) (F : ℝ³) :
    (stepResisted body fluid friction totalLength radius).velocity F =
      (resistedBalance body fluid friction F unit_axis along_pos across_pos friction_nonneg).v := by
  set balance :=
    resistedBalance body fluid friction F unit_axis along_pos across_pos friction_nonneg
  have along_b : balance.along (balance.Z balance.u + balance.F) =
      (fluid.along * ⟪body.axis, body.driftLinear⟫ + ⟪body.axis, F⟫) • body.axis := by
    rw [balance.along_add, balance.along_Z]
    change fluid.along • (⟪body.axis, body.driftLinear⟫ • body.axis) + ⟪body.axis, F⟫ • body.axis
      = _
    module
  have across_b : balance.across (balance.Z balance.u + balance.F) =
      fluid.across • (body.driftLinear - ⟪body.axis, body.driftLinear⟫ • body.axis)
        + (F - ⟪body.axis, F⟫ • body.axis) := by
    change balance.Z balance.u + balance.F - balance.along (balance.Z balance.u + balance.F) = _
    rw [along_b]
    change fluid.along • (⟪body.axis, body.driftLinear⟫ • body.axis)
      + fluid.across • (body.driftLinear - ⟪body.axis, body.driftLinear⟫ • body.axis) + F
      - (fluid.along * ⟪body.axis, body.driftLinear⟫ + ⟪body.axis, F⟫) • body.axis = _
    module
  rw [stepResisted_velocity]
  change _ = (1 / (friction + fluid.along)) • balance.along (balance.Z balance.u + balance.F)
    + (1 / (friction + fluid.across)) • balance.across (balance.Z balance.u + balance.F)
  rw [along_b, across_b]
  module

/-- **The velocity balances the forces**, `s v + Z (v - u) = F`, with the friction and the fluid's
drags as the kernel holds them. -/
theorem stepResisted_velocity_balance (unit_axis : ‖body.axis‖ = 1) (along_pos : 0 < fluid.along)
    (across_pos : 0 < fluid.across) (friction_nonneg : 0 ≤ friction) (F : ℝ³) :
    friction • (stepResisted body fluid friction totalLength radius).velocity F
        + axisDrag body.axis fluid.along fluid.across
          ((stepResisted body fluid friction totalLength radius).velocity F - body.driftLinear) =
      F := by
  rw [stepResisted_velocity_eq_v unit_axis along_pos across_pos friction_nonneg]
  exact (resistedBalance body fluid friction F unit_axis along_pos across_pos
    friction_nonneg).balance_v

/-- **The balance of forces has no other solution** than the velocity the kernel gives. -/
theorem eq_stepResisted_velocity_of_balance (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across)
    (friction_nonneg : 0 ≤ friction) (F w : ℝ³)
    (balanced : friction • w
      + axisDrag body.axis fluid.along fluid.across (w - body.driftLinear) = F) :
    w = (stepResisted body fluid friction totalLength radius).velocity F := by
  rw [stepResisted_velocity_eq_v unit_axis along_pos across_pos friction_nonneg]
  exact (resistedBalance body fluid friction F unit_axis along_pos across_pos
    friction_nonneg).eq_v_of_balance w balanced

/-- **The velocity along the axis**, `(⟪p, F⟫ + ζ_along ⟪p, u⟫) / (s + ζ_along)`: the balance
along the axis, solved. -/
theorem inner_axis_stepResisted_velocity (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across)
    (friction_nonneg : 0 ≤ friction) (F : ℝ³) :
    ⟪body.axis, (stepResisted body fluid friction totalLength radius).velocity F⟫ =
      (⟪body.axis, F⟫ + fluid.along * ⟪body.axis, body.driftLinear⟫)
        / (friction + fluid.along) := by
  have along_ne : friction + fluid.along ≠ 0 := by positivity
  have across_ne : friction + fluid.across ≠ 0 := by positivity
  rw [stepResisted_velocity, inner_add_right, inner_axis_combination unit_axis,
    inner_axis_combination unit_axis]
  field_simp
  ring

/-- **The balance along the axis**, `s v + ζ_along (v - u) = F` for the parts along the axis. -/
theorem stepResisted_velocity_balance_along (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across)
    (friction_nonneg : 0 ≤ friction) (F : ℝ³) :
    friction * ⟪body.axis, (stepResisted body fluid friction totalLength radius).velocity F⟫
        + fluid.along
          * (⟪body.axis, (stepResisted body fluid friction totalLength radius).velocity F⟫
            - ⟪body.axis, body.driftLinear⟫) =
      ⟪body.axis, F⟫ := by
  have along_ne : friction + fluid.along ≠ 0 := by positivity
  rw [inner_axis_stepResisted_velocity unit_axis along_pos across_pos friction_nonneg]
  field_simp
  ring

/-- **The velocity across the axis**, `(F + ζ_across u) / (s + ζ_across)` for the parts across
the axis: the balance across the axis, solved. -/
theorem stepResisted_velocity_across (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across)
    (friction_nonneg : 0 ≤ friction) (F : ℝ³) :
    (stepResisted body fluid friction totalLength radius).velocity F
        - ⟪body.axis, (stepResisted body fluid friction totalLength radius).velocity F⟫
          • body.axis =
      (1 / (friction + fluid.across))
        • ((F - ⟪body.axis, F⟫ • body.axis)
          + fluid.across • (body.driftLinear - ⟪body.axis, body.driftLinear⟫ • body.axis)) := by
  have along_ne : friction + fluid.along ≠ 0 := by positivity
  have across_ne : friction + fluid.across ≠ 0 := by positivity
  rw [inner_axis_stepResisted_velocity unit_axis along_pos across_pos friction_nonneg,
    stepResisted_velocity]
  match_scalars <;> field_simp
  ring

/-- **The part of the angular velocity along the axis**, as the kernel computes it: the torque
about the axis over the drag of spin, and the share of the tumble of the fluid's turning about
the axis. The balance of torques gives that turning the share of the spin, so the two agree
where the fluid's turning has no part along the axis. -/
theorem inner_axis_stepResisted_spin (unit_axis : ‖body.axis‖ = 1) (T : ℝ³) :
    ⟪body.axis, (stepResisted body fluid friction totalLength radius).angularVelocity T⟫ =
      fluid.mobilitySpin friction radius * ⟪body.axis, T⟫
        + fluid.tumble * fluid.mobilityTumble friction totalLength radius
          * ⟪body.axis, body.driftAngular⟫ := by
  rw [stepResisted_angularVelocity, inner_add_right, inner_axis_combination unit_axis,
    real_inner_smul_right]
  unfold FluidDrag.mobilitySpin FluidDrag.mobilityTumble
  ring

/-- **The angular velocity balances the torques**, `S ω + R (ω - Ω) = T`: the friction's drag on
the cell's turning and the fluid's on its turning past the fluid, where the fluid's turning `Ω`
has no part along the axis. -/
theorem stepResisted_angularVelocity_balance (unit_axis : ‖body.axis‖ = 1)
    (spin_pos : 0 < fluid.spin) (tumble_pos : 0 < fluid.tumble) (friction_nonneg : 0 ≤ friction)
    (no_twist : ⟪body.axis, body.driftAngular⟫ = 0) (T : ℝ³) :
    axisDrag body.axis (1 / 2 * friction * radius * radius)
          (friction * (totalLength * totalLength + 3 * radius * radius) / 12)
          ((stepResisted body fluid friction totalLength radius).angularVelocity T)
        + axisDrag body.axis fluid.spin fluid.tumble
          ((stepResisted body fluid friction totalLength radius).angularVelocity T
            - body.driftAngular) =
      T := by
  have rubbedSpin := FluidDrag.rubbedSpin_nonneg (radius := radius) friction_nonneg
  have rubbedTumble :=
    FluidDrag.rubbedTumble_nonneg (totalLength := totalLength) (radius := radius) friction_nonneg
  have spin_ne : 1 / 2 * friction * radius * radius + fluid.spin ≠ 0 := by positivity
  have tumble_ne :
      friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble ≠ 0 := by
    positivity
  have along := inner_axis_stepResisted_spin (body := body) (fluid := fluid)
    (friction := friction) (totalLength := totalLength) (radius := radius) unit_axis T
  rw [no_twist, mul_zero, add_zero] at along
  unfold axisDrag
  rw [inner_sub_right, no_twist, sub_zero, along, stepResisted_angularVelocity]
  unfold FluidDrag.mobilitySpin
  match_scalars <;> field_simp <;> ring

/-- **The balance of torques has no other solution** than the angular velocity the kernel gives,
where the fluid's turning has no part along the axis. -/
theorem eq_stepResisted_angularVelocity_of_balance (unit_axis : ‖body.axis‖ = 1)
    (spin_pos : 0 < fluid.spin) (tumble_pos : 0 < fluid.tumble) (friction_nonneg : 0 ≤ friction)
    (no_twist : ⟪body.axis, body.driftAngular⟫ = 0) (T ω : ℝ³)
    (balanced : axisDrag body.axis (1 / 2 * friction * radius * radius)
        (friction * (totalLength * totalLength + 3 * radius * radius) / 12) ω
      + axisDrag body.axis fluid.spin fluid.tumble (ω - body.driftAngular) = T) :
    ω = (stepResisted body fluid friction totalLength radius).angularVelocity T := by
  have rubbedSpin := FluidDrag.rubbedSpin_nonneg (radius := radius) friction_nonneg
  have rubbedTumble :=
    FluidDrag.rubbedTumble_nonneg (totalLength := totalLength) (radius := radius) friction_nonneg
  have spin_ne : 1 / 2 * friction * radius * radius + fluid.spin ≠ 0 := by positivity
  have tumble_ne :
      friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble ≠ 0 := by
    positivity
  have inner_p : ⟪body.axis, body.axis⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, unit_axis, one_pow]
  unfold axisDrag at balanced
  rw [inner_sub_right, no_twist, sub_zero] at balanced
  have along : ⟪body.axis, ω⟫ =
      ⟪body.axis, T⟫ / (1 / 2 * friction * radius * radius + fluid.spin) := by
    have taken := congrArg (fun w => ⟪body.axis, w⟫) balanced
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_p, no_twist] at taken
    rw [eq_div_iff spin_ne]
    linear_combination taken
  rw [along] at balanced
  have scaled : ∀ c : ℝ,
      (1 / 2 * friction * radius * radius) • (c • body.axis)
          + (friction * (totalLength * totalLength + 3 * radius * radius) / 12)
            • (ω - c • body.axis)
          + (fluid.spin • (c • body.axis)
            + fluid.tumble • (ω - body.driftAngular - c • body.axis)) = T →
        (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble) • ω =
          T + fluid.tumble • body.driftAngular
            + ((friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble
              - (1 / 2 * friction * radius * radius + fluid.spin)) * c) • body.axis := by
    intro c balanced_c
    rw [← balanced_c]
    module
  rw [← inv_smul_smul₀ tumble_ne ω, scaled _ balanced, stepResisted_angularVelocity]
  match_scalars <;> field_simp

/-- **A force never moves a cell against itself**, whatever the friction: the response
dissipates. -/
theorem inner_stepResisted_moved_self_nonneg (norm_axis : ‖body.axis‖ ≤ 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (spin_pos : 0 < fluid.spin)
    (tumble_pos : 0 < fluid.tumble) (friction_nonneg : 0 ≤ friction) (F : ℝ³) :
    0 ≤ ⟪F, (stepResisted body fluid friction totalLength radius).moved F⟫ :=
  ContactBody.inner_moved_self_nonneg
    (stepResisted_isValid along_pos across_pos spin_pos tumble_pos friction_nonneg) norm_axis F

/-- **In still fluid the velocity of a cell is what its force gives it.** -/
theorem stepResisted_velocity_of_still (still : body.driftLinear = 0) (F : ℝ³) :
    (stepResisted body fluid friction totalLength radius).velocity F =
      (stepResisted body fluid friction totalLength radius).moved F := by
  change _ + ((fluid.across / (friction + fluid.across)) • body.driftLinear
    + ((fluid.along / (friction + fluid.along) - fluid.across / (friction + fluid.across))
      * ⟪body.axis, body.driftLinear⟫) • body.axis) = _
  rw [still]
  simp

/-- **A force alone never moves a cell against itself**: in still fluid the velocity has a
product with the force that is not negative. -/
theorem inner_stepResisted_velocity_self_nonneg (norm_axis : ‖body.axis‖ ≤ 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (spin_pos : 0 < fluid.spin)
    (tumble_pos : 0 < fluid.tumble) (friction_nonneg : 0 ≤ friction)
    (still : body.driftLinear = 0) (F : ℝ³) :
    0 ≤ ⟪F, (stepResisted body fluid friction totalLength radius).velocity F⟫ := by
  rw [stepResisted_velocity_of_still still]
  exact inner_stepResisted_moved_self_nonneg norm_axis along_pos across_pos spin_pos tumble_pos
    friction_nonneg F

/-- **More friction slows a cell under the same force**: the rate at which the force works falls
as the friction grows. -/
theorem inner_stepResisted_moved_self_anti (norm_axis : ‖body.axis‖ ≤ 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across)
    (friction_nonneg : 0 ≤ friction) (more : friction ≤ friction') (F : ℝ³) :
    ⟪F, (stepResisted body fluid friction' totalLength radius).moved F⟫
      ≤ ⟪F, (stepResisted body fluid friction totalLength radius).moved F⟫ := by
  have aligned : |⟪body.axis, F⟫| ≤ ‖F‖ :=
    (abs_real_inner_le_norm body.axis F).trans (mul_le_of_le_one_left (norm_nonneg F) norm_axis)
  have square_le : ⟪body.axis, F⟫ * ⟪body.axis, F⟫ ≤ ⟪F, F⟫ := by
    rw [real_inner_self_eq_norm_sq, ← abs_mul_abs_self ⟪body.axis, F⟫, sq]
    exact mul_self_le_mul_self (abs_nonneg _) aligned
  have across_le : 1 / (friction' + fluid.across) ≤ 1 / (friction + fluid.across) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have along_le : 1 / (friction' + fluid.along) ≤ 1 / (friction + fluid.along) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [ContactBody.inner_moved, ContactBody.inner_moved]
  change 1 / (friction' + fluid.across) * ⟪F, F⟫
      + (1 / (friction' + fluid.along) - 1 / (friction' + fluid.across))
        * (⟪body.axis, F⟫ * ⟪body.axis, F⟫)
    ≤ 1 / (friction + fluid.across) * ⟪F, F⟫
      + (1 / (friction + fluid.along) - 1 / (friction + fluid.across))
        * (⟪body.axis, F⟫ * ⟪body.axis, F⟫)
  have across := mul_le_mul_of_nonneg_right across_le (sub_nonneg.mpr square_le)
  have along := mul_le_mul_of_nonneg_right along_le (mul_self_nonneg ⟪body.axis, F⟫)
  linarith

end Motion

/-! ## A cell in a flow -/

section Flow

variable {body : ContactBody} {fluid : FluidDrag} {friction totalLength radius : ℝ}

/-- **A cell that nothing holds moves at the velocity of the balance with no force.** -/
theorem stepResisted_driftLinear_eq_v (unit_axis : ‖body.axis‖ = 1) (along_pos : 0 < fluid.along)
    (across_pos : 0 < fluid.across) (friction_nonneg : 0 ≤ friction) :
    (stepResisted body fluid friction totalLength radius).driftLinear =
      (resistedBalance body fluid friction 0 unit_axis along_pos across_pos friction_nonneg).v := by
  rw [← stepResisted_velocity_eq_v (totalLength := totalLength) (radius := radius)]
  simp [ContactBody.velocity, ContactBody.moved]

/-- **Along its axis a pressed cell moves at `ζ_along / (s + ζ_along)` of the fluid's speed.** -/
theorem inner_axis_stepResisted_driftLinear (unit_axis : ‖body.axis‖ = 1) :
    ⟪body.axis, (stepResisted body fluid friction totalLength radius).driftLinear⟫ =
      fluid.along / (friction + fluid.along) * ⟪body.axis, body.driftLinear⟫ := by
  change ⟪body.axis, (fluid.across / (friction + fluid.across)) • body.driftLinear
    + ((fluid.along / (friction + fluid.along) - fluid.across / (friction + fluid.across))
      * ⟪body.axis, body.driftLinear⟫) • body.axis⟫ = _
  rw [inner_axis_combination unit_axis]
  ring

/-- **Across its axis a pressed cell moves at `ζ_across / (s + ζ_across)` of the fluid's
velocity.** -/
theorem stepResisted_driftLinear_across (unit_axis : ‖body.axis‖ = 1) :
    (stepResisted body fluid friction totalLength radius).driftLinear
        - ⟪body.axis, (stepResisted body fluid friction totalLength radius).driftLinear⟫
          • body.axis =
      (fluid.across / (friction + fluid.across))
        • (body.driftLinear - ⟪body.axis, body.driftLinear⟫ • body.axis) := by
  rw [inner_axis_stepResisted_driftLinear unit_axis]
  change (fluid.across / (friction + fluid.across)) • body.driftLinear
    + ((fluid.along / (friction + fluid.along) - fluid.across / (friction + fluid.across))
      * ⟪body.axis, body.driftLinear⟫) • body.axis - _ = _
  module

/-- **A cell that nothing presses moves with the fluid.** -/
theorem stepResisted_driftLinear_zero (along_ne : fluid.along ≠ 0) (across_ne : fluid.across ≠ 0) :
    (stepResisted body fluid 0 totalLength radius).driftLinear = body.driftLinear := by
  change (fluid.across / (0 + fluid.across)) • body.driftLinear
    + ((fluid.along / (0 + fluid.along) - fluid.across / (0 + fluid.across))
      * ⟪body.axis, body.driftLinear⟫) • body.axis = _
  rw [zero_add, zero_add, div_self along_ne, div_self across_ne]
  simp

/-- **A pressed cell is never faster than the fluid that carries it.** -/
theorem norm_stepResisted_driftLinear_le (unit_axis : ‖body.axis‖ = 1)
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across)
    (friction_nonneg : 0 ≤ friction) :
    ‖(stepResisted body fluid friction totalLength radius).driftLinear‖ ≤ ‖body.driftLinear‖ := by
  set along := fluid.along / (friction + fluid.along) with along_def
  set across := fluid.across / (friction + fluid.across) with across_def
  have along_nonneg : 0 ≤ along := div_nonneg along_pos.le (by linarith)
  have across_nonneg : 0 ≤ across := div_nonneg across_pos.le (by linarith)
  have along_le : along ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have across_le : across ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have aligned : |⟪body.axis, body.driftLinear⟫| ≤ ‖body.driftLinear‖ := by
    simpa [unit_axis] using abs_real_inner_le_norm body.axis body.driftLinear
  have square_le : ⟪body.axis, body.driftLinear⟫ ^ 2 ≤ ‖body.driftLinear‖ ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le ⟪body.axis, body.driftLinear⟫, abs_le.mp aligned])
      ((le_abs_self _).trans aligned)
  have expanded : ‖(stepResisted body fluid friction totalLength radius).driftLinear‖ ^ 2 =
      across ^ 2 * (‖body.driftLinear‖ ^ 2 - ⟪body.axis, body.driftLinear⟫ ^ 2)
        + along ^ 2 * ⟪body.axis, body.driftLinear⟫ ^ 2 := by
    change ‖across • body.driftLinear
      + ((along - across) * ⟪body.axis, body.driftLinear⟫) • body.axis‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq body.driftLinear,
      inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq body.axis, unit_axis,
      real_inner_comm body.axis body.driftLinear]
    ring
  have across_sq : across ^ 2 ≤ 1 := pow_le_one₀ across_nonneg across_le
  have along_sq : along ^ 2 ≤ 1 := pow_le_one₀ along_nonneg along_le
  have squares : ‖(stepResisted body fluid friction totalLength radius).driftLinear‖ ^ 2
      ≤ ‖body.driftLinear‖ ^ 2 := by
    rw [expanded]
    nlinarith [mul_nonneg (sub_nonneg.mpr across_sq) (sub_nonneg.mpr square_le),
      mul_nonneg (sub_nonneg.mpr along_sq) (sq_nonneg ⟪body.axis, body.driftLinear⟫)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp squares

/-- The share of a drag `ζ` in `k N + ζ` goes to zero as `N` grows. -/
private theorem tendsto_share {k : ℝ} (k_pos : 0 < k) (ζ : ℝ) :
    Tendsto (fun N : ℝ => ζ / (k * N + ζ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop k_pos))

/-- **A flow does not move a cell that walls press hard enough.** As the pressing force grows,
the velocity of a cell that nothing else holds goes to zero. -/
theorem tendsto_stepResisted_driftLinear {surfaceFriction : ℝ}
    (surfaceFriction_pos : 0 < surfaceFriction) (totalLength_pos : 0 < totalLength) :
    Tendsto (fun pressed => (stepResisted body fluid
        (stepFriction surfaceFriction totalLength pressed) totalLength radius).driftLinear)
      atTop (𝓝 0) := by
  have k_pos : 0 < surfaceFriction * (1 / 2) * totalLength := by positivity
  have across := tendsto_share k_pos fluid.across
  have along := tendsto_share k_pos fluid.along
  have limit := (across.smul_const body.driftLinear).add
    (((along.sub across).mul_const ⟪body.axis, body.driftLinear⟫).smul_const body.axis)
  simp only [sub_zero, zero_mul, zero_smul, add_zero] at limit
  exact limit

/-- **The fluid's force on a cell that it carries past the walls that press on it**,
`Z (u - v) = s v`: the friction on the cell's own velocity. It is zero where nothing presses, and
it is what the step reports as the hydrodynamic force on such a cell. -/
theorem resistedBalance_fluidForce (unit_axis : ‖body.axis‖ = 1) (along_pos : 0 < fluid.along)
    (across_pos : 0 < fluid.across) (friction_nonneg : 0 ≤ friction) :
    (resistedBalance body fluid friction 0 unit_axis along_pos across_pos
        friction_nonneg).fluidForce =
      friction • (stepResisted body fluid friction totalLength radius).driftLinear := by
  rw [DragBalance.fluidForce_eq, stepResisted_driftLinear_eq_v unit_axis along_pos across_pos
    friction_nonneg]
  change _ - (0 : ℝ³) = _
  rw [sub_zero]
  rfl

end Flow

/-! ## The rounds -/

section Rounds

variable {body : ContactBody} {fluid : FluidDrag}
  {surfaceFriction pressed pressed' totalLength radius : ℝ} {driftLinear driftAngular : ℝ³}
  {fixed : Bool}

/-- **A surface without friction, and any surface under a fixed cell, leaves the body as it
is.** -/
theorem stepSurface_of_unrubbed (unrubbed : ¬ 0 < surfaceFriction ∨ fixed = true) :
    stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
      fixed = body := by
  unfold stepSurface
  split_ifs
  rfl

/-- **A cell that nothing presses keeps its body.** -/
theorem stepSurface_of_resting (resting : ¬ 0 < pressed) :
    stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
      fixed = body := by
  unfold stepSurface
  split_ifs <;> rfl

/-- **A cell that walls press takes the body of its friction**, with the fluid's velocity and
rate of turning as its drift. Of the body it had, only the axis, the elongation rate, and the
yield of its length remain. -/
theorem stepSurface_of_pressing (rubbed : ¬ (¬ 0 < surfaceFriction ∨ fixed = true))
    (pressing : 0 < pressed) :
    stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
        fixed =
      stepResisted
        { axis := body.axis
          translational := body.translational
          axialTranslational := body.axialTranslational
          transverse := body.transverse
          axial := body.axial
          nominal := body.nominal
          driftLinear := driftLinear
          driftAngular := driftAngular
          elastic := body.elastic
          held := body.held }
        fluid (stepFriction surfaceFriction totalLength pressed) totalLength radius := by
  unfold stepSurface
  split_ifs
  rfl

/-- **The body of a cell in the first round is that of its friction.** `step_bodies` gives a cell
that is not fixed the body `stepResisted body fluid 0`, and `step_surface` then gives it the
body of the friction of the walls that press on it, with the fluid's velocity as its drift. -/
theorem stepSurface_stepResisted (surfaceFriction_nonneg : 0 ≤ surfaceFriction)
    (pressed_nonneg : 0 ≤ pressed) :
    stepSurface (stepResisted body fluid 0 totalLength radius) fluid surfaceFriction pressed
        totalLength radius body.driftLinear body.driftAngular false =
      stepResisted body fluid (stepFriction surfaceFriction totalLength pressed) totalLength
        radius := by
  by_cases rubbing : 0 < surfaceFriction
  · by_cases pressing : 0 < pressed
    · have rubbed : ¬ (¬ 0 < surfaceFriction ∨ false = true) := by simp [rubbing]
      exact (stepSurface_of_pressing rubbed pressing).trans rfl
    · have no_load : pressed = 0 := le_antisymm (not_lt.mp pressing) pressed_nonneg
      rw [stepSurface_of_resting pressing, no_load, stepFriction_zero]
  · have no_friction : surfaceFriction = 0 :=
      le_antisymm (not_lt.mp rubbing) surfaceFriction_nonneg
    have zero : stepFriction surfaceFriction totalLength pressed = 0 := by
      simp [stepFriction, no_friction]
    rw [stepSurface_of_unrubbed (Or.inl rubbing), zero]

/-- **The body of a later round is that of the round's own pressing force.** `step_surface`
reads no mobility of the body it is given, so what an earlier round left does not enter, where
the pressing force has not fallen. -/
theorem stepSurface_stepSurface (not_less : pressed ≤ pressed') :
    stepSurface
        (stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear
          driftAngular fixed)
        fluid surfaceFriction pressed' totalLength radius driftLinear driftAngular fixed =
      stepSurface body fluid surfaceFriction pressed' totalLength radius driftLinear driftAngular
        fixed := by
  by_cases unrubbed : ¬ 0 < surfaceFriction ∨ fixed = true
  · simp only [stepSurface_of_unrubbed unrubbed]
  · by_cases pressing' : 0 < pressed'
    · by_cases pressing : 0 < pressed
      · rw [stepSurface_of_pressing unrubbed pressing', stepSurface_of_pressing unrubbed pressing',
          stepSurface_of_pressing unrubbed pressing]
        rfl
      · rw [stepSurface_of_resting pressing]
    · have resting : ¬ 0 < pressed := fun pressing => pressing' (pressing.trans_le not_less)
      simp only [stepSurface_of_resting pressing', stepSurface_of_resting resting]

end Rounds

end MicroSimulator

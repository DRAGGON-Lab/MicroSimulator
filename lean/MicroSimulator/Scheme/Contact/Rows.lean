module

public import MicroSimulator.Model.Contact.Links /- LinkGroup -/
public import MicroSimulator.Notation /- ℝ³ -/
public import MicroSimulator.Scheme.Contact.ProjectedStep /- bounds in EReal, as contactBounded -/
public import Mathlib.Analysis.InnerProductSpace.Basic /- abs_real_inner_le_norm -/
public import Mathlib.LinearAlgebra.CrossProduct /- a ⨯₃ b -/

/-!
# The rows of the contact step

`Complementarity` states the contact problem of a substep abstractly, and `ProjectedStep` the two
functions of one row its solve applies. This module states what lies between them: the rows the
step builds from the cells, with their bounds, offsets, compliances, and levers, and the way a
vector of multipliers is turned into the gap of every row.

## The kinds of row

A row holds, for its first cell and for an optional second one, the force and the torque that a
unit multiplier exerts on the cell and the *lever* with which it loads the cell's axis; and of its
own, an *offset*, a *compliance*, and the two bounds of its multiplier. The step builds three
kinds.

* *A contact between two cells*, with unit normal `n` from the first to the second, at the point
  `x` on the first cell's surface, with separation `φ`. The force on the first cell is `-n` and
  on the second `n`, the torques are `-(x - x₁) × n` and `(x - x₂) × n`, and the bounds are `0`
  and `∞`.
* *A contact with a wall.* It is the same row with no second cell.
* *A link group*, as three rows, one along each coordinate axis `e`. The group holds the end of
  the centerline, at `a = ±(l/2) p` from the center, to the point `q` where it bound. The force
  on the cell is `-e`, the torque `-(a × e)`, the offset `⟪e, q - (x + a)⟫`, the bounds `±` the
  capacity of the group, the compliance that of the group, and the levers zero.

A contact deeper than the *recovery* `R` asks for only that much separation and is stiffened in
proportion:

  `offset = max(φ, -R)`,   `compliance = c R / (-φ)` if `φ < -R`, and `c` otherwise,

so that the force of the overlap, `-offset / compliance = -φ / c`, is what it is without the
limit. The lever of a contact on a cell is

  `max(clamp(⟪p, y - x⟫ / l, -½, ½) ⟪p, o⟫, 0)`,

for the point `y` of the cell's centerline nearest the contact and the direction `o` out of the
cell, and zero for a cell without length. It is one half for a contact on a cap along the axis
and zero for a contact on the side.

After a solve the step moves the cells and looks for contacts that the move left overlapping. For
each it *appends* a row, built as above at the moved cells, whose offset is lowered by the
closing its cells already have, so that the multipliers that produced the move predict the gap
the move left.

There is no row for friction. A contact between cells is frictionless, and the friction of a
surface is a drag: it enters what resists a cell's motion, in proportion to the force with which
walls press on the cell, and that force is taken from the offsets of the cell's wall rows as the
solve begins, not from their multipliers. So the bounds of every row are fixed numbers, and no
row's bounds depend on another row's multiplier.

## The gap

The multipliers `g` are scattered to the cells: cell `b` receives the force `Σ_j g_j J_jb`, the
torque, and the axial load `Σ_j g_j Λ_jb`. The cell answers with a velocity, an angular velocity,
and a rate of change of its length,

  `v = t F + w ⟪p, F⟫ p + v°`,   `ω = τ T + (α - τ) ⟪p, T⟫ p + ω°`,
  `l' = ρ f(load) - e (load - held)`,

for mobilities `t`, `w`, `τ`, `α`, velocities `v°` and `ω°` it has without contact, the nominal
elongation rate `ρ` and load response `f`, and a rate `e` at which its length yields to load. A
row gathers the rate at which it opens from its cells, and its gap is

  `gap_j = c_j g_j + h rate_j + offset_j`.

The module proves that this gap is

  `offset_j + h (S g)_j + h drift_j - h Σ_b Λ_jb l'_b + c_j g_j`,

where `S` is the *separation* `Jᵀ M J`, scatter, mobility, gather. `S` is symmetric whatever the
mobilities are, and positive semidefinite where each cell's mobilities pass the engine's
validation and its axis is no longer than a unit vector.

## Where this is not the problem of `Complementarity`

The problem of `Complementarity` has a positive definite resistance `M` whose inverse moves the
cells. The engine holds the mobility itself, which is zero for a fixed cell, so its `M⁻¹` is only
positive semidefinite and is the inverse of nothing. The engine's gap also has the term
`h Σ_b Λ_jb e_b (load_b - held_b)`, the yield of a cell's length, which `Complementarity` does
not have, and it applies the load response only to a cell whose nominal rate is positive.

The engine computes the rows in `step_make_row`, `step_compliance`, `step_length_lever`,
`step_link_rows`, and `step_append`, the mobilities in `step_bodies`, `step_resisted`, and
`step_surface`, all in `cpp/cpu/kernels/contact_step.hpp`, `cpp/cuda/kernels/contact_step.cuh`,
and `cpp/metal/kernels/contact_step_kernels.metal`; and the gap in `contact_respond_body`,
`contact_side_rate`, and `contact_row_gap`, in `cpp/cpu/kernels/contact_solve.hpp`,
`cpp/cuda/kernels/contact_solve.cuh`, and `cpp/metal/kernels/contact_solve.metal`. The host fills
the data of the link groups where it prepares a step, and only for links whose strength is
positive, and states what a row and a body must
satisfy in `validate_contact_system`, both in `cpp/core/contact_dynamics.cpp`. That validation is
applied to a system a caller hands to the solve, not to the rows the step builds, so the module
proves that the step's rows and bodies pass it. The three backends hold the same arithmetic; the
device kernels fuse a product and a sum where the host rounds twice, and CUDA clamps with the
lower bound first, which over the reals is the same number.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **The torque of a unit force** along `direction` applied at `arm` from a center,
`arm × direction`. The kernels compute it with `cross`. -/
noncomputable def torqueArm (arm direction : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (WithLp.ofLp arm ⨯₃ WithLp.ofLp direction)

/-- **A cell as the step holds it**: the center and length of its centerline, its axis, and its
radius. The kernels hold the length as the fourth component of the center and the radius as the
fourth component of the axis. -/
structure StepCell where
  /-- `x`, the center -/
  x : ℝ³
  /-- `l`, the length of the centerline -/
  l : ℝ
  /-- `p`, the axis -/
  p : ℝ³
  /-- `r`, the radius -/
  r : ℝ

/-- **A touch**: a contact that detection found, between a cell and a second cell or a wall. -/
structure ContactTouch (κ : Type*) where
  /-- the point of the contact on the surface of the first cell -/
  point : ℝ³
  /-- `φ`, the signed distance between the two surfaces -/
  separation : ℝ
  /-- the unit normal, out of the first cell -/
  normal : ℝ³
  /-- the first cell -/
  first : κ
  /-- the second cell, or none for a wall -/
  second : Option κ

/-- **A row of the contact solve.** The engine holds it as `ContactRowData`. -/
structure ContactRow (κ : Type*) where
  /-- the force on the first cell per unit multiplier -/
  firstLinear : ℝ³
  /-- the lever of the row on the first cell's axial load -/
  firstLever : ℝ
  /-- the torque on the first cell per unit multiplier -/
  firstAngular : ℝ³
  /-- the gap the row has with no force and no motion -/
  offset : ℝ
  /-- the force on the second cell per unit multiplier -/
  secondLinear : ℝ³
  /-- the lever of the row on the second cell's axial load -/
  secondLever : ℝ
  /-- the torque on the second cell per unit multiplier -/
  secondAngular : ℝ³
  /-- the gap the row gains per unit multiplier -/
  compliance : ℝ
  /-- the first cell -/
  first : κ
  /-- the second cell, or none -/
  second : Option κ
  /-- the least the multiplier may be -/
  lower : EReal
  /-- the most the multiplier may be -/
  upper : EReal

/-- **A link group as the step holds it.** The engine holds it as `ContactLinkData`. -/
structure ContactLink (κ : Type*) where
  /-- the point where the links hold the end of the cell's centerline -/
  point : ℝ³
  /-- the cell -/
  slot : κ
  /-- minus one for the pole at the negative end of the axis, one for the pole at the positive -/
  pole : ℝ
  /-- the stretch per unit of tension -/
  compliance : ℝ
  /-- the lower bound of the group's rows: minus the most tension the group carries -/
  lower : ℝ

/-- **What a row must satisfy.** The conditions `validate_contact_system` places on a row: they
are what `ContactProblem` asks of its compliances, levers, and bounds. -/
structure ContactRow.IsValid {κ : Type*} (row : ContactRow κ) : Prop where
  /-- a row is a spring or a rigid constraint -/
  compliance_nonneg : 0 ≤ row.compliance
  /-- a row never lowers the load of its first cell -/
  firstLever_nonneg : 0 ≤ row.firstLever
  /-- a row never lowers the load of its second cell -/
  secondLever_nonneg : 0 ≤ row.secondLever
  /-- no force is within the bounds, from below -/
  lower_nonpos : row.lower ≤ 0
  /-- no force is within the bounds, from above -/
  upper_nonneg : 0 ≤ row.upper
  /-- a row with a lever only pushes -/
  pushes : row.lower = 0 ∨ (row.firstLever = 0 ∧ row.secondLever = 0)

/-- **The compliance of a touch**: that of a wall where there is no second cell, and that of a
contact between cells otherwise. The engine computes it as `step_compliance`. -/
def stepCompliance {κ : Type*} (second : Option κ) (wallCompliance contactCompliance : ℝ) : ℝ :=
  if second.isNone then wallCompliance else contactCompliance

/-- **The lever of a contact on a cell's axial load**: the fraction of the cell's elongation that
closes a contact whose point on the centerline is `point` and whose normal out of the cell is
`outward`. The engine computes it as `step_length_lever`. -/
noncomputable def stepLengthLever (x : ℝ³) (l : ℝ) (p point outward : ℝ³) : ℝ :=
  if l ≤ 1e-6 then 0
  else if 0 < max (-(1 / 2)) (min (⟪p, point - x⟫ / l) (1 / 2)) * ⟪p, outward⟫ then
    max (-(1 / 2)) (min (⟪p, point - x⟫ / l) (1 / 2)) * ⟪p, outward⟫
  else 0

/-- **The row of a touch**, at the cells `cells`. The engine computes it as `step_make_row`. -/
noncomputable def stepMakeRow {κ : Type*} (touch : ContactTouch κ) (cells : κ → StepCell)
    (wallCompliance contactCompliance recovery : ℝ) : ContactRow κ where
  first := touch.first
  second := touch.second
  lower := 0
  upper := ⊤
  offset := if -recovery < touch.separation then touch.separation else -recovery
  compliance :=
    if touch.separation < -recovery then
      stepCompliance touch.second wallCompliance contactCompliance * recovery / -touch.separation
    else stepCompliance touch.second wallCompliance contactCompliance
  firstLinear := -touch.normal
  firstLever :=
    stepLengthLever (cells touch.first).x (cells touch.first).l (cells touch.first).p
      (touch.point - (cells touch.first).r • touch.normal) touch.normal
  firstAngular := -torqueArm (touch.point - (cells touch.first).x) touch.normal
  secondLinear :=
    match touch.second with
    | none => 0
    | some _ => touch.normal
  secondLever :=
    match touch.second with
    | none => 0
    | some s =>
      stepLengthLever (cells s).x (cells s).l (cells s).p
        (touch.point + (touch.separation + (cells s).r) • touch.normal) (-touch.normal)
  secondAngular :=
    match touch.second with
    | none => 0
    | some s => torqueArm (touch.point - (cells s).x) touch.normal

/-- **The row of a link group along one axis.** The engine computes it as `step_link_rows`. -/
noncomputable def stepLinkRows {κ : Type*} (link : ContactLink κ) (cells : κ → StepCell)
    (axis : Fin 3) : ContactRow κ where
  first := link.slot
  second := none
  lower := link.lower
  upper := (-link.lower : ℝ)
  firstLinear := -EuclideanSpace.single axis (1 : ℝ)
  firstLever := 0
  firstAngular :=
    -torqueArm ((1 / 2 * link.pole * (cells link.slot).l) • (cells link.slot).p)
      (EuclideanSpace.single axis (1 : ℝ))
  offset :=
    ⟪EuclideanSpace.single axis (1 : ℝ),
      link.point - ((cells link.slot).x
        + (1 / 2 * link.pole * (cells link.slot).l) • (cells link.slot).p)⟫
  secondLinear := 0
  secondLever := 0
  secondAngular := 0
  compliance := link.compliance

/-- **The data of a link group**, as the host fills them where it prepares a step: the
compliance `1 / (n k)` and the lower bound `-n s`. The host makes no rows for a group of no
strength. -/
noncomputable def contactLink {κ : Type*} (group : LinkGroup) (point : ℝ³) (slot : κ)
    (pole : ℝ) : ContactLink κ where
  point := point
  slot := slot
  pole := pole
  compliance := 1 / (group.n * group.k)
  lower := -group.n * group.s

/-- **What resists a cell, as mobilities.** The engine holds it as `ContactBodyData`. -/
structure ContactBody where
  /-- `p`, the axis of the cell -/
  axis : ℝ³
  /-- `t`, the velocity per unit force across the axis -/
  translational : ℝ
  /-- `w`, what the velocity per unit force along the axis adds to that across it -/
  axialTranslational : ℝ
  /-- `τ`, the angular velocity per unit torque across the axis -/
  transverse : ℝ
  /-- `α`, the angular velocity per unit torque about the axis -/
  axial : ℝ
  /-- `ρ`, the nominal elongation rate -/
  nominal : ℝ
  /-- the velocity the cell has without contact -/
  driftLinear : ℝ³
  /-- the angular velocity the cell has without contact -/
  driftAngular : ℝ³
  /-- `e`, how fast the cell's length yields per unit of its axial load -/
  elastic : ℝ
  /-- the load the cell's compression holds as the substep begins -/
  held : ℝ

namespace ContactBody

/-- **The velocity a force gives a cell**, `t F + w ⟪p, F⟫ p`. -/
noncomputable def moved (body : ContactBody) (F : ℝ³) : ℝ³ :=
  body.translational • F + (body.axialTranslational * ⟪body.axis, F⟫) • body.axis

/-- **The angular velocity a torque gives a cell**, `τ T + (α - τ) ⟪p, T⟫ p`. -/
noncomputable def turned (body : ContactBody) (T : ℝ³) : ℝ³ :=
  body.transverse • T + ((body.axial - body.transverse) * ⟪body.axis, T⟫) • body.axis

/-- **What a body must satisfy.** The conditions `validate_contact_system` places on the
mobilities of a body. -/
structure IsValid (body : ContactBody) : Prop where
  /-- a force across the axis does not move the cell against itself -/
  translational_nonneg : 0 ≤ body.translational
  /-- a force along the axis does not move the cell against itself -/
  along_nonneg : 0 ≤ body.translational + body.axialTranslational
  /-- a torque across the axis does not turn the cell against itself -/
  transverse_nonneg : 0 ≤ body.transverse
  /-- a torque about the axis does not turn the cell against itself -/
  axial_nonneg : 0 ≤ body.axial

end ContactBody

/-- **The fluid's drag on a cell**: the force per unit speed along the axis and across it, and
the torque per unit angular speed about the axis and across it. `SpheroidDrag` and `Drag` state
the numbers. -/
structure FluidDrag where
  /-- the force per unit speed along the axis -/
  along : ℝ
  /-- the force per unit speed across the axis -/
  across : ℝ
  /-- the torque per unit angular speed about the axis -/
  spin : ℝ
  /-- the torque per unit angular speed across the axis -/
  tumble : ℝ

/-- **The mobilities of a cell that fluid drags and surfaces rub**, and the velocity it has
without contact from the fluid velocity `body` holds as its drift. The engine computes it as
`step_resisted`. -/
noncomputable def stepResisted (body : ContactBody) (fluid : FluidDrag)
    (friction totalLength radius : ℝ) : ContactBody where
  axis := body.axis
  translational := 1 / (friction + fluid.across)
  axialTranslational := 1 / (friction + fluid.along) - 1 / (friction + fluid.across)
  transverse :=
    1 / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble)
  axial := 1 / (1 / 2 * friction * radius * radius + fluid.spin)
  nominal := body.nominal
  driftLinear :=
    (fluid.across / (friction + fluid.across)) • body.driftLinear
      + ((fluid.along / (friction + fluid.along) - fluid.across / (friction + fluid.across))
        * ⟪body.axis, body.driftLinear⟫) • body.axis
  driftAngular :=
    (fluid.tumble
      / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble))
      • body.driftAngular
  elastic := body.elastic
  held := body.held

/-- **The body of a cell as a substep begins.** `growthRate`, `restLength`, and `compression`
are the cell's rate, its length at rest as the step began, and its compression; `driftLinear` and
`driftAngular` are the fluid's velocity and rate of turning at the cell, zero where the step has
no velocity field. A fixed cell has no mobility and no drift. The engine computes it as
`step_bodies`. -/
noncomputable def stepBodies (cell : StepCell) (growthRate restLength compression : ℝ)
    (driftLinear driftAngular : ℝ³) (axialCompliance dt : ℝ) (fluid : FluidDrag)
    (fixed : Bool) : ContactBody :=
  if fixed = false then
    stepResisted
      { axis := cell.p
        translational := 0
        axialTranslational := 0
        transverse := 0
        axial := 0
        nominal := growthRate * restLength
        driftLinear := driftLinear
        driftAngular := driftAngular
        elastic := if 0 < dt then axialCompliance * (cell.l + compression) / dt else 0
        held :=
          if 0 < axialCompliance * (cell.l + compression) then
            compression / (axialCompliance * (cell.l + compression))
          else 0 }
      fluid 0 (cell.l + 2 * cell.r) cell.r
  else
    { axis := cell.p
      translational := 0
      axialTranslational := 0
      transverse := 0
      axial := 0
      nominal := growthRate * restLength
      driftLinear := 0
      driftAngular := 0
      elastic := if 0 < dt then axialCompliance * (cell.l + compression) / dt else 0
      held :=
        if 0 < axialCompliance * (cell.l + compression) then
          compression / (axialCompliance * (cell.l + compression))
        else 0 }

/-- **What a set of multipliers does to one cell.** The engine holds it as `ContactResponse`. -/
structure ContactResponse where
  /-- the velocity of the cell -/
  linear : ℝ³
  /-- the rate at which the cell's length changes -/
  lengthRate : ℝ
  /-- the angular velocity of the cell -/
  rotation : ℝ³
  /-- the axial load on the cell -/
  load : ℝ

namespace ContactRow

variable {κ : Type*} [DecidableEq κ] (row : ContactRow κ) (b : κ)

/-- **The force of a row on cell `b`** per unit multiplier: the row's entry of `J` at the
velocity of the cell. -/
def linearOn : ℝ³ :=
  (if row.first = b then row.firstLinear else 0)
    + (if row.second = some b then row.secondLinear else 0)

/-- **The torque of a row on cell `b`** per unit multiplier: the row's entry of `J` at the
angular velocity of the cell. -/
def angularOn : ℝ³ :=
  (if row.first = b then row.firstAngular else 0)
    + (if row.second = some b then row.secondAngular else 0)

/-- **The lever of a row on cell `b`**: the row's entry of `Λ`. -/
def leverOn : ℝ :=
  (if row.first = b then row.firstLever else 0)
    + (if row.second = some b then row.secondLever else 0)

end ContactRow

section Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- **The force of the rows on cell `b`**, `Σ_j g_j J_jb`. -/
noncomputable def contactForce (rows : ι → ContactRow κ) (g : ι → ℝ) (b : κ) : ℝ³ :=
  ∑ j, g j • (rows j).linearOn b

/-- **The torque of the rows on cell `b`.** -/
noncomputable def contactTorque (rows : ι → ContactRow κ) (g : ι → ℝ) (b : κ) : ℝ³ :=
  ∑ j, g j • (rows j).angularOn b

/-- **The axial load of the rows on cell `b`**, `Σ_j g_j Λ_jb`. -/
noncomputable def contactLoad (rows : ι → ContactRow κ) (g : ι → ℝ) (b : κ) : ℝ :=
  ∑ j, g j * (rows j).leverOn b

/-- **The response of cell `b` to the multipliers `g`**, for the growth factor `factor` of an
axial load. The engine computes it as `contact_respond_body`, which visits the rows that touch
the cell, once for each side on which they touch it. -/
noncomputable def contactRespondBody (rows : ι → ContactRow κ) (body : ContactBody)
    (factor : ℝ → ℝ) (g : ι → ℝ) (b : κ) : ContactResponse where
  linear := body.moved (contactForce rows g b) + body.driftLinear
  lengthRate :=
    (if 0 < body.nominal then body.nominal * factor (contactLoad rows g b) else body.nominal)
      - body.elastic * (contactLoad rows g b - body.held)
  rotation := body.turned (contactTorque rows g b) + body.driftAngular
  load := contactLoad rows g b

/-- **The force with which walls press on cell `b`** as a solve begins: the overlap of each of
its wall rows over the row's compliance. A wall's row has no second cell and pushes only, which
sets it apart from the row of a link of positive strength, the only links that have rows. The
engine computes it within `step_surface`. -/
noncomputable def stepPressed (rows : ι → ContactRow κ) (b : κ) : ℝ :=
  open scoped Classical in
  ∑ j, if (rows j).first = b ∧ (rows j).second = none ∧ (rows j).lower = 0 ∧ (rows j).offset < 0
    then -(rows j).offset / (rows j).compliance else 0

end Operator

/-- **The body of a cell that surfaces rub.** `body` is the body the cell has, `pressed` the force
with which walls press on it, and `driftLinear` and `driftAngular` the fluid's velocity and rate
of turning at the cell. The friction is `surfaceFriction` per unit of half the cell's length and
of pressing force. A fixed cell, and a cell that nothing presses, keep their body. The engine
computes it as `step_surface`. -/
noncomputable def stepSurface (body : ContactBody) (fluid : FluidDrag)
    (surfaceFriction pressed totalLength radius : ℝ) (driftLinear driftAngular : ℝ³)
    (fixed : Bool) : ContactBody :=
  if ¬ 0 < surfaceFriction ∨ fixed = true then body
  else if ¬ 0 < pressed then body
  else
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
      fluid (surfaceFriction * (1 / 2) * totalLength * pressed) totalLength radius

/-- **The rate at which one side of a row opens** under a cell's response. The engine computes it
as `contact_side_rate`. -/
noncomputable def contactSideRate (linear angular : ℝ³) (lever : ℝ)
    (response : ContactResponse) : ℝ :=
  ⟪linear, response.linear⟫ + ⟪angular, response.rotation⟫ - lever * response.lengthRate

/-- **The rate at which a row opens** under the responses of its cells. `contact_row_gap` and
`step_append` both form this sum. -/
noncomputable def contactRowRate {κ : Type*} (row : ContactRow κ)
    (response : κ → ContactResponse) : ℝ :=
  contactSideRate row.firstLinear row.firstAngular row.firstLever (response row.first)
    + match row.second with
      | none => 0
      | some s => contactSideRate row.secondLinear row.secondAngular row.secondLever (response s)

/-- **The gap of a row** at `multiplier`, under the responses of its cells, over a substep of
length `dt`. The engine computes it as `contact_row_gap`. -/
noncomputable def contactRowGap {κ : Type*} (row : ContactRow κ)
    (response : κ → ContactResponse) (multiplier dt : ℝ) : ℝ :=
  row.compliance * multiplier + (dt * contactRowRate row response + row.offset)

/-- **An appended row**: the row `row` of a touch at the moved cells, its offset lowered by the
closing the responses that produced the move already give it. The engine computes it as
`step_append`. -/
noncomputable def stepAppend {κ : Type*} (row : ContactRow κ) (response : κ → ContactResponse)
    (dt : ℝ) : ContactRow κ where
  firstLinear := row.firstLinear
  firstLever := row.firstLever
  firstAngular := row.firstAngular
  offset := row.offset - dt * contactRowRate row response
  secondLinear := row.secondLinear
  secondLever := row.secondLever
  secondAngular := row.secondAngular
  compliance := row.compliance
  first := row.first
  second := row.second
  lower := row.lower
  upper := row.upper

/-! ## The rows -/

section Rows

variable {κ : Type*} {x p point outward : ℝ³} {l : ℝ}

/-- A lever is not negative. -/
theorem stepLengthLever_nonneg : 0 ≤ stepLengthLever x l p point outward := by
  unfold stepLengthLever
  split_ifs with short positive
  · exact le_rfl
  · exact positive.le
  · exact le_rfl

/-- **A lever is at most one half**, for an axis and a normal no longer than unit vectors. -/
theorem stepLengthLever_le_half (norm_p : ‖p‖ ≤ 1) (norm_outward : ‖outward‖ ≤ 1) :
    stepLengthLever x l p point outward ≤ 1 / 2 := by
  unfold stepLengthLever
  split_ifs with short positive
  · norm_num
  · have clamped : |max (-(1 / 2)) (min (⟪p, point - x⟫ / l) (1 / 2))| ≤ 1 / 2 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    have aligned : |⟪p, outward⟫| ≤ 1 :=
      (abs_real_inner_le_norm p outward).trans
        ((mul_le_mul norm_p norm_outward (norm_nonneg outward) zero_le_one).trans_eq (mul_one 1))
    calc max (-(1 / 2)) (min (⟪p, point - x⟫ / l) (1 / 2)) * ⟪p, outward⟫
        ≤ |max (-(1 / 2)) (min (⟪p, point - x⟫ / l) (1 / 2)) * ⟪p, outward⟫| := le_abs_self _
      _ = |max (-(1 / 2)) (min (⟪p, point - x⟫ / l) (1 / 2))| * |⟪p, outward⟫| := abs_mul _ _
      _ ≤ 1 / 2 * 1 := mul_le_mul clamped aligned (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  · norm_num

variable {touch : ContactTouch κ} {cells : κ → StepCell}
  {wallCompliance contactCompliance recovery : ℝ}

/-- The compliance of a touch is positive where those of walls and of cells are. -/
theorem stepCompliance_pos {second : Option κ} (wall_pos : 0 < wallCompliance)
    (contact_pos : 0 < contactCompliance) :
    0 < stepCompliance second wallCompliance contactCompliance := by
  unfold stepCompliance
  split_ifs
  · exact wall_pos
  · exact contact_pos

/-- **A contact pushes and never pulls**: its lower bound is zero. -/
theorem stepMakeRow_lower :
    (stepMakeRow touch cells wallCompliance contactCompliance recovery).lower = 0 :=
  rfl

/-- **Nothing limits how hard a contact pushes**: its upper bound is infinite. -/
theorem stepMakeRow_upper :
    (stepMakeRow touch cells wallCompliance contactCompliance recovery).upper = ⊤ :=
  rfl

/-- **The offset of a contact is its separation, held to the recovery limit.** -/
theorem stepMakeRow_offset :
    (stepMakeRow touch cells wallCompliance contactCompliance recovery).offset =
      max touch.separation (-recovery) := by
  change (if -recovery < touch.separation then touch.separation else -recovery) = _
  split_ifs with shallow
  · exact (max_eq_left shallow.le).symm
  · exact (max_eq_right (not_lt.mp shallow)).symm

/-- **Every contact is a spring**: its compliance is positive, however deep it is. -/
theorem stepMakeRow_compliance_pos (wall_pos : 0 < wallCompliance)
    (contact_pos : 0 < contactCompliance) (recovery_pos : 0 < recovery) :
    0 < (stepMakeRow touch cells wallCompliance contactCompliance recovery).compliance := by
  have compliance_pos := stepCompliance_pos (second := touch.second) wall_pos contact_pos
  change 0 < (if touch.separation < -recovery then
    stepCompliance touch.second wallCompliance contactCompliance * recovery / -touch.separation
    else stepCompliance touch.second wallCompliance contactCompliance)
  split_ifs with deep
  · exact div_pos (mul_pos compliance_pos recovery_pos) (by linarith)
  · exact compliance_pos

/-- **The recovery limit leaves the force of an overlap as it is.** The offset of a contact over
its compliance is the separation over the compliance of the touch, however deep the contact. -/
theorem stepMakeRow_offset_div_compliance (recovery_pos : 0 < recovery) :
    (stepMakeRow touch cells wallCompliance contactCompliance recovery).offset
        / (stepMakeRow touch cells wallCompliance contactCompliance recovery).compliance =
      touch.separation / stepCompliance touch.second wallCompliance contactCompliance := by
  change (if -recovery < touch.separation then touch.separation else -recovery)
    / (if touch.separation < -recovery then
      stepCompliance touch.second wallCompliance contactCompliance * recovery / -touch.separation
      else stepCompliance touch.second wallCompliance contactCompliance) = _
  split_ifs with shallow deep deep
  · exact absurd deep (not_lt.mpr shallow.le)
  · rfl
  · rw [div_div_eq_mul_div, mul_comm _ recovery, neg_mul_neg,
      mul_div_mul_left _ _ recovery_pos.ne']
  · rw [le_antisymm (not_lt.mp shallow) (not_lt.mp deep)]

/-- **The rows of contacts pass the engine's validation**, where the compliances and the recovery
limit are not negative. -/
theorem stepMakeRow_isValid (wall_nonneg : 0 ≤ wallCompliance)
    (contact_nonneg : 0 ≤ contactCompliance) (recovery_nonneg : 0 ≤ recovery) :
    (stepMakeRow touch cells wallCompliance contactCompliance recovery).IsValid where
  compliance_nonneg := by
    have compliance_nonneg :
        0 ≤ stepCompliance touch.second wallCompliance contactCompliance := by
      unfold stepCompliance
      split_ifs
      · exact wall_nonneg
      · exact contact_nonneg
    change 0 ≤ (if touch.separation < -recovery then
      stepCompliance touch.second wallCompliance contactCompliance * recovery / -touch.separation
      else stepCompliance touch.second wallCompliance contactCompliance)
    split_ifs with deep
    · exact div_nonneg (mul_nonneg compliance_nonneg recovery_nonneg) (by linarith)
    · exact compliance_nonneg
  firstLever_nonneg := stepLengthLever_nonneg
  secondLever_nonneg := by
    change 0 ≤ (match touch.second with
      | none => 0
      | some s =>
        stepLengthLever (cells s).x (cells s).l (cells s).p
          (touch.point + (touch.separation + (cells s).r) • touch.normal) (-touch.normal))
    cases touch.second with
    | none => exact le_rfl
    | some s => exact stepLengthLever_nonneg
  lower_nonpos := le_refl (0 : EReal)
  upper_nonneg := le_top
  pushes := Or.inl rfl

variable {link : ContactLink κ} {axis : Fin 3}

/-- **The bounds of a link's row are opposite.** -/
theorem stepLinkRows_upper :
    (stepLinkRows link cells axis).upper = -(stepLinkRows link cells axis).lower := by
  change ((-link.lower : ℝ) : EReal) = -(link.lower : EReal)
  exact EReal.coe_neg link.lower

/-- **A link's row has no lever**, so its force does not enter a cell's axial load. -/
theorem stepLinkRows_lever :
    (stepLinkRows link cells axis).firstLever = 0 ∧
      (stepLinkRows link cells axis).secondLever = 0 :=
  ⟨rfl, rfl⟩

/-- **The rows of links pass the engine's validation**, where the group's compliance is not
negative and its lower bound is not positive. -/
theorem stepLinkRows_isValid (compliance_nonneg : 0 ≤ link.compliance)
    (lower_nonpos : link.lower ≤ 0) : (stepLinkRows link cells axis).IsValid where
  compliance_nonneg := compliance_nonneg
  firstLever_nonneg := le_refl (0 : ℝ)
  secondLever_nonneg := le_refl (0 : ℝ)
  lower_nonpos := by
    change (link.lower : EReal) ≤ ((0 : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.mpr lower_nonpos
  upper_nonneg := by
    change ((0 : ℝ) : EReal) ≤ ((-link.lower : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  pushes := Or.inr ⟨rfl, rfl⟩

variable {group : LinkGroup} {slot : κ} {pole : ℝ}

/-- **The host gives a link's rows the compliance of the group**, `1 / (n k)`. -/
theorem contactLink_compliance :
    (contactLink group point slot pole).compliance = group.compliance :=
  rfl

/-- **The host bounds a link's rows by the capacity of the group**, `n s`. -/
theorem contactLink_lower : (contactLink group point slot pole).lower = -group.capacity := by
  change -(group.n : ℝ) * group.s = -(group.n * group.s)
  ring

/-- **The rows of a link group pass the engine's validation.** -/
theorem stepLinkRows_contactLink_isValid :
    (stepLinkRows (contactLink group point slot pole) cells axis).IsValid := by
  apply stepLinkRows_isValid
  · exact (one_div_pos.mpr group.stiffness_pos).le
  · rw [contactLink_lower]
    exact neg_nonpos.mpr (mul_nonneg group.n_pos'.le group.s_nonneg)

variable {row : ContactRow κ} {response : κ → ContactResponse} {dt : ℝ}

/-- **Appending keeps a row valid**: only its offset changes. -/
theorem stepAppend_isValid (valid : row.IsValid) : (stepAppend row response dt).IsValid where
  compliance_nonneg := valid.compliance_nonneg
  firstLever_nonneg := valid.firstLever_nonneg
  secondLever_nonneg := valid.secondLever_nonneg
  lower_nonpos := valid.lower_nonpos
  upper_nonneg := valid.upper_nonneg
  pushes := valid.pushes

/-- **An appended row predicts the gap the move left.** Under the responses that produced the
move, and with no force of its own, its gap is the offset of the row at the moved cells. -/
theorem contactRowGap_stepAppend :
    contactRowGap (stepAppend row response dt) response 0 dt = row.offset := by
  change row.compliance * 0 + (dt * contactRowRate (stepAppend row response dt) response
    + (row.offset - dt * contactRowRate row response)) = row.offset
  have same_rate : contactRowRate (stepAppend row response dt) response =
      contactRowRate row response := rfl
  rw [same_rate]
  ring

/-- **Valid rows have a multiplier within their bounds**: no force. This is `within_bounds` of
`ContactProblem`. -/
theorem exists_within_bounds_of_isValid {ι : Type*} {rows : ι → ContactRow κ}
    (valid : ∀ j, (rows j).IsValid) :
    ∃ g : ι → ℝ, ∀ j, (rows j).lower ≤ g j ∧ g j ≤ (rows j).upper :=
  ⟨fun _ => 0, fun j => ⟨(valid j).lower_nonpos, (valid j).upper_nonneg⟩⟩

/-- **The bounds of a valid row are in order.** -/
theorem ContactRow.IsValid.lower_le_upper (valid : row.IsValid) : row.lower ≤ row.upper :=
  valid.lower_nonpos.trans valid.upper_nonneg

end Rows

/-! ## The bodies -/

section Bodies

variable {body : ContactBody} {fluid : FluidDrag} {friction totalLength radius : ℝ}

/-- **A cell that fluid drags has valid mobilities**, whatever friction is added. -/
theorem stepResisted_isValid (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across)
    (spin_pos : 0 < fluid.spin) (tumble_pos : 0 < fluid.tumble) (friction_nonneg : 0 ≤ friction) :
    (stepResisted body fluid friction totalLength radius).IsValid where
  translational_nonneg := by
    change 0 ≤ 1 / (friction + fluid.across)
    exact one_div_nonneg.mpr (by linarith)
  along_nonneg := by
    change 0 ≤ 1 / (friction + fluid.across)
      + (1 / (friction + fluid.along) - 1 / (friction + fluid.across))
    have along_nonneg : 0 ≤ 1 / (friction + fluid.along) := one_div_nonneg.mpr (by linarith)
    linarith
  transverse_nonneg := by
    change 0 ≤
      1 / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble)
    have rubbed : 0 ≤ friction * (totalLength * totalLength + 3 * radius * radius) / 12 :=
      div_nonneg (mul_nonneg friction_nonneg
        (by nlinarith [mul_self_nonneg totalLength, mul_self_nonneg radius])) (by norm_num)
    exact one_div_nonneg.mpr (by linarith)
  axial_nonneg := by
    change 0 ≤ 1 / (1 / 2 * friction * radius * radius + fluid.spin)
    have rubbed : 0 ≤ 1 / 2 * friction * radius * radius := by
      nlinarith [mul_nonneg friction_nonneg (mul_self_nonneg radius)]
    exact one_div_nonneg.mpr (by linarith)

/-- **The body of every cell is valid** as a substep begins, fixed or not. -/
theorem stepBodies_isValid {cell : StepCell} {growthRate restLength compression : ℝ}
    {driftLinear driftAngular : ℝ³} {axialCompliance dt : ℝ} {fixed : Bool}
    (along_pos : 0 < fluid.along) (across_pos : 0 < fluid.across) (spin_pos : 0 < fluid.spin)
    (tumble_pos : 0 < fluid.tumble) :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid fixed).IsValid := by
  cases fixed
  · exact stepResisted_isValid along_pos across_pos spin_pos tumble_pos le_rfl
  · exact
      { translational_nonneg := le_refl (0 : ℝ)
        along_nonneg := (add_zero (0 : ℝ)).ge
        transverse_nonneg := le_refl (0 : ℝ)
        axial_nonneg := le_refl (0 : ℝ) }

/-- **A fixed cell has no mobility**: no force moves it and no torque turns it. -/
theorem stepBodies_fixed_moved {cell : StepCell} {growthRate restLength compression : ℝ}
    {driftLinear driftAngular : ℝ³} {axialCompliance dt : ℝ} (F : ℝ³) :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid true).moved F = 0 := by
  change (0 : ℝ) • F + ((0 : ℝ) * ⟪cell.p, F⟫) • cell.p = 0
  rw [zero_smul, zero_mul, zero_smul, add_zero]

/-- **Surfaces leave the mobilities of a cell valid.** -/
theorem stepSurface_isValid {surfaceFriction pressed : ℝ} {driftLinear driftAngular : ℝ³}
    {fixed : Bool} (valid : body.IsValid) (along_pos : 0 < fluid.along)
    (across_pos : 0 < fluid.across) (spin_pos : 0 < fluid.spin) (tumble_pos : 0 < fluid.tumble)
    (totalLength_nonneg : 0 ≤ totalLength) :
    (stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
      fixed).IsValid := by
  unfold stepSurface
  split_ifs with unrubbed pressing
  · exact valid
  · have rubbing : 0 < surfaceFriction := by
      by_contra not_rubbing
      exact unrubbed (Or.inl not_rubbing)
    have half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
    exact stepResisted_isValid along_pos across_pos spin_pos tumble_pos
      (mul_nonneg (mul_nonneg (mul_nonneg rubbing.le half_nonneg) totalLength_nonneg)
        pressing.le)
  · exact valid

/-- **Walls press on a cell and never pull**, where every row is valid. -/
theorem stepPressed_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq κ] {rows : ι → ContactRow κ}
    (valid : ∀ j, (rows j).IsValid) (b : κ) : 0 ≤ stepPressed rows b := by
  unfold stepPressed
  apply Finset.sum_nonneg
  intro j _
  split_ifs with pressing
  · exact div_nonneg (neg_nonneg.mpr pressing.2.2.2.le) (valid j).compliance_nonneg
  · exact le_rfl

end Bodies

/-! ## The separation -/

namespace ContactBody

variable (body : ContactBody)

/-- The power of a force against the velocity another gives. -/
theorem inner_moved (F' F : ℝ³) :
    ⟪F', body.moved F⟫ = body.translational * ⟪F', F⟫
      + body.axialTranslational * (⟪body.axis, F'⟫ * ⟪body.axis, F⟫) := by
  unfold moved
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm body.axis F']
  ring

/-- The power of a torque against the angular velocity another gives. -/
theorem inner_turned (T' T : ℝ³) :
    ⟪T', body.turned T⟫ = body.transverse * ⟪T', T⟫
      + (body.axial - body.transverse) * (⟪body.axis, T'⟫ * ⟪body.axis, T⟫) := by
  unfold turned
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm body.axis T']
  ring

/-- **The mobility of a cell is symmetric** in its forces. -/
theorem inner_moved_comm (F' F : ℝ³) : ⟪F', body.moved F⟫ = ⟪F, body.moved F'⟫ := by
  rw [inner_moved, inner_moved, real_inner_comm F F']
  ring

/-- **The mobility of a cell is symmetric** in its torques. -/
theorem inner_turned_comm (T' T : ℝ³) : ⟪T', body.turned T⟫ = ⟪T, body.turned T'⟫ := by
  rw [inner_turned, inner_turned, real_inner_comm T T']
  ring

/-- A form `c ‖F‖² + d ⟪a, F⟫²` is not negative where `c` and `c + d` are not and `a` is no
longer than a unit vector. -/
private theorem axial_form_nonneg {a F : ℝ³} {c d : ℝ} (norm_a : ‖a‖ ≤ 1) (c_nonneg : 0 ≤ c)
    (sum_nonneg : 0 ≤ c + d) : 0 ≤ c * ⟪F, F⟫ + d * (⟪a, F⟫ * ⟪a, F⟫) := by
  have aligned : |⟪a, F⟫| ≤ ‖F‖ :=
    (abs_real_inner_le_norm a F).trans
      (mul_le_of_le_one_left (norm_nonneg F) norm_a)
  have square_le : ⟪a, F⟫ * ⟪a, F⟫ ≤ ⟪F, F⟫ := by
    rw [real_inner_self_eq_norm_sq, ← abs_mul_abs_self ⟪a, F⟫, sq]
    exact mul_self_le_mul_self (abs_nonneg _) aligned
  have across := mul_nonneg c_nonneg (sub_nonneg.mpr square_le)
  have along := mul_nonneg sum_nonneg (mul_self_nonneg ⟪a, F⟫)
  linarith

variable {body}

/-- **A force never moves a cell against itself**, where the cell's mobilities are valid and its
axis is no longer than a unit vector. -/
theorem inner_moved_self_nonneg (valid : body.IsValid) (norm_axis : ‖body.axis‖ ≤ 1) (F : ℝ³) :
    0 ≤ ⟪F, body.moved F⟫ := by
  rw [inner_moved]
  exact axial_form_nonneg norm_axis valid.translational_nonneg valid.along_nonneg

/-- **A torque never turns a cell against itself**, where the cell's mobilities are valid and its
axis is no longer than a unit vector. -/
theorem inner_turned_self_nonneg (valid : body.IsValid) (norm_axis : ‖body.axis‖ ≤ 1) (T : ℝ³) :
    0 ≤ ⟪T, body.turned T⟫ := by
  rw [inner_turned]
  exact axial_form_nonneg norm_axis valid.transverse_nonneg
    (by linarith [valid.axial_nonneg])

end ContactBody

section Separation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (rows : ι → ContactRow κ) (bodies : κ → ContactBody)

/-- **The separation**, `(S g)_j`: the rate at which row `j` opens under the motion the
multipliers `g` give the cells, scatter, mobility, and gather. -/
noncomputable def separationRate (g : ι → ℝ) (j : ι) : ℝ :=
  ∑ b, (⟪(rows j).linearOn b, (bodies b).moved (contactForce rows g b)⟫
    + ⟪(rows j).angularOn b, (bodies b).turned (contactTorque rows g b)⟫)

/-- **The rate at which a row opens with no force**, under the motion its cells have without
contact. -/
noncomputable def driftRate (row : ContactRow κ) : ℝ :=
  ∑ b, (⟪row.linearOn b, (bodies b).driftLinear⟫ + ⟪row.angularOn b, (bodies b).driftAngular⟫)

omit [Fintype ι] in
/-- **A row gathers from the cells it touches.** The rate at which a row opens is the sum over
the cells of what each side on that cell contributes. -/
theorem contactRowRate_eq_sum (row : ContactRow κ) (response : κ → ContactResponse) :
    contactRowRate row response =
      ∑ b, (⟪row.linearOn b, (response b).linear⟫ + ⟪row.angularOn b, (response b).rotation⟫
        - row.leverOn b * (response b).lengthRate) := by
  have sides : ∀ b, ⟪row.linearOn b, (response b).linear⟫
      + ⟪row.angularOn b, (response b).rotation⟫ - row.leverOn b * (response b).lengthRate =
      (if row.first = b then
        contactSideRate row.firstLinear row.firstAngular row.firstLever (response b) else 0)
      + (if row.second = some b then
        contactSideRate row.secondLinear row.secondAngular row.secondLever (response b)
        else 0) := by
    intro b
    unfold ContactRow.linearOn ContactRow.angularOn ContactRow.leverOn contactSideRate
    split_ifs <;> simp only [inner_add_left, inner_zero_left, add_zero, zero_add, zero_mul] <;>
      ring
  rw [Finset.sum_congr rfl fun b _ => sides b, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  unfold contactRowRate
  congr 1
  cases row.second with
  | none => simp
  | some s => simp [Finset.sum_ite_eq]

/-- **Scatter, mobility, gather.** The work of the multipliers `g'` against the separation of `g`
is the power of the forces and torques of `g'` against the motion those of `g` give the cells:
the form `g' · Jᵀ M J g`. -/
theorem sum_mul_separationRate (g' g : ι → ℝ) :
    ∑ j, g' j * separationRate rows bodies g j =
      ∑ b, (⟪contactForce rows g' b, (bodies b).moved (contactForce rows g b)⟫
        + ⟪contactTorque rows g' b, (bodies b).turned (contactTorque rows g b)⟫) := by
  unfold separationRate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show contactForce rows g' b = ∑ j, g' j • (rows j).linearOn b from rfl,
    show contactTorque rows g' b = ∑ j, g' j • (rows j).angularOn b from rfl,
    sum_inner, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_left]
  ring

/-- **The separation is symmetric**, whatever the mobilities are. -/
theorem sum_mul_separationRate_comm (g' g : ι → ℝ) :
    ∑ j, g' j * separationRate rows bodies g j = ∑ j, g j * separationRate rows bodies g' j := by
  rw [sum_mul_separationRate, sum_mul_separationRate]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(bodies b).inner_moved_comm, (bodies b).inner_turned_comm]

/-- **Forces never bring the cells closer together**: the separation is positive semidefinite,
where the mobilities of every cell are valid and its axis is no longer than a unit vector. -/
theorem sum_mul_separationRate_self_nonneg (valid : ∀ b, (bodies b).IsValid)
    (norm_axis : ∀ b, ‖(bodies b).axis‖ ≤ 1) (g : ι → ℝ) :
    0 ≤ ∑ j, g j * separationRate rows bodies g j := by
  rw [sum_mul_separationRate]
  exact Finset.sum_nonneg fun b _ =>
    add_nonneg (ContactBody.inner_moved_self_nonneg (valid b) (norm_axis b) _)
      (ContactBody.inner_turned_self_nonneg (valid b) (norm_axis b) _)

/-- **The gap the engine computes**, in the terms of `Complementarity`: the offset, the
separation the forces produce, the motion the cells have without contact, what the change of
their lengths closes, and what the row's spring allows. -/
theorem contactRowGap_eq (factor : ℝ → ℝ) (g : ι → ℝ) (dt : ℝ) (j : ι) :
    contactRowGap (rows j) (fun b => contactRespondBody rows (bodies b) factor g b) (g j) dt =
      (rows j).offset + dt * separationRate rows bodies g j + dt * driftRate bodies (rows j)
        - dt * ∑ b, (rows j).leverOn b
          * (contactRespondBody rows (bodies b) factor g b).lengthRate
        + (rows j).compliance * g j := by
  have rate : contactRowRate (rows j) (fun b => contactRespondBody rows (bodies b) factor g b) =
      separationRate rows bodies g j + driftRate bodies (rows j)
        - ∑ b, (rows j).leverOn b
          * (contactRespondBody rows (bodies b) factor g b).lengthRate := by
    rw [contactRowRate_eq_sum]
    unfold separationRate driftRate
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have linear : (contactRespondBody rows (bodies b) factor g b).linear =
        (bodies b).moved (contactForce rows g b) + (bodies b).driftLinear := rfl
    have rotation : (contactRespondBody rows (bodies b) factor g b).rotation =
        (bodies b).turned (contactTorque rows g b) + (bodies b).driftAngular := rfl
    rw [linear, rotation, inner_add_right, inner_add_right]
    ring
  unfold contactRowGap
  rw [rate]
  ring

end Separation

end MicroSimulator

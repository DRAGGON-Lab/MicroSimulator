module

public import MicroSimulator.Flow.Kernels.Drift.Advance.Contract
public import Oracle.Flow.Drift.Rates
/-!
# The fixture of the drift advance

`drift_advance` on cases that take each of its branches: substeps set by what remains and by the
furthest move, halved on the test of the move, a turn that ends a substep on a normalized axis
that is not the start's, a negative largest turn that the kernel keeps as an invalid substep and
one it halves below zero, an axis with no direction, fixed cells, a step that is not positive,
obstacles, and solid sites and faces the kernel must not read.

The exact values are the specification over `ℚ`, with `Rat.sqrt` and `Nat.floor`, and the bounds
and the counts of roundings the specification over `Rounded`, with a root that is exact where a
correctly rounded root is. Each value of the new centers and axes carries its own count.

*The schedule.* The oracle builds each cell's schedule as the kernel does, substep by substep,
deciding each comparison of `limitOf` and `accepts` on *enclosures*: intervals that hold both
the exact value of a side and the value the kernel computes, from the bound and the count of
roundings of each operand and one rounding of each operation, with the root of a lower and an
upper bound taken to `2⁻⁴⁰`. A comparison is decided where the two enclosures are apart, and the
oracle refuses a case with one that is not. It requires the comparisons with zero, whether a
speed or a turning is positive and whether an axis has a direction, to be decided exactly: each
component of the vector exact or its enclosure clear of zero.

The oracle also refuses a case in which an input is not a binary32 number; in which a point the
kernel samples, at the start of a substep or at the midpoint of a trial, has a coordinate or a
corner weight that the kernel does not compute exactly; in which the counting of an output, or
of a value a comparison of the schedule reads, is unsound, a quotient or a root of a value whose
error is not relative, or a root that is not rational; in which a cell's schedule needs more than
`driftScheduleFuel` substeps or halvings; and `caseJson` refuses one in which a value's path
takes more roundings than the contract allows.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine

namespace Oracle

/-- The most substeps, and the most halvings of one substep, the oracle builds a schedule of. -/
def driftScheduleFuel : ℕ := 64

/-- The unit roundoff of binary32, `2⁻²⁴`. -/
def binary32Unit : ℚ := 1 / 2 ^ 24

/-- `γ_k = k u / (1 - k u)` in binary32. -/
def binary32Gamma (k : ℕ) : ℚ := k * binary32Unit / (1 - k * binary32Unit)

/-- An enclosure: an interval that holds the exact value and the kernel's. -/
structure Span where
  /-- the lower end -/
  lo : ℚ
  /-- the upper end -/
  hi : ℚ

namespace Span

/-- The error the count of a value allows, `γ_k B`, zero where it is exact. -/
def error (a : Rounded) : ℚ := if a.exact then 0 else binary32Gamma a.roundings * a.bound

/-- The enclosure of a counted value. -/
def of (a : Rounded) : Span := ⟨a.value - error a, a.value + error a⟩

/-- An enclosure widened by one rounding. -/
def rounded (s : Span) : Span :=
  ⟨s.lo - binary32Unit * |s.lo|, s.hi + binary32Unit * |s.hi|⟩

/-- The enclosure of a rounded product. -/
def mul (a b : Span) : Span :=
  let ends := [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi]
  rounded ⟨ends.foldl min (a.lo * b.lo), ends.foldl max (a.lo * b.lo)⟩

/-- The enclosure of a rounded quotient by a positive enclosure. -/
def div (a b : Span) : Option Span :=
  if 0 < b.lo then
    let ends := [a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi]
    some (rounded ⟨ends.foldl min (a.lo / b.lo), ends.foldl max (a.lo / b.lo)⟩)
  else none

/-- A lower bound of `√x` to `2⁻⁴⁰`. -/
def sqrtBelow (x : ℚ) : ℚ :=
  if x ≤ 0 then 0 else (Nat.sqrt ⌊x * 4 ^ 40⌋₊ : ℚ) / 2 ^ 40

/-- An upper bound of `√x` to `2⁻⁴⁰`. -/
def sqrtAbove (x : ℚ) : ℚ := ((Nat.sqrt ⌈max x 0 * 4 ^ 40⌉₊ + 1 : ℕ) : ℚ) / 2 ^ 40

/-- The enclosure of a rounded root. -/
def root (s : Span) : Span := rounded ⟨sqrtBelow s.lo, sqrtAbove s.hi⟩

/-- Whether `a < b`, where the enclosures decide it. -/
def lt (a b : Span) : Option Bool :=
  if a.hi < b.lo then some true else if b.hi ≤ a.lo then some false else none

/-- Whether `a ≤ b`, where the enclosures decide it. -/
def le (a b : Span) : Option Bool :=
  if a.hi ≤ b.lo then some true else if b.hi < a.lo then some false else none

end Span

/-- The enclosure of a counted value, or the reason it is refused: a value whose counting is
unsound has no enclosure. -/
def spanOf (what : String) (a : Rounded) : Except String Span :=
  if a.sound then .ok (Span.of a) else .error s!"the counting of {what} is unsound"

/-- The enclosure of the length of a vector, the root of its dot product, or the reason it is
refused. -/
def lengthSpan (what : String) (v : Vec Rounded) : Except String Span :=
  return (← spanOf what (dot v v)).root

/-- The components of a vector. -/
def components {K : Type*} (v : Vec K) : List K := [v.x, v.y, v.z]

/-- Whether the kernel's value has the sign of the exact one, zero exactly where it is. -/
def signKnown (a : Rounded) : Bool := a.sound && (a.exact || Span.error a < |a.value|)

/-- Whether a vector is the zero vector, where the sign of each component is known. -/
def isZero (v : Vec Rounded) : Option Bool :=
  if (components v).all signKnown then some ((components v).all (·.value == 0)) else none

/-- A decision, or the reason it is refused. -/
def decided (what : String) : Option Bool → Except String Bool
  | some held => .ok held
  | none => .error s!"{what} is within rounding of its threshold"

/-- A case of the drift advance: a drift case and the largest turn of a substep. -/
structure AdvanceCase where
  /-- the grid, the field, the step, and the cells -/
  drift : DriftCase
  /-- `Θ`, the largest turn of a substep -/
  maxRotation : ℚ

namespace AdvanceCase

variable (advanceCase : AdvanceCase)

/-- The buffers of the drift advance for the case. -/
def buffers : AdvanceBuffers ℚ :=
  let rates := advanceCase.drift.ratesBuffers
  ⟨rates.centers, rates.axes, rates.fixed, rates.solid, rates.faces, rates.obstacles,
    rates.origin, advanceCase.maxRotation, rates.dt⟩

/-- The buffers in the counting arithmetic. -/
def roundedBuffers : AdvanceBuffers Rounded :=
  let b := advanceCase.buffers
  ⟨b.centers.map Rounded.input, b.axes.map Rounded.input, b.fixed, b.solid,
    b.faces.map Rounded.input, b.obstacles, fun i => Rounded.input (b.origin i),
    Rounded.input b.maxRotation, Rounded.input b.dt⟩

/-- The spacings in the counting arithmetic. -/
def roundedSpacing : Fin 3 → Rounded := fun i => Rounded.input (advanceCase.drift.spacing i)

/-- The drift's description of the grid in the counting arithmetic. -/
def roundedData : DriftData Rounded :=
  advanceCase.roundedBuffers.data advanceCase.drift.shape advanceCase.roundedSpacing

/-- The limits of a substep in the counting arithmetic. -/
def roundedLimits : Limits Rounded :=
  advanceCase.roundedBuffers.limits advanceCase.roundedSpacing

/-- Whether every point a sample at `point` reads is decided as the specification decides it. -/
def sampleDecided (point : Vec Rounded) : Bool :=
  (advanceCase.drift.samplePoints point).all advanceCase.drift.pointDecided

/-- The pieces of the specification in the counting arithmetic, for a cell of shape factor
`shape`. -/
structure Pieces where
  /-- the derivative at the start of a substep -/
  start : Carried Rounded → Derivative Rounded
  /-- the first length a limit sets -/
  candidate : Carried Rounded → Derivative Rounded → Limit → Rounded
  /-- a trial of a length -/
  trial : Carried Rounded → Derivative Rounded → Rounded → Except ℕ (Derivative Rounded)
  /-- a substep with the kernel's choices -/
  substep : Carried Rounded → Substep → Except ℕ (Carried Rounded)

/-- The pieces of the specification for a cell of shape factor `shape`. -/
def pieces (shape : Rounded) : Pieces :=
  let data := advanceCase.roundedData
  let solid := Engine.siteField data.shape advanceCase.roundedBuffers.solid
  let faces := Engine.faceField data.shape advanceCase.roundedBuffers.faces
  let limits := advanceCase.roundedLimits
  ⟨startOf Rounded.floor data solid faces limits shape,
    candidate Rounded.correctRoot limits,
    trial Rounded.floor data solid faces Rounded.correctRoot limits shape,
    substep Rounded.floor data solid faces Rounded.correctRoot limits shape⟩

/-- The limit the kernel chooses, decided on enclosures as `limitOf` decides it. -/
def chooseLimit (state : Carried Rounded) (begin : Derivative Rounded) :
    Except String (Limit × Span) := do
  let limits := advanceCase.roundedLimits
  let remaining ← spanOf "what remains" state.remaining
  let still ← decided "whether the speed is positive" (isZero begin.velocity)
  let first ← if still then pure (Limit.remaining, remaining) else
    match Span.div (← spanOf "the furthest move" limits.distance)
        (← lengthSpan "the speed" begin.velocity) with
    | none => throw "the speed's enclosure is not positive"
    | some quotient =>
      if ← decided "the furthest move" (Span.lt quotient remaining) then
        pure (Limit.distance, quotient)
      else pure (Limit.remaining, remaining)
  let resting ← decided "whether the turning is positive" (isZero begin.orientation)
  if resting then return first
  match Span.div (← spanOf "the largest turn" limits.rotation)
      (← lengthSpan "the turning" begin.orientation) with
  | none => throw "the turning's enclosure is not positive"
  | some quotient =>
    if ← decided "the largest turn" (Span.lt quotient first.2) then
      return (Limit.rotation, quotient)
    else return first

/-- Whether the kernel keeps a length, decided on enclosures as `accepts` decides it. -/
def chooseAccept (step : Rounded) (middle : Derivative Rounded) : Except String Bool := do
  let limits := advanceCase.roundedLimits
  let tolerance : Span := ⟨driftTolerance, driftTolerance⟩
  let length ← spanOf "a length" step
  let moved ← decided "the test of the move" (Span.le
    (Span.mul length (← lengthSpan "the speed at a midpoint" middle.velocity))
    (Span.mul (← spanOf "the furthest move" limits.distance) tolerance))
  if !moved then return false
  if !limits.rotates then return true
  decided "the test of the turn" (Span.le
    (Span.mul length (← lengthSpan "the turning at a midpoint" middle.orientation))
    (Span.mul (← spanOf "the largest turn" limits.rotation) tolerance))

/-- The checks of a trial of a length: its midpoint is decided, and whether its axis has a
direction is known. Returns whether it has none. -/
def checkTrial (state : Carried Rounded) (begin : Derivative Rounded) (step : Rounded) :
    Except String Bool := do
  let halfStep := step * Engine.half
  unless advanceCase.sampleDecided (vadd state.position (vscale begin.velocity halfStep)) do
    throw "a trial samples a point the kernel may not decide exactly"
  decided "whether a trial's axis has a direction"
    (isZero (vadd state.direction (vscale begin.orientation halfStep)))

/-- The halvings of a substep from its first length, at most `fuel` more: the count at which the
kernel keeps the length, or at which it fails. -/
def chooseHalvings (shape : Rounded) (state : Carried Rounded) (begin : Derivative Rounded) :
    ℕ → ℕ → Rounded → Except String ℕ
  | 0, _, _ => .error "a substep needs too many halvings"
  | fuel + 1, count, step => do
    unless signKnown step do
      throw "the sign of a length is not known"
    if ← advanceCase.checkTrial state begin step then return count
    match (advanceCase.pieces shape).trial state begin step with
    | .error _ => return count
    | .ok middle =>
      if ← advanceCase.chooseAccept step middle then return count
      let next := step * Engine.half
      if next.value ≤ 0 then return count + 1
      chooseHalvings shape state begin fuel (count + 1) next

/-- The schedule of a cell from what it carries, at most `fuel` more substeps. -/
def chooseSchedule (shape : Rounded) : ℕ → Carried Rounded → Except String (List Substep)
  | 0, _ => .error "a cell needs too many substeps"
  | fuel + 1, state => do
    if state.remaining.value ≤ 0 then return []
    unless advanceCase.sampleDecided state.position do
      throw "a substep starts at a point the kernel may not decide exactly"
    let p := advanceCase.pieces shape
    let begin := p.start state
    let (limit, _) ← advanceCase.chooseLimit state begin
    let halvings ← advanceCase.chooseHalvings shape state begin driftScheduleFuel 0
      (halved (p.candidate state begin limit) 0)
    let choice : Substep := ⟨limit, halvings⟩
    let step := halved (p.candidate state begin limit) halvings
    match p.trial state begin step with
    | .error _ => return [choice]
    | .ok middle =>
      if !(0 < step.value) then return [choice]
      let moved ← decided "whether a substep's axis has a direction"
        (isZero (vadd state.direction (vscale middle.orientation step)))
      if moved then return [choice]
      match p.substep state choice with
      | .error _ => return [choice]
      | .ok next => return choice :: (← chooseSchedule shape fuel next)

/-- The schedule of every cell, empty for a fixed cell. -/
def schedules : Except String (Array (List Substep)) :=
  (advanceCase.drift.cells.toArray.mapIdx fun cell c => (cell, c)).mapM fun (cell, c) =>
    if c.fixed then .ok []
    else
      let position : Vec Rounded := ⟨Rounded.input (c.position 0),
        Rounded.input (c.position 1), Rounded.input (c.position 2)⟩
      let direction : Vec Rounded := ⟨Rounded.input (c.direction 0),
        Rounded.input (c.direction 1), Rounded.input (c.direction 2)⟩
      match advanceCase.chooseSchedule
          (shapeFactor (Rounded.input c.length) (Rounded.input c.radius)) driftScheduleFuel
          ⟨position, direction, Rounded.input advanceCase.drift.dt⟩ with
      | .ok schedule => .ok schedule
      | .error reason => .error s!"cell {cell}: {reason}"

/-- The outputs in an arithmetic: the new centers, the new axes, and the status. -/
def outputs {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [LT K]
    [LE K] [BEq K] [DecidableRel (α := K) (· < ·)] [DecidableRel (α := K) (· ≤ ·)]
    [Inhabited K] (floor : K → ℕ) (root : K → K) (spacing : Fin 3 → K)
    (buffers : AdvanceBuffers K) (schedules : Array (List Substep)) :
    Array K × Array K × Array ℕ :=
  let shape := advanceCase.drift.shape
  let cells := advanceCase.drift.cells.length
  let schedule := fun cell => schedules[cell]?.getD []
  (movedCentersBuffer floor root shape spacing cells buffers schedule,
    movedAxesBuffer floor root shape spacing cells buffers schedule,
    advanceStatusBuffer floor root shape spacing cells buffers schedule)

/-- The case of the drift advance, or the reason it is refused. -/
def advanceCase' : Except String Case := do
  let name := advanceCase.drift.name
  unless advanceCase.drift.inputsExact && binary32 advanceCase.maxRotation do
    throw s!"case '{name}' has an input that is not a binary32 number"
  let schedules ← match advanceCase.schedules with
    | .ok schedules => pure schedules
    | .error reason => throw s!"case '{name}': {reason}"
  let (centers, axes, status) := advanceCase.outputs Rounded.floor Rounded.correctRoot
    advanceCase.roundedSpacing advanceCase.roundedBuffers schedules
  let (exactCenters, exactAxes, exactStatus) := advanceCase.outputs (fun q : ℚ => ⌊q⌋₊)
    Rat.sqrt advanceCase.drift.spacing advanceCase.buffers schedules
  let unsound := ((centers ++ axes).toList.zipIdx.filter fun (value, _) => !value.sound).map (·.2)
  unless unsound.isEmpty do
    throw s!"case '{name}' has values whose count is unsound: {unsound}"
  unless centers.map (·.value) == exactCenters && axes.map (·.value) == exactAxes &&
      status == exactStatus do
    throw s!"case '{name}': the counting arithmetic and ℚ disagree"
  let b := advanceCase.buffers
  let statusValues := exactStatus.map fun (n : ℕ) => (n : ℚ)
  return {
    name := name
    shape := advanceCase.drift.shape
    spacing := advanceCase.drift.spacing
    cells := advanceCase.drift.cells.length
    inputs := [("centers", rationals b.centers), ("axes", rationals b.axes),
      ("fixed_cells", mask b.fixed), ("solid", mask b.solid), ("faces", rationals b.faces),
      ("obstacles", flag b.obstacles), ("origin_x", rational (b.origin 0)),
      ("origin_y", rational (b.origin 1)), ("origin_z", rational (b.origin 2)),
      ("max_rotation", rational b.maxRotation), ("dt", rational b.dt)]
    outputs := [("moved_centers", exactCenters, centers.map (·.bound)),
      ("moved_axes", exactAxes, axes.map (·.bound)),
      ("status", statusValues, statusValues.map fun _ => 0)]
    roundings := [("moved_centers", centers.map (·.roundings)),
      ("moved_axes", axes.map (·.roundings))] }

end AdvanceCase

/-- A field of site-centered velocities that vary linearly: `u_x = c_x + B y`, `u_y = c_y + A x`,
and `u_z = c_z` at the site centers, for a grid of the given origin and spacings, given on the
faces of each component as the value at the centers on either side, which depends only on the
other coordinates. -/
def linearFlow (origin spacing : Fin 3 → ℚ) (A B : ℚ) (c : Fin 3 → ℚ) :
    Fin 3 → ℕ → ℕ → ℕ → ℚ :=
  fun component x y _ => match component with
    | 0 => c 0 + B * (origin 1 + y * spacing 1)
    | 1 => c 1 + A * (origin 0 + x * spacing 0)
    | 2 => c 2

/-- A drift along `x` that speeds up along `x`: the `x` faces hold `κ (2i - 1) / 2`, so that
the site centers hold `κ i`, with no velocity along `y` and `z`. -/
def speedingFlow (κ : ℚ) : Fin 3 → ℕ → ℕ → ℕ → ℚ :=
  fun component x _ _ => match component with
    | 0 => κ * (2 * (x : ℚ) - 1) / 2
    | _ => 0

/-- A shear that grows along `z` and carries along it: at the site centers `u_x = 16 k B y` and
`u_y = 16 k A x` on the layer `k`, for a grid whose `x` and `y` begin at `-2` with spacings of
one, and `u_z = 1/4`. -/
def growingShear (A B : ℚ) : Fin 3 → ℕ → ℕ → ℕ → ℚ :=
  fun component x y z => match component with
    | 0 => 16 * z * B * (y - 2)
    | 1 => 16 * z * A * (x - 2)
    | 2 => 1 / 4

/-- The cases of the drift advance. A rod that turns from the start of a substep normalizes its
axis twice, and the count of its path, above `19000`, allows an error of `7 · 10⁻³`. The cells of
"rod turned at the midpoint alone" start where there is no shear, so the axis at the midpoint is
the start's, exactly, and only the turn itself is rounded: that case holds the length of a turn
and the rate it is taken at to within `10⁻⁵`. -/
def advanceCases : List AdvanceCase := [
  { maxRotation := 1 / 4
    drift := {
      name := "uniform drift over substeps of the furthest move"
      shape := ⟨4, 6, 2⟩
      spacing := ![1 / 2, 1 / 2, 1]
      origin := ![0, 0, 0]
      obstacles := false
      solid := fun x y _ => x == 1 && y == 2
      velocity := linearFlow ![0, 0, 0] ![1 / 2, 1 / 2, 1] 0 0 ![0, 1 / 2, 0]
      dt := 5 / 8
      cells := [
        { position := ![1 / 2, 1, 0], length := 1, direction := ![1, 0, 0], radius := 1 / 4 },
        { position := ![1, 1 / 2, 1], length := 2, direction := ![0, 0, 2], radius := 1 / 2 },
        { position := ![3 / 4, 3 / 4, 1 / 2], length := 1, direction := ![3 / 4, 1, 0],
          radius := 1 / 4 },
        { position := ![1, 1, 1 / 2], length := 1, direction := ![0, 0, 0], radius := 1 / 4 },
        { fixed := true, position := ![1, 1, 0], length := 1, direction := ![0, 1, 0],
          radius := 1 / 4 },
        { position := ![3, 4, -1], length := 3 / 2, direction := ![0, -1, 0],
          radius := 1 / 8 }] } },
  { maxRotation := 0
    drift := {
      name := "speeding drift halved on the furthest move"
      shape := ⟨4, 3, 1⟩
      spacing := ![1, 1, 1]
      origin := ![0, 0, 0]
      obstacles := false
      solid := fun x _ _ => x == 2
      velocity := speedingFlow 2
      dt := 1
      cells := [
        { position := ![3 / 32, 1, 0], length := 1, direction := ![0, 1, 0], radius := 1 / 4 },
        { position := ![3 / 32, 1, 0], length := 1, direction := ![0, 0, 0], radius := 1 / 4 },
        { fixed := true, position := ![3 / 32, 1, 0], length := 1, direction := ![1, 0, 0],
          radius := 1 / 4 }] } },
  { maxRotation := 2
    drift := {
      name := "turning rod"
      shape := ⟨5, 5, 1⟩
      spacing := ![1, 1, 1]
      origin := ![-2, -2, 0]
      obstacles := false
      solid := fun _ _ _ => false
      velocity := linearFlow ![-2, -2, 0] ![1, 1, 1] 7 6 ![0, 0, 0]
      dt := 1 / 2
      cells := [
        { position := ![0, 0, 0], length := 1 / 8, direction := ![1, 0, 0], radius := 1 / 8 },
        { position := ![0, 1 / 64, 0], length := 1 / 8, direction := ![1, 0, 0],
          radius := 1 / 8 }] } },
  { maxRotation := 1
    drift := {
      name := "rod turned at the midpoint alone"
      shape := ⟨5, 5, 2⟩
      spacing := ![1, 1, 1]
      origin := ![-2, -2, 0]
      obstacles := false
      solid := fun _ _ _ => false
      velocity := growingShear (5 / 2) (3 / 4)
      dt := 1 / 2
      cells := [
        { position := ![0, 0, 0], length := 1 / 8, direction := ![1, 0, 0], radius := 1 / 8 },
        { position := ![0, 0, 0], length := 1 / 8, direction := ![-1, 0, 0],
          radius := 1 / 8 }] } },
  { maxRotation := 0
    drift := {
      name := "drift beside obstacles"
      shape := ⟨4, 4, 1⟩
      spacing := ![1, 1, 1]
      origin := ![0, 0, 0]
      obstacles := true
      solid := fun x y _ => x == 2 && y == 1
      velocity := linearFlow ![0, 0, 0] ![1, 1, 1] (1 / 2) 0 ![0, 0, 0]
      dt := 1 / 4
      cells := [
        { position := ![3 / 2, 1, 0], length := 1, direction := ![0, 1, 0], radius := 1 / 4 },
        { position := ![2, 1, 0], length := 1, direction := ![3 / 4, 1, 0], radius := 1 / 4 },
        { position := ![1 / 2, 5 / 2, 0], length := 2, direction := ![0, 0, 1],
          radius := 1 / 2 }] } },
  { maxRotation := -3 / 2
    drift := {
      name := "negative largest turn"
      shape := ⟨5, 5, 1⟩
      spacing := ![1, 1, 1]
      origin := ![-2, -2, 0]
      obstacles := false
      solid := fun _ _ _ => false
      velocity := linearFlow ![-2, -2, 0] ![1, 1, 1] 0 1 ![0, 0, 0]
      dt := 4
      cells := [
        { position := ![0, 0, 0], length := 1 / 8, direction := ![1, 0, 0], radius := 1 / 8 },
        { position := ![0, 0, 0], length := 0, direction := ![1, 0, 0], radius := 1 / 8 }] } },
  { maxRotation := 1 / 4
    drift := {
      name := "a step that is not positive"
      shape := ⟨4, 3, 3⟩
      spacing := ![1 / 2, 1, 1 / 4]
      origin := ![1 / 4, -1 / 2, 0]
      obstacles := true
      solid := fun x y _ => x == 1 && y == 1
      velocity := scattered 3
      dt := -1 / 4
      cells := [
        { position := ![7 / 8, 1 / 2, 1 / 8], length := 3, direction := ![0, 0, 1],
          radius := 1 / 2 },
        { position := ![1, 1, 1 / 4], length := 1, direction := ![0, 0, 0], radius := 1 / 2 },
        { fixed := true, position := ![1, 1, 1], length := 1, direction := ![1, 0, 0],
          radius := 1 / 2 }] } }]

/-- The fixture of the drift advance. -/
def advanceFixture : Fixture where
  path := "drift/drift_advance.json"
  contract := advanceContract
  cases := advanceCases.mapM AdvanceCase.advanceCase'

end Oracle

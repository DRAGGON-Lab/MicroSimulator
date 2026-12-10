module

public import MicroSimulator.Contract.Drift.Rates
public import Oracle.Drift.Cases
/-!
# The fixture of the drift rates

`drift_rates` on every drift case. The exact values are the specification over `ℚ`, with
`Rat.sqrt` and `Nat.floor`, and the bounds the specification over `Rounded`, which counts the
roundings of each value's own path.

The oracle refuses a case in which an input is not a binary32 number; in which a point a free
cell samples has a coordinate or a corner weight that the kernel does not compute exactly, so
that the kernel's branches could differ from the specification's; in which the counting of a
value is unsound, a quotient or a root of a value whose error is not relative, or a root that is
not rational; or in which a value's path takes more roundings than the contract allows.
-/

@[expose] public section

open Lean MicroSimulator MicroSimulator.Spec.Drift MicroSimulator.Contract

namespace Oracle

namespace DriftCase

variable (driftCase : DriftCase)

/-- The buffers of the drift rates for the case. -/
def ratesBuffers : RatesBuffers ℚ where
  centers := (driftCase.cells.flatMap fun cell => quad cell.position cell.length).toArray
  axes := (driftCase.cells.flatMap fun cell => quad cell.direction cell.radius).toArray
  fixed := (driftCase.cells.map (·.fixed)).toArray
  solid := Contract.siteBuffer driftCase.shape driftCase.solidSites
  faces := Contract.faceBuffer driftCase.shape driftCase.faces
  obstacles := driftCase.obstacles
  origin := driftCase.origin
  dt := driftCase.dt

/-- The buffers in the counting arithmetic. -/
def roundedBuffers : RatesBuffers Rounded :=
  let buffers := driftCase.ratesBuffers
  { buffers with
    centers := buffers.centers.map Rounded.input
    axes := buffers.axes.map Rounded.input
    faces := buffers.faces.map Rounded.input
    origin := fun i => Rounded.input (buffers.origin i)
    dt := Rounded.input buffers.dt }

/-- The drift's description of the grid in the counting arithmetic. -/
def roundedData : DriftData Rounded :=
  driftCase.roundedBuffers.data driftCase.shape fun i => Rounded.input (driftCase.spacing i)

/-- The points a sample at `point` reads: the point, and half a spacing up and down along each
axis more than one site deep, where the gradient samples. -/
def samplePoints (point : Vec Rounded) : List (Vec Rounded) :=
  let data := driftCase.roundedData
  point :: (List.finRange 3).flatMap fun axis =>
    if data.shape.dim axis = 1 then []
    else
      let halfStep := data.spacing axis * Spec.Flow.half
      [vadd point (offset axis halfStep), vsub point (offset axis halfStep)]

/-- Whether the kernel decides a point's branches as the specification does: every coordinate
and every corner weight of the point is exact. -/
def pointDecided (point : Vec Rounded) : Bool :=
  let data := driftCase.roundedData
  let axis (k : Fin 3) :=
    driftAxis Rounded.floor (point.get k) (data.origin k) (data.spacing k) (data.shape.dim k)
  (List.finRange 3).all (fun k => data.shape.dim k = 1 ||
    (axisCoordinate (point.get k) (data.origin k) (data.spacing k)).exact) &&
    (corners (axis 0) (axis 1) (axis 2)).all (·.2.exact)

/-- Whether a free cell's samples are all decided as the specification decides them. -/
def cellDecided (cell : DriftCell) : Bool :=
  let data := driftCase.roundedData
  let solid := Contract.siteField data.shape driftCase.roundedBuffers.solid
  let faces := Contract.faceField data.shape driftCase.roundedBuffers.faces
  let position : Vec Rounded :=
    ⟨Rounded.input (cell.position 0), Rounded.input (cell.position 1),
      Rounded.input (cell.position 2)⟩
  let direction : Vec Rounded :=
    ⟨Rounded.input (cell.direction 0), Rounded.input (cell.direction 1),
      Rounded.input (cell.direction 2)⟩
  let begin := start Rounded.floor data solid faces position direction
    (Rounded.input cell.length) (Rounded.input cell.radius)
  let axis := midDirection data Rounded.root direction begin
  cell.fixed || ((driftCase.samplePoints position).all driftCase.pointDecided &&
    (dot axis axis == 0 || (driftCase.samplePoints (midpoint data position begin)).all
      driftCase.pointDecided))

/-- The rates of every cell in the counting arithmetic. -/
def roundedRates : Array Rounded :=
  ratesBuffer Rounded.floor Rounded.root driftCase.shape
    (fun i => Rounded.input (driftCase.spacing i)) driftCase.cells.length
    driftCase.roundedBuffers

/-- The exact rates of every cell. -/
def exactRates : Array ℚ :=
  ratesBuffer (fun q : ℚ => ⌊q⌋₊) Rat.sqrt driftCase.shape driftCase.spacing
    driftCase.cells.length driftCase.ratesBuffers

/-- The exact status of every cell. -/
def exactStatus : Array ℚ :=
  (statusBuffer (fun q : ℚ => ⌊q⌋₊) Rat.sqrt driftCase.shape driftCase.spacing
    driftCase.cells.length driftCase.ratesBuffers).map (fun n : ℕ => (n : ℚ))

/-- Whether every input of the case is a binary32 number. -/
def inputsExact : Bool :=
  let buffers := driftCase.ratesBuffers
  (buffers.centers ++ buffers.axes ++ buffers.faces).all binary32 &&
    (List.finRange 3).all (fun i => binary32 (buffers.origin i) &&
      binary32 (driftCase.spacing i)) && binary32 buffers.dt

/-- The roundings the contract allows the rates. -/
def ratesRoundings : ℕ :=
  (ratesContract.outputs.find? (·.name == "rates")).elim 0 (·.roundings)

/-- The case of the drift rates, or the reason it is refused. -/
def ratesCase : Except String Case := do
  unless driftCase.inputsExact do
    throw s!"case '{driftCase.name}' has an input that is not a binary32 number"
  let undecided := (driftCase.cells.zipIdx.filter fun (cell, _) =>
    !driftCase.cellDecided cell).map (·.2)
  unless undecided.isEmpty do
    throw s!"case '{driftCase.name}' samples a point the kernel may not decide exactly, at \
      cells {undecided}"
  let rounded := driftCase.roundedRates
  let exact := driftCase.exactRates
  let unsound := (List.range rounded.size).filter fun k => !(rounded[k]!).sound
  unless unsound.isEmpty do
    throw s!"case '{driftCase.name}' has values whose count is unsound: {unsound}"
  let long := (List.range rounded.size).filter fun k =>
    ratesRoundings < (rounded[k]!).roundings
  unless long.isEmpty do
    throw s!"case '{driftCase.name}' has values with more roundings than the contract allows: \
      {long}"
  unless rounded.map (·.value) == exact do
    throw s!"case '{driftCase.name}': the counting arithmetic and ℚ disagree"
  let buffers := driftCase.ratesBuffers
  return {
    name := driftCase.name
    shape := driftCase.shape
    spacing := driftCase.spacing
    cells := driftCase.cells.length
    inputs := [("centers", rationals buffers.centers), ("axes", rationals buffers.axes),
      ("fixed_cells", mask buffers.fixed), ("solid", mask buffers.solid),
      ("faces", rationals buffers.faces),
      ("obstacles", rational (if buffers.obstacles then 1 else 0)),
      ("origin_x", rational (buffers.origin 0)), ("origin_y", rational (buffers.origin 1)),
      ("origin_z", rational (buffers.origin 2)), ("dt", rational buffers.dt)]
    outputs := [("rates", exact, rounded.map (·.bound)),
      ("status", driftCase.exactStatus, driftCase.exactStatus.map fun _ => 0)] }

end DriftCase

/-- The fixture of the drift rates. -/
def ratesFixture : Fixture where
  path := "drift/drift_rates.json"
  contract := ratesContract
  cases := driftCases.mapM DriftCase.ratesCase

end Oracle

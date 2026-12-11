module

public import MicroSimulator.Flow.Kernels.Resolved.PressureOperator.Contract
public import Oracle.Flow.Cases
/-!
# The fixture of the pressure operator

`pressure_operator_dot` on every flow case, on the finest level of the pressure hierarchy as
`make_pressure_levels` assembles it. A site is part of the level where a face of it carries flow.
Each face that carries flow has a positive dyadic weight, which the sites on both sides of it
share; a face at an end of the grid that carries flow, the inlet's and the outlet's, adds its
weight to the diagonal alone. The diagonal of a site of the level is the sum of the weights of
its faces that carry flow.

Every other value is one the kernel must not read or must pass over: a weight toward a face that
carries no flow or toward an end of the grid is zero or negative; a site that is not part of the
level has a diagonal that is zero or negative, and positive weights. The channel has `84` sites,
so the kernel leaves two partials, the second of a block that runs past the last site. The vector
holds bits down to `2⁻¹²` and the weights down to `2⁻¹⁰`, so the products of the operator and
of the dot round in binary32, while every exact value stays within the `2⁵³` the engine's test
reads exactly.

The oracle refuses a case whose buffers fail the conditions `IsPressureInput` of
`Flow.Kernels.Resolved.PressureOperator.Bridge`, read as the kernel reads them, or whose level has
more sites than the contract holds the kernel to.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine
open _root_.MicroSimulator.Lattice

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- The face of a site in a direction. -/
def faceIn (i : flowCase.grid.shape.Sites) (d : Direction) : flowCase.grid.shape.Faces d.1 :=
  flowCase.grid.shape.siteFace d.1 i d.2

/-- The weight of the face of a site in a direction, where it carries flow: a positive dyadic of
the face's flat index, with low bits down to `2⁻¹⁰`. -/
def faceWeight (i : flowCase.grid.shape.Sites) (d : Direction) : ℚ :=
  let k := flowCase.grid.shape.faceIndex d.1 (flowCase.faceIn i d)
  (((k * 7 + 3) % 9 + 1 : ℕ) : ℚ) / 4 + ((k % 7 + 1 : ℕ) : ℚ) / 2 ^ 10

/-- Whether a face of a site in a direction carries flow. -/
def carries (i : flowCase.grid.shape.Sites) (d : Direction) : Bool :=
  flowCase.active d.1 (flowCase.faceIn i d)

/-- Whether a site is part of the level: a face of it carries flow. -/
def inLevel (i : flowCase.grid.shape.Sites) : Bool :=
  directions.any (flowCase.carries i)

/-- The weight of a site in a direction, as the level holds it: the face's weight where the site
is part of the level, the face carries flow, and a site lies beyond it; otherwise a value the
kernel must not read, zero or negative at a site of the level and positive at any other. -/
def levelWeight (i : flowCase.grid.shape.Sites) (d : Direction) : ℚ :=
  let k := flowCase.grid.shape.siteIndex i * 3 + slot d
  if flowCase.inLevel i then
    if flowCase.carries i d && (shift i d.1 d.2).isSome then flowCase.faceWeight i d
    else -(((k % 4 : ℕ)) : ℚ) / 8
  else (((k % 7 + 1 : ℕ)) : ℚ) / 8

/-- The diagonal of a site: the sum of the weights of its faces that carry flow, and zero or
negative at a site that is not part of the level. -/
def levelDiagonal (i : flowCase.grid.shape.Sites) : ℚ :=
  if flowCase.inLevel i then
    directions.foldl (fun total d =>
      if flowCase.carries i d then total + flowCase.faceWeight i d else total) 0
  else -(((flowCase.grid.shape.siteIndex i % 3 : ℕ)) : ℚ) / 2

/-- The vector at a site: a dyadic with low bits down to `2⁻¹²`. -/
def levelInput (i : flowCase.grid.shape.Sites) : ℚ :=
  let k := flowCase.grid.shape.siteIndex i
  dyadicAt 5 k + (((k * 37 + 11) % 61 : ℕ) : ℚ) / 2 ^ 12

/-- The weights of every site along each axis in a direction, the axes in turn. -/
def weightBuffer (up : Bool) : Array ℚ :=
  (axes.flatMap fun axis => flowCase.sitesInOrder.map fun i => flowCase.levelWeight i (axis, up))
    |>.toArray

/-- The buffers of the pressure operator for the case. -/
def pressureOperatorBuffers : PressureOperatorBuffers ℚ where
  input := (flowCase.sitesInOrder.map fun i => flowCase.levelInput i).toArray
  diagonal := (flowCase.sitesInOrder.map flowCase.levelDiagonal).toArray
  lower := flowCase.weightBuffer false
  upper := flowCase.weightBuffer true

/-- The weight the operator applies, as `appliedWeight` states it, read from the buffers. -/
def appliedAt (i : flowCase.grid.shape.Sites) (d : Direction) : ℚ :=
  let buffers := flowCase.pressureOperatorBuffers
  let s := flowCase.grid.shape
  if 0 < siteField s buffers.diagonal i then
    (if 0 < buffers.weight s i d then buffers.weight s i d else 0)
  else 0

/-- The conditions of the pressure operator that the case's buffers fail, each named. -/
def pressureOperatorViolations : List String :=
  let buffers := flowCase.pressureOperatorBuffers
  let s := flowCase.grid.shape
  let count := s.siteTotal
  let sizes := if buffers.input.size = count && buffers.diagonal.size = count &&
      buffers.lower.size = 3 * count && buffers.upper.size = 3 * count then [] else
    ["buffer lengths"]
  let large := if count ≤ pressureLevelSites then [] else [s!"{count} sites"]
  let sites := flowCase.sitesInOrder.flatMap fun i =>
    let part := decide (0 < siteField s buffers.diagonal i)
    let ends := directions.filterMap fun d =>
      if (shift i d.1 d.2).isNone && part && decide (0 < buffers.weight s i d) then
        some s!"end {slot d} of {s.siteIndex i}"
      else none
    let reverses := directions.filterMap fun d =>
      match shift i d.1 d.2 with
      | some j =>
        if flowCase.appliedAt j (reverse d) = flowCase.appliedAt i d then none
        else some s!"weight {slot d} of {s.siteIndex i}"
      | none => none
    let total := directions.foldl (fun sum d => sum + flowCase.appliedAt i d) 0
    let diagonal := if part && decide (siteField s buffers.diagonal i < total) then
      [s!"diagonal of {s.siteIndex i}"] else []
    ends ++ reverses ++ diagonal
  sizes ++ large ++ flowCase.spacingViolations ++ sites

/-- The case of the pressure operator, or the conditions it fails. -/
def pressureOperatorCase : Except String Case := do
  let violations := flowCase.pressureOperatorViolations
  unless violations.isEmpty do
    throw s!"case '{flowCase.name}' fails the conditions at {violations}"
  let buffers := flowCase.pressureOperatorBuffers
  let s := flowCase.grid.shape
  let input := siteField s buffers.input
  let diagonal := siteField s buffers.diagonal
  let weight := buffers.weight s
  return {
    name := flowCase.name
    shape := s
    spacing := flowCase.grid.spacing
    inputs := [("input", rationals buffers.input), ("diagonal", rationals buffers.diagonal),
      ("lower", rationals buffers.lower), ("upper", rationals buffers.upper)]
    outputs := [
      ("output", pressureOperatorBuffer s buffers,
        siteBuffer s (pressureBound s input diagonal weight)),
      ("dot", pressureDotBuffer s buffers, #[pressureDotBound s input diagonal weight])]
    roundings := [
      ("output", siteBuffer s (pressureRoundings s diagonal weight)),
      ("dot", #[pressureDotRoundings s diagonal weight])] }

end FlowCase

/-- The fixture of the pressure operator. -/
def pressureOperatorFixture : Fixture where
  path := "flow/pressure_operator_dot.json"
  contract := pressureOperatorContract
  cases := flowCases.mapM FlowCase.pressureOperatorCase

end Oracle

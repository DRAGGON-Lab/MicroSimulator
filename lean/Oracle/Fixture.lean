module

public import Numerics.FloatingPoint.Binary
public import MicroSimulator.Engine.Contract
public import MicroSimulator.Engine.Layout
public import Mathlib.Data.Rat.Defs
public import Lean.Data.Json
/-!
# Fixtures

A fixture is a kernel contract and a few cases, written as JSON for the engine's test. A case is
a grid, the kernel's inputs, and for each output the exact value of the specification and the
bound its tolerance scales, every number an exact rational written as `p` or `p/q`. An output may
also give each value its own count of roundings, the roundings on that value's own path, which
the test uses in place of the contract's `k`, the most of any path. And it may give each value an
*allowance*, which the test adds to the tolerance `γ_k B`: the bound that the stopping test of an
iterative solve places on the error of its answer, which comes from a theorem about the residual
and not from a count of roundings.

`caseJson` checks that every case gives exactly the contract's arguments and outputs, in its
order, that no value's own count of roundings exceeds its output's `k`, and that every allowance
is given for an output, one for each value, and is not negative, so a fixture cannot drift from
its contract.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Engine

namespace Oracle

/-- An exact rational as JSON: `p` or `p/q`. -/
def rational (q : ℚ) : Json := Json.str (toString q)

/-- A buffer of rationals as JSON. -/
def rationals (values : Array ℚ) : Json := Json.arr (values.map rational)

/-- A mask as JSON, `1` where it holds. -/
def mask (values : Array Bool) : Json :=
  Json.arr (values.map fun held => Json.num (if held then 1 else 0))

/-- A scalar flag as JSON, `1` where it holds. -/
def flag (held : Bool) : Json := Json.num (if held then 1 else 0)

/-- A buffer of indices as JSON. -/
def indices (values : Array ℕ) : Json :=
  Json.arr (values.map fun (k : ℕ) => Json.num (JsonNumber.fromNat k))

/-- A dyadic value from an index and a seed, spread over `[-5/2, 5/2]` in steps of `1/8`. -/
def dyadicAt (seed k : ℕ) : ℚ := (((k * 29 + 7 + seed * 11) % 41 : ℕ) : ℚ) / 8 - 5 / 2

/-- The margin of a decision: the least distance from its threshold, relative to the
threshold, at which the engine's rounding cannot change it. -/
def decisionMargin : ℚ := 1 / 2 ^ 40

/-- Whether `x` is clear of the threshold `t` by more than the margin. -/
def clearOf (x t : ℚ) : Bool := decide (decisionMargin * |t| < |x - t|)

/-- A domain as JSON. -/
def domainJson : Domain → Json
  | .faces => "faces"
  | .sites => "sites"
  | .facesThenSites => "faces then sites"
  | .scalar => "scalar"
  | .list => "list"
  | .activeSites => "active sites"
  | .activeSlots => "active slots"
  | .cells width => Json.str s!"cells of {width}"
  | .sitesByAxis => "sites by axis"

/-- An element type as JSON. -/
def elementJson : Element → Json
  | .f32 => "f32"
  | .f64 => "f64"
  | .u8 => "u8"
  | .u32 => "u32"

/-- **A case of a fixture**: its name, the grid, the number of its active sites, the number of
cells of a kernel of cells, the kernel's inputs by argument name, each output's exact values and
bounds by output name, and, for the outputs that give them, each value's own count of roundings
and each value's allowance. -/
structure Case where
  /-- the name of the case -/
  name : String
  /-- the shape of the grid -/
  shape : Shape
  /-- the spacing of each axis -/
  spacing : Fin 3 → ℚ
  /-- the number of active sites, for a contract with a buffer over them -/
  activeCount : ℕ := 0
  /-- the number of cells, for a kernel that reads buffers of cells, and zero otherwise -/
  cells : ℕ := 0
  /-- each input, by the name of its argument -/
  inputs : List (String × Json)
  /-- each output's exact values and bounds, by the name of the output -/
  outputs : List (String × Array ℚ × Array ℚ)
  /-- each value's own count of roundings, by the name of the output, for the outputs that give
  them -/
  roundings : List (String × Array ℕ) := []
  /-- each value's allowance, added to its tolerance, by the name of the output, for the outputs
  that give them -/
  allowances : List (String × Array ℚ) := []

/-- Whether a contract has an argument or an output over the active sites. -/
def overActiveSites (contract : KernelContract) : Bool :=
  let active (domain : Domain) := domain == .activeSites || domain == .activeSlots
  contract.arguments.any (active ·.domain) || contract.outputs.any (active ·.domain)

/-- What a case's own counts of roundings fail: a count given for no output, a count for each
value not given, or a count above the output's `k`. -/
def roundingsViolations (contract : KernelContract) (fixtureCase : Case) : List String :=
  fixtureCase.roundings.flatMap fun (name, counts) =>
    match contract.outputs.find? (·.name == name),
        fixtureCase.outputs.find? (·.1 == name) with
    | some output, some (_, exact, _) =>
      (if counts.size == exact.size then [] else
        [s!"output '{name}' gives {counts.size} counts of roundings for {exact.size} values"]) ++
      ((List.range counts.size).filter fun k => output.roundings < counts[k]!).map fun k =>
        s!"value {k} of output '{name}' counts {counts[k]!} roundings, and the contract allows \
          {output.roundings}"
    | _, _ => [s!"counts of roundings are given for '{name}', which is no output"]

/-- What a case's allowances fail: an allowance given for no output, an allowance for each value
not given, or a negative allowance. -/
def allowancesViolations (contract : KernelContract) (fixtureCase : Case) : List String :=
  fixtureCase.allowances.flatMap fun (name, allowance) =>
    match contract.outputs.find? (·.name == name),
        fixtureCase.outputs.find? (·.1 == name) with
    | some _, some (_, exact, _) =>
      (if allowance.size == exact.size then [] else
        [s!"output '{name}' gives {allowance.size} allowances for {exact.size} values"]) ++
      ((List.range allowance.size).filter fun k => allowance[k]! < 0).map fun k =>
        s!"value {k} of output '{name}' has a negative allowance"
    | _, _ => [s!"allowances are given for '{name}', which is no output"]

/-- An output's exact values, bounds, and any counts of roundings and allowances as JSON. -/
def outputJson (fixtureCase : Case) (name : String) (exact bound : Array ℚ) : Json :=
  let counts := match fixtureCase.roundings.find? (·.1 == name) with
    | some (_, counts) => [("roundings", indices counts)]
    | none => []
  let allowance := match fixtureCase.allowances.find? (·.1 == name) with
    | some (_, allowance) => [("allowance", rationals allowance)]
    | none => []
  Json.mkObj ([("exact", rationals exact), ("bound", rationals bound)] ++ counts ++ allowance)

/-- A case as JSON, after checking it gives the contract's arguments and outputs in order, that
no value's own count of roundings exceeds its output's, and that its allowances fit its outputs.
The number of active sites is written for a contract with a buffer over them. -/
def caseJson (contract : KernelContract) (fixtureCase : Case) : Except String Json := do
  let given := fixtureCase.inputs.map (·.1)
  let wanted := contract.arguments.map (·.name)
  unless given == wanted do
    throw s!"case '{fixtureCase.name}' gives inputs {given}, and the contract has {wanted}"
  let givenOutputs := fixtureCase.outputs.map (·.1)
  let wantedOutputs := contract.outputs.map (·.name)
  unless givenOutputs == wantedOutputs do
    throw s!"case '{fixtureCase.name}' gives outputs {givenOutputs}, and the contract has \
      {wantedOutputs}"
  let violations := roundingsViolations contract fixtureCase ++
    allowancesViolations contract fixtureCase
  unless violations.isEmpty do
    throw s!"case '{fixtureCase.name}': {violations}"
  let active := if overActiveSites contract then
      [("active sites", Json.num fixtureCase.activeCount)]
    else []
  let cells : List (String × Json) :=
    if fixtureCase.cells = 0 then [] else [("cells", Json.num fixtureCase.cells)]
  return Json.mkObj ([
    ("name", Json.str fixtureCase.name),
    ("shape", Json.arr #[Json.num fixtureCase.shape.nx, Json.num fixtureCase.shape.ny,
      Json.num fixtureCase.shape.nz]),
    ("spacing", Json.arr #[rational (fixtureCase.spacing 0), rational (fixtureCase.spacing 1),
      rational (fixtureCase.spacing 2)])] ++ active ++ cells ++ [
    ("inputs", Json.mkObj fixtureCase.inputs),
    ("outputs", Json.mkObj (fixtureCase.outputs.map fun (name, exact, bound) =>
      (name, outputJson fixtureCase name exact bound)))])

/-- **A fixture**: the file it is written to, under `tests/spec`, its contract, and its cases,
or the reason a case could not be made. -/
structure Fixture where
  /-- the file, relative to `tests/spec` -/
  path : String
  /-- the contract -/
  contract : KernelContract
  /-- the cases -/
  cases : Except String (List Case)

/-- A fixture as JSON. -/
def Fixture.json (fixture : Fixture) : Except String Json := do
  let contract := fixture.contract
  let cases ← fixture.cases
  let casesJson ← cases.mapM (caseJson contract)
  return Json.mkObj [
    ("kernel", Json.str contract.kernel),
    ("specification", Json.str contract.specification.toString),
    ("sources", Json.arr (contract.sources.toArray.map fun source =>
      Json.mkObj [("backend", Json.str source.backend), ("file", Json.str source.file),
        ("function", Json.str source.function), ("precision", Json.num source.precision)])),
    ("arguments", Json.arr (contract.arguments.toArray.map fun argument =>
      Json.mkObj [("name", Json.str argument.name), ("domain", domainJson argument.domain),
        ("element", elementJson argument.element)])),
    ("outputs", Json.arr (contract.outputs.toArray.map fun output =>
      Json.mkObj [("name", Json.str output.name), ("domain", domainJson output.domain),
        ("roundings", Json.num output.roundings)])),
    ("cases", Json.arr casesJson.toArray)]

/-- Whether a JSON value holds no other value. -/
def isLeaf : Json → Bool
  | .arr _ | .obj _ => false
  | _ => true

/-- **A fixture as text.** Each member of an object and each element of an array begins a line,
but an array of numbers or strings, which is a buffer or a shape, is one line however long it is.
So a fixture has as many lines as it has buffers, and a change to a buffer is a change to its
line. -/
partial def render (json : Json) (indent : String := "") : String :=
  let inner := indent ++ "  "
  let block (opening closing : String) (entries : List String) : String :=
    if entries.isEmpty then opening ++ closing else
      opening ++ "\n" ++ ",\n".intercalate (entries.map (inner ++ ·)) ++ "\n" ++ indent ++ closing
  match json with
  | .arr values =>
    if values.all isLeaf then "[" ++ ", ".intercalate (values.toList.map Json.compress) ++ "]"
    else block "[" "]" (values.toList.map (render · inner))
  | .obj members =>
    block "{" "}" (members.toList.map fun (name, value) =>
      (Json.str name).compress ++ ": " ++ render value inner)
  | leaf => leaf.compress

end Oracle

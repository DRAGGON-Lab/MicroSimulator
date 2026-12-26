import Lean.Data.Json
import MicroSimulator.Cells.Division
import MicroSimulator.Cells.Reactions
import MicroSimulator.Cells.Shedding
import MicroSimulator.Flow.Resolved.System
import MicroSimulator.Flow.Resolved.WallShear
import MicroSimulator.Flow.Resolved.Walls
import MicroSimulator.Flow.Resolved.Forcing
import MicroSimulator.Flow.Resolved.PressureOperator
import MicroSimulator.Flow.Shallow.System
import MicroSimulator.Flow.Ports.Combination
import MicroSimulator.Flow.Drift.Rates
import MicroSimulator.Growth.GrowthStep
import MicroSimulator.Growth.Species
import MicroSimulator.Mechanics.Contact.Problem.Substep
import MicroSimulator.Mechanics.Links
import MicroSimulator.Transport.Scheme.LatticeStep

/-!
# Writing the worked examples

`lake exe write_examples ../tests/examples` evaluates the worked examples and writes them as JSON,
one file for each quantity, for the engine's tests to read. Each number is an exact rational, `p`
or `p/q`, except an answer that binary64 cannot hold as such a pair, which is rounded. A scale
bounds an error, and one that binary64 cannot hold as such a pair is written as a slightly larger
number that it can. A field is written by position: the sites as an array over `x`, of arrays over
`y`, of arrays over `z`, and the faces as one such array for each velocity component.
-/

open Lean MicroSimulator

/-- The file of each quantity, and its worked examples. -/
def files : List (String × List Example) := [
  ("momentum", FluidGrid.momentumExamples),
  ("divergence", FluidGrid.divergenceExamples),
  ("gradient", FluidGrid.gradientExamples),
  ("flow_equations", FluidGrid.blockExamples),
  ("flow", FluidGrid.solveExamples),
  ("wall_shear", FluidGrid.wallShearExamples),
  ("walls", FluidGrid.assemblyExamples),
  ("force", FluidGrid.forceExamples),
  ("pressure_operator", FluidGrid.pressureOperatorExamples),
  ("shallow_velocity", FluidGrid.shallowVelocityExamples),
  ("ports", FluidGrid.portExamples),
  ("drift", FluidGrid.driftExamples),
  ("contact_substep", Substep.examples),
  ("link_anchor", anchorExamples),
  ("division", divisionExamples),
  ("shedding", sheddingExamples),
  ("reactions", Reactions.examples),
  ("sharing", Reactions.sharingExamples),
  ("growth", growthExamples),
  ("dilution", dilutionExamples),
  ("crowding", crowdingExamples),
  ("transport", LatticeStep.examples)]

def number (a : ℚ) : Json := toString a

/-- The number itself where binary64 holds its two parts exactly, and otherwise the nearest multiple
of `2⁻⁴⁰`. The difference is far below what binary32 resolves, and an answer that is compared in
binary64 has to be one that it holds. -/
def answerNumber (a : ℚ) : Json :=
  if max a.num.natAbs a.den ≤ 2 ^ 53 then number a else number (round (a * 2 ^ 40) / 2 ^ 40)

/-- The number itself where binary64 holds its two parts exactly, and otherwise the next multiple of
`2⁻²⁰` above it. -/
def scaleNumber (a : ℚ) : Json :=
  if max a.num.natAbs a.den ≤ 2 ^ 53 then number a else number (⌈a * 2 ^ 20⌉ / 2 ^ 20)

def byPosition (number : ℚ → Json) {nx ny nz : ℕ} (f : Lattice nx ny nz → ℚ) : Json :=
  let each {n : ℕ} (g : Fin n → Json) : Json := .arr (Array.ofFn g)
  each fun x => each fun y => each fun z => number (f (x, y, z))

def quantity (number : ℚ → Json) {s : Shape} : Quantity s → Json
  | .number a => number a
  | .sites f => byPosition number f
  | .faces f => .mkObj [("x", byPosition number fun i => f ⟨0, i⟩),
      ("y", byPosition number fun i => f ⟨1, i⟩), ("z", byPosition number fun i => f ⟨2, i⟩)]
  | .list a => .arr (a.map number).toArray

/-- An equation, with each coefficient under the place of its unknown: the component and position of
a face, or the position of a site. -/
def equation {s : Shape} (e : Equation s) : Json :=
  let place : s.Face ⊕ s.Sites → String
    | .inl ⟨c, x, y, z⟩ => s!"{["x", "y", "z"][c]} {x} {y} {z}"
    | .inr (x, y, z) => s!"site {x} {y} {z}"
  .mkObj [("terms", .mkObj (e.terms.map fun (a, i) => (place i, number a))),
    ("right", number e.right)]

def exampleJson (e : Example) : Json := .mkObj <| ([
  ("name", e.name),
  ("shape", .arr #[e.shape.nx, e.shape.ny, e.shape.nz]),
  ("spacing", .arr (Array.ofFn fun axis => number (e.h axis))),
  ("inputs", .mkObj (e.inputs.map fun (name, q) => (name, quantity number q))),
  ("answers", .mkObj (e.answers.map fun (name, a) =>
    (name, .mkObj [("exact", quantity answerNumber a.exact),
      ("scale", quantity scaleNumber a.scale)])))]
    : List (String × Json)) ++
  if e.equations.isEmpty then [] else [("equations", .arr (e.equations.map equation).toArray)]

/-- JSON with a line for each member of an object and for each equation, so that a change to a field
changes its line. -/
partial def lines (indent : String) : Json → String
  | .obj members =>
    let entries := members.toList.map fun (name, value) =>
      s!"{indent}  {(Json.str name).compress}: {lines (indent ++ "  ") value}"
    "{\n" ++ ",\n".intercalate entries ++ "\n" ++ indent ++ "}"
  | .arr values =>
    if values[0]? matches some (Json.obj _) then
      let entries := values.toList.map (s!"{indent}  " ++ ·.compress)
      "[\n" ++ ",\n".intercalate entries ++ "\n" ++ indent ++ "]"
    else (Json.arr values).compress
  | json => json.compress

def main (arguments : List String) : IO UInt32 := do
  let [directory] := arguments
    | IO.eprintln "usage: lake exe write_examples <directory>"
      return 2
  IO.FS.createDirAll directory
  for (name, examples) in files do
    let text := ",\n".intercalate (examples.map (lines "" ∘ exampleJson))
    IO.FS.writeFile (System.FilePath.mk directory / s!"{name}.json") s!"[\n{text}\n]\n"
  return 0

import MicroSimulator.Contract.Flow
import Lean.Data.Json
import Mathlib.Data.Fin.VecNotation

/-!
# The oracle

Writes the fixtures that hold the engine's kernels to the specification. Each fixture is a JSON
file in `tests/spec/` of the repository, named for its kernel. It holds the kernel's contract and
a few cases: the inputs, in the engine's flat layout, and for every output the exact value of the
specification and the bound its tolerance scales. Every number is an exact rational, written as
`p` or `p/q`. The inputs are dyadic, so binary32 holds them exactly.

The oracle checks the conditions of each kernel before it writes a case, and refuses a case that
does not meet them, since the theorems about the specification assume them.

  `lake env lean --run Oracle/Main.lean <directory>`

writes every fixture into `<directory>`, which is `../tests/spec` from `lean/`.
-/

open Lean MicroSimulator MicroSimulator.Spec.Flow MicroSimulator.Contract
open _root_.MicroSimulator.Lattice

namespace Oracle

/-- An exact rational as JSON: `p` or `p/q`. -/
def rational (q : ℚ) : Json := Json.str (toString q)

/-- A flat buffer of rationals as JSON. -/
def rationals (values : Array ℚ) : Json := Json.arr (values.map rational)

/-- A flat mask as JSON, `1` where it holds. -/
def mask (values : Array Bool) : Json :=
  Json.arr (values.map fun held => Json.num (if held then 1 else 0))

/-- The contract as JSON. -/
def contractJson (contract : KernelContract) : List (String × Json) :=
  [("kernel", Json.str contract.kernel),
   ("specification", Json.str contract.specification),
   ("roundings", Json.num contract.roundings),
   ("sources", Json.arr (contract.sources.toArray.map fun source =>
      Json.mkObj [("backend", Json.str source.backend), ("file", Json.str source.file),
        ("function", Json.str source.function)]))]

/-- A case of a flow kernel: a grid and which of its sites are solid. -/
structure FlowCase where
  /-- the name of the case -/
  name : String
  /-- the grid -/
  grid : Grid ℚ
  /-- whether the site at `(x, y, z)` is solid -/
  solid : ℕ → ℕ → ℕ → Bool

namespace FlowCase

variable (flowCase : FlowCase)

/-- Whether the site at a coordinate is in the grid and fluid. -/
def fluidAt (x y z : ℕ) : Bool :=
  x < flowCase.grid.shape.nx && y < flowCase.grid.shape.ny && z < flowCase.grid.shape.nz &&
    !flowCase.solid x y z

/-- The site below a face of a component, along the component's axis, if it is fluid. -/
def lowerFluid (component : Fin 3) (i : flowCase.grid.shape.Faces component) : Bool :=
  let (x, y, z) := (i.1.val, i.2.1.val, i.2.2.val)
  match component with
  | 0 => x > 0 && flowCase.fluidAt (x - 1) y z
  | 1 => y > 0 && flowCase.fluidAt x (y - 1) z
  | 2 => z > 0 && flowCase.fluidAt x y (z - 1)

/-- The site above a face of a component, along the component's axis, if it is fluid. -/
def upperFluid (component : Fin 3) (i : flowCase.grid.shape.Faces component) : Bool :=
  flowCase.fluidAt i.1.val i.2.1.val i.2.2.val

/-- Whether a face lies on the boundary of the grid along its component's axis. -/
def exterior (component : Fin 3) (i : flowCase.grid.shape.Faces component) : Bool :=
  let along : ℕ := match component with
    | 0 => i.1.val
    | 1 => i.2.1.val
    | 2 => i.2.2.val
  along == 0 || along == flowCase.grid.shape.dim component

/-- The faces that exist: those beside a fluid site. -/
def present : FaceField flowCase.grid.shape Bool :=
  fun component i => flowCase.lowerFluid component i || flowCase.upperFluid component i

/-- The faces that carry flow: those between two fluid sites, and the faces of the inlet and the
outlet, at the ends of the grid along `x`, beside a fluid site. -/
def active : FaceField flowCase.grid.shape Bool :=
  fun component i =>
    (flowCase.lowerFluid component i && flowCase.upperFluid component i) ||
      (component == 0 && flowCase.exterior component i && flowCase.present component i)

/-- A dyadic value from an index, spread over `[-5/2, 5/2]`. -/
def velocityAt (k : ℕ) : ℚ := (((k * 29 + 7) % 41 : ℕ) : ℚ) / 8 - 5 / 2

/-- The hold of a direction, as a count of `1 / h²`: what the operator's own arithmetic adds to
a face's coefficient in that direction, as `Lattice.hold` states it. -/
def holdCount (component : Fin 3) (i : flowCase.grid.shape.Faces component) (d : Direction) :
    ℕ :=
  if flowCase.grid.shape.dim d.1 = 1 then 0
  else
    match shift i d.1 d.2 with
    | some j =>
      if flowCase.active component j then 0
      else if d.1 = component then 1 else if flowCase.present component j then 1 else 2
    | none => if d.1 = component then 0 else 2

/-- What the operator's own arithmetic adds to a face's coefficient. -/
def held (component : Fin 3) (i : flowCase.grid.shape.Faces component) : ℚ :=
  directions.foldl (fun total d =>
    total + (flowCase.holdCount component i d : ℚ) * flowCase.grid.inverseSpacingSquared d.1) 0

/-- The drag of a face: dyadic and not negative, except on a face that the operator's own
arithmetic holds, where it may be as low as `-1/4`, as the drag of a wall farther than the
operator's own is. -/
def dragAt (component : Fin 3) (i : flowCase.grid.shape.Faces component) : ℚ :=
  let k := flowCase.grid.shape.faceIndex component i
  let base : ℚ := (((k * 13 + 5) % 17 : ℕ) : ℚ) / 4
  if 0 < flowCase.held component i then base - 1 / 4 else base

/-- The buffers of the momentum operator for the case. The velocities are given on every face,
including those that carry no flow, so the case tests the kernel on every value it reads. -/
def momentumBuffers : MomentumBuffers ℚ where
  input := faceBuffer flowCase.grid.shape fun component i =>
    velocityAt (flowCase.grid.shape.faceIndex component i)
  active := faceBuffer flowCase.grid.shape flowCase.active
  present := faceBuffer flowCase.grid.shape flowCase.present
  faceDrag := faceBuffer flowCase.grid.shape flowCase.dragAt

/-- The faces at which a condition of the momentum operator fails: a face that carries flow but
does not exist, or whose coefficient is negative. -/
def momentumViolations : List ℕ :=
  (List.finRange 3).flatMap fun component =>
    (List.finRange (flowCase.grid.shape.faceDim component 0)).flatMap fun x =>
      (List.finRange (flowCase.grid.shape.faceDim component 1)).flatMap fun y =>
        (List.finRange (flowCase.grid.shape.faceDim component 2)).filterMap fun z =>
          let i : flowCase.grid.shape.Faces component := (x, y, z)
          let fails := flowCase.active component i &&
            (!flowCase.present component i ||
              decide (flowCase.dragAt component i + flowCase.held component i < 0))
          if fails then some (flowCase.grid.shape.faceIndex component i) else none

/-- The case of the momentum operator as JSON. -/
def momentumJson : Json :=
  let buffers := flowCase.momentumBuffers
  let shape := flowCase.grid.shape
  Json.mkObj [
    ("name", Json.str flowCase.name),
    ("shape", Json.arr #[Json.num shape.nx, Json.num shape.ny, Json.num shape.nz]),
    ("spacing", Json.arr #[rational (flowCase.grid.spacing 0), rational (flowCase.grid.spacing 1),
      rational (flowCase.grid.spacing 2)]),
    ("input", rationals buffers.input),
    ("active", mask buffers.active),
    ("exists", mask buffers.present),
    ("face_drag", rationals buffers.faceDrag),
    ("output", rationals (momentumBuffer flowCase.grid buffers)),
    ("bound", rationals (momentumBoundBuffer flowCase.grid buffers))]

end FlowCase

/-- The cases of the flow kernels: a channel with an obstacle and anisotropic spacing, a grid one
site deep, and an open cube. -/
def flowCases : List FlowCase := [
  { name := "channel with an obstacle"
    grid := { shape := ⟨6, 7, 2⟩, spacing := ![3 / 4, 5 / 4, 1 / 2] }
    solid := fun x y z => ((x == 2 || x == 3) && y == 3) || (x == 4 && y == 5 && z == 1) },
  { name := "one site deep"
    grid := { shape := ⟨5, 4, 1⟩, spacing := ![1, 1 / 2, 2] }
    solid := fun x y _ => x == 2 && y == 1 },
  { name := "open cube"
    grid := { shape := ⟨3, 3, 3⟩, spacing := ![1, 1, 1] }
    solid := fun _ _ _ => false }]

/-- The fixture of the momentum operator, or the cases that fail its conditions. -/
def momentumFixture : Except String Json := do
  for flowCase in flowCases do
    let violations := flowCase.momentumViolations
    unless violations.isEmpty do
      throw s!"case '{flowCase.name}' fails the conditions at faces {violations}"
  return Json.mkObj (contractJson momentumContract ++
    [("cases", Json.arr (flowCases.toArray.map FlowCase.momentumJson))])

/-- Every fixture, by file name. -/
def fixtures : List (String × Except String Json) :=
  [("flow/resolved_flow_momentum.json", momentumFixture)]

end Oracle

/-- Writes every fixture into the directory it is given. -/
def main (arguments : List String) : IO UInt32 := do
  let [directory] := arguments
    | IO.eprintln "usage: lake env lean --run Oracle/Main.lean <directory>"
      return 2
  for (name, fixture) in Oracle.fixtures do
    match fixture with
    | .error reason =>
      IO.eprintln s!"{name}: {reason}"
      return 1
    | .ok json =>
      let path : System.FilePath := directory / name
      if let some parent := path.parent then IO.FS.createDirAll parent
      IO.FS.writeFile path (json.pretty 100 ++ "\n")
      IO.println s!"wrote {path}"
  return 0

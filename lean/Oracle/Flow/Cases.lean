module

public import MicroSimulator.Engine.Grid
public import Oracle.Fixture
public import Mathlib.Data.Fin.VecNotation
/-!
# The cases of the flow kernels

A flow case is a grid and which of its sites are solid. From them it gives the masks the flow
kernels are handed, as the engine's assembly makes them, and dyadic values for the fields the
kernels read: velocities, drags, pressures. Dyadic values with small numerators are exact in
binary32, so a kernel is handed exactly the values the specification is evaluated on.

The three cases are a channel with an obstacle and anisotropic spacing, a grid one site deep,
and an open cube. Every flow kernel's fixture uses them.
-/

@[expose] public section

open MicroSimulator Numerics MicroSimulator.Engine
open _root_.MicroSimulator.Lattice

namespace Oracle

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

/-- The fluid sites. -/
def fluid : (flowCase.grid.shape.Sites) → Bool :=
  fun i => !flowCase.solid i.1.val i.2.1.val i.2.2.val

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

/-- The sites of the grid in ascending flat order. -/
def sitesInOrder : List flowCase.grid.shape.Sites :=
  (List.range flowCase.grid.shape.siteTotal).filterMap flowCase.grid.shape.siteAt

/-- The active sites, the fluid ones, in ascending flat order. -/
def activeSites : List flowCase.grid.shape.Sites :=
  flowCase.sitesInOrder.filter flowCase.fluid

/-- The axes whose spacing is not positive, each named. -/
def spacingViolations : List String :=
  (axes.filter fun axis => flowCase.grid.spacing axis ≤ 0).map fun axis => s!"spacing {axis}"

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

end Oracle

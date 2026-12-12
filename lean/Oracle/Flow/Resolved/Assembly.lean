module

public import MicroSimulator.Flow.Kernels.Resolved.Assembly.Contract
public import Oracle.Flow.Cases
/-!
# The fixture of the assembly of the resolved flow system

The constructor of `ResolvedFlowSystem` on two kinds of case.

*The flow cases*, with the boundary of a flow along `x`, `axisOpen`, and no stated distance of the
walls. The oracle checks that the masks the specification assembles from each case's solid sites
are the masks `FlowCase` hands every flow kernel's fixture, so those fixtures' masks are the
engine's own, and the engine's test checks that the constructor assembles them too. The drag of a
solid site is positive, which the constructor must not read, the distances of the walls are given
and not stated, which it must not read either, and the interior `x` faces at `x = 2` are opened,
which it must pass over, some of them beside a solid site.

*Walls between sites*, a channel along `x` whose solid floor and ceiling and a step in its floor
stand at stated distances, once three sites deep and once one site deep. Their distances take
every branch of the reach that a valid grid reaches: a wall before the next face, one so near
the face that it is held at `1/10`, and one on the next face, where the ceiling's distance is
zero at every other site; a wall beyond the next face, and one so far that it is held at
`3/2`; and no wall within `3/2`. They take a weight between two walls, beside one, and beside the
end of the grid, and the wall drag along a face's own axis and across it. A face whose
own center a wall passes, where the reach is `1/10` because the distance there is not positive,
lies between two fluid sites whose distances are positive, so no valid grid reaches that branch.
An exterior face along `z` is opened beside a fluid site, and one beside a solid site, which does
not carry flow.

The oracle refuses a case whose inputs the constructor or the grid's validation refuses: a drag or
an inertia that is negative, or a stated distance that is not positive at a fluid site or is
positive at a solid one; a case whose spacings are not positive, which `IsMomentumInput` of
`Flow.Kernels.Resolved.Momentum.Bridge` assumes; a case in which a reach is within `2⁻⁴⁰` of `1/10`
or `3/2`, where the engine's rounding could take the other branch; and a case whose counting of
roundings is unsound.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine
open _root_.MicroSimulator.Lattice

namespace Oracle

/-- Every face of a shape, with its component. -/
def allFaces (s : Shape) : List ((component : Fin 3) × s.Faces component) :=
  (List.finRange 3).flatMap fun component =>
    (List.finRange (s.faceDim component 0)).flatMap fun x =>
      (List.finRange (s.faceDim component 1)).flatMap fun y =>
        (List.finRange (s.faceDim component 2)).map fun z => ⟨component, (x, y, z)⟩

/-- Every site of a shape. -/
def allSites (s : Shape) : List s.Sites :=
  (List.finRange s.nx).flatMap fun x =>
    (List.finRange s.ny).flatMap fun y => (List.finRange s.nz).map fun z => (x, y, z)

/-- The decisions of the reach of a face in a direction that compare rounded values: the value
and the threshold it is compared with. -/
def reachDecisions {s : Shape} (a : Assembly ℚ s) (wd : SiteField s ℚ) (component : Fin 3)
    (i : s.Faces component) (d : Direction) : List (ℚ × ℚ) :=
  if s.dim d.1 = 1 then []
  else
    match shift i d.1 d.2 with
    | none => []
    | some j =>
      if a.conducts component j then []
      else
        let center := Assembly.faceCenter component i
        let toNext := Assembly.moved center d.1 d.2
        let here := Assembly.distanceAt wd center
        let next := Assembly.distanceAt wd toNext
        let beyond := Assembly.distanceAt wd (Assembly.moved toNext d.1 d.2)
        if ¬ (0 < here) then []
        else if next ≤ 0 then [(here / (here - next), 1 / 10)]
        else if beyond < 0 then [(1 + next / (next - beyond), 3 / 2)]
        else []

/-- What a case of the assembly fails, if anything. -/
def assemblyViolations (grid : Grid ℚ) (buffers : AssemblyBuffers ℚ) : List String :=
  let s := grid.shape
  let a := buffers.assembly s
  let decisions : List (ℚ × ℚ) := match a.wallDistance with
    | some wd => (allFaces s).flatMap fun (face : (component : Fin 3) × s.Faces component) =>
        if a.active face.1 face.2 then directions.flatMap (reachDecisions a wd face.1 face.2)
        else []
    | none => []
  let stated := match a.wallDistance with
    | some wd => (allSites s).all fun t => decide (0 < wd t) == a.fluid t
    | none => true
  let values := roundedFaceDrag grid buffers ++ roundedFluxWeight grid buffers
  [ if (List.finRange 3).all fun axis => 0 < grid.spacing axis then none
      else some "a spacing is not positive",
    if (buffers.drag ++ buffers.cellDrag ++ #[buffers.inertia]).all (0 ≤ ·) then none
      else some "a drag or the inertia is negative",
    if stated then none
      else some "a stated distance is not positive at a fluid site or is positive at a solid one",
    if decisions.all fun (value, threshold) => clearOf value threshold then none
      else some "a reach is within rounding of 1/10 or 3/2",
    if values.all (·.sound) then none
      else some "the counting of roundings is unsound" ].filterMap id

/-- A case of the assembly, or what it fails. -/
def assemblyCase (name : String) (grid : Grid ℚ) (buffers : AssemblyBuffers ℚ) :
    Except String Case := do
  let violations := assemblyViolations grid buffers
  unless violations.isEmpty do
    throw s!"case '{name}' fails: {violations}"
  let drag := roundedFaceDrag grid buffers
  let weight := roundedFluxWeight grid buffers
  let fluid := assemblyFluidBuffer grid buffers
  let present := assemblyPresentBuffer grid buffers
  let active := assemblyActiveBuffer grid buffers
  return {
    name := name
    shape := grid.shape
    spacing := grid.spacing
    inputs := [("obstacles", mask buffers.obstacles), ("stated", flag buffers.stated),
      ("wall_distance", rationals buffers.wallDistance), ("drag", rationals buffers.drag),
      ("cell_drag", rationals buffers.cellDrag), ("inertia", rational buffers.inertia),
      ("open", mask buffers.opened)]
    outputs := [
      ("fluid", fluid.map (if · then 1 else 0), maskBound fluid),
      ("exists", present.map (if · then 1 else 0), maskBound present),
      ("active", active.map (if · then 1 else 0), maskBound active),
      ("face_drag", drag.map (·.value), drag.map (·.bound)),
      ("flux_weight", weight.map (·.value), weight.map (·.bound))]
    roundings := [("face_drag", drag.map fun r => if r.exact then 0 else r.roundings),
      ("flux_weight", weight.map fun r => if r.exact then 0 else r.roundings)] }

namespace FlowCase

variable (flowCase : FlowCase)

/-- The inputs of the assembly for a flow case: its solid sites, distances that are given and not
stated, a drag at every site, solid ones included, a drag of cells, an inertia, and the boundary
of a flow along `x` with the interior `x` faces at `x = 2` opened besides. -/
def assemblyBuffers : AssemblyBuffers ℚ :=
  let s := flowCase.grid.shape
  { obstacles := siteBuffer s fun i => flowCase.solid i.1.val i.2.1.val i.2.2.val
    stated := false
    wallDistance := siteBuffer s fun i => dyadicAt 3 (s.siteIndex i)
    drag := siteBuffer s fun i => |dyadicAt 1 (s.siteIndex i)|
    cellDrag := siteBuffer s fun i => |dyadicAt 2 (s.siteIndex i)| / 4
    inertia := 3 / 4
    opened := faceBuffer s fun component i =>
      axisOpen s 0 component i || (component == 0 && Lattice.coordinate i 0 == 2) }

/-- The faces or sites at which the assembled masks differ from those of the flow case. -/
def maskMismatches : List String :=
  let s := flowCase.grid.shape
  let a := flowCase.assemblyBuffers.assembly s
  let sites := (allSites s).filterMap fun t =>
    if a.fluid t == flowCase.fluid t then none else some s!"fluid at site {s.siteIndex t}"
  let faces := (allFaces s).filterMap fun (face : (component : Fin 3) × s.Faces component) =>
    if a.present face.1 face.2 == flowCase.present face.1 face.2 &&
        a.active face.1 face.2 == flowCase.active face.1 face.2 then none
    else some s!"exists or active at face {s.faceIndex face.1 face.2}"
  sites ++ faces

/-- The case of the assembly for a flow case, or what it fails, including any mask that differs
from the one the flow case hands the other fixtures. -/
def assemblyCase : Except String Case := do
  let mismatches := flowCase.maskMismatches
  unless mismatches.isEmpty do
    throw s!"case '{flowCase.name}' assembles other masks: {mismatches}"
  Oracle.assemblyCase flowCase.name flowCase.grid flowCase.assemblyBuffers

end FlowCase

/-- A channel along `x` with walls between sites: a solid floor at `y = 0` and ceiling at the top,
and a step in the floor, the sites `x = 3, 4` at `y = 1`. The stated distances vary along `x` and
`z`, positive in the fluid and not positive in the solid. -/
def wallCase (name : String) (shape : Shape) (spacing : Fin 3 → ℚ) : Except String Case :=
  let grid : Grid ℚ := ⟨shape, spacing⟩
  let top := shape.ny - 1
  let solid (x y _ : ℕ) : Bool := y == 0 || y == top || ((x == 3 || x == 4) && y == 1)
  let distance (x y z : ℕ) : ℚ :=
    if solid x y z then
      if y == 0 then -(1 / 4 + ((x + 1) % 3 : ℕ) * 3 / 4) - z / 8
      else if y == top then -((x % 2 : ℕ) * 27 / 16)
      else -(3 / 16 + (x % 2 : ℕ) / 4)
    else if y == 1 then 1 / 16 + (x % 4 : ℕ) / 8 + z / 4
    else if y + 1 == top then 3 / 8 + (x % 3 : ℕ) / 8
    else 5 / 8 + z / 8
  let site (i : shape.Sites) : ℕ × ℕ × ℕ := (i.1.val, i.2.1.val, i.2.2.val)
  assemblyCase name grid {
    obstacles := siteBuffer shape fun i => let (x, y, z) := site i; solid x y z
    stated := true
    wallDistance := siteBuffer shape fun i => let (x, y, z) := site i; distance x y z
    drag := siteBuffer shape fun i => |dyadicAt 4 (shape.siteIndex i)| / 2
    cellDrag := siteBuffer shape fun i => |dyadicAt 5 (shape.siteIndex i)| / 8
    inertia := 1 / 2
    opened := faceBuffer shape fun component i =>
      axisOpen shape 0 component i ||
        (component == 2 && Lattice.coordinate i 2 == 0 &&
          (Lattice.coordinate i 1 == 2 || Lattice.coordinate i 1 == 0)) }

/-- The fixture of the assembly. -/
def assemblyFixture : Fixture where
  path := "flow/resolved_flow_assembly.json"
  contract := assemblyContract
  cases := do
    let flow ← flowCases.mapM FlowCase.assemblyCase
    let walls ← [wallCase "walls between sites" ⟨7, 6, 3⟩ ![1 / 2, 1, 3 / 4],
      wallCase "walls between sites, one site deep" ⟨6, 4, 1⟩ ![1, 1 / 2, 2]].mapM id
    return flow ++ walls

end Oracle

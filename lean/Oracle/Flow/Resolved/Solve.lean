module

public import MicroSimulator.Flow.Kernels.Resolved.Solve.Contract
public import Oracle.Flow.Resolved.BlockOperator
public import MicroSimulator.Flow.Kernels.Resolved.Assembly.Spec /- Assembly -/
public import Mathlib.Data.Rat.Floor /- ⌈q⌉ -/

/-!
# The fixture of the resolved solve

`resolved_flow_solve` on three grids. Two are channels one site deep, every site fluid, whose exact
answer is the discrete profile of `DiscretePoiseuille`: flow along `x` between plates across `y`,
and flow along `y` between plates across `x`, each with anisotropic spacing and no drag. The third
is a channel two sites deep with an obstacle and a porous bed, a drag that differs from site to
site, whose exact answer has no closed form: the oracle solves its system over `ℚ`. A face that
carries no flow and a solid site are given no allowance, so the answer must vanish there exactly,
as the theorems assume of it.

*The system.* The masks and the drag of every face are those of the specification of the engine's
assembly, `Flow.Kernels.Assembly`, from the solid sites, the drag of each site, and the two open
ends of the axis, so a case holds the solve and the assembly it solves at once.

The oracle checks what the theorems of `Flow.Kernels.Resolved.Solve.Bridge` assume, and refuses a
case that fails it:

* the answer is exact: its residual, `Flow.Kernels.blockResidual` with the forcing
  `Flow.Kernels.axisForce`, vanishes at every face and site, exactly over `ℚ`, and it vanishes on
  the faces that carry no flow and at the solid sites, so it is the solution,
  `isBlockSolution_of_residual_eq_zero`; the spacings, the drag of every face, the tolerance, and
  the forcing `1 / ((n + 1) h)` and its denominator are binary32 numbers, so the engine's system
  is this one;
* the lower bound `σ` of the block matrix `M = [[A, -Dᵀ], [c D, 0]]` among the fluid holds:
  `Mᵀ M - σ²` is positive definite on the faces that carry flow and the fluid sites. The velocity
  of any other face and the pressure of any other site vanish in both answers, and the rows of
  `M` there vanish on such a vector, so this is the bound `euclid_sub_le_of_stops` asks for. The
  test is elimination without pivoting in exact arithmetic, which finds every pivot positive
  exactly when a symmetric matrix is positive definite, and `σ` is the dyadic number found by
  bisection that passes;
* the denominator of `residualBound` is positive.

*An answer with no short form.* The fixture holds integers up to `2⁵³`, and the solution of a
system over `ℚ` has numerators far beyond that. The oracle writes the nearest multiple of `2⁻⁴⁰`
in its place and adds the `2⁻⁴¹` by which that may differ to the allowance.

The matrices are built from the specification: a column of the momentum matrix is
`Flow.Kernels.momentum` of the unit field of a face that carries flow, and a column of the
divergence matrix `Flow.Kernels.divergence` of it with every weight one, as `momentumMatrix_mulVec`
and `divergenceMatrix_mulVec_one` state. The drags are not negative, so the case meets
`IsMomentumInput`, as `Flow.Kernels.Resolved.Assembly.Bridge` proves of the assembly.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine
open _root_.MicroSimulator.Lattice

namespace Oracle

/-- **Whether a symmetric matrix is positive definite**: elimination without pivoting, in exact
arithmetic, finds every pivot positive. -/
def positiveDefinite (matrix : Array (Array ℚ)) : Bool := Id.run do
  let n := matrix.size
  let mut rows := matrix
  for k in [0:n] do
    let pivot := (rows[k]!)[k]!
    unless 0 < pivot do
      return false
    let pivotRow := rows[k]!
    for i in [k + 1:n] do
      let factor := (rows[i]!)[k]! / pivot
      if factor != 0 then
        rows := rows.set! i ((rows[i]!).mapIdx fun j value =>
          if k < j then value - factor * (pivotRow[j]!) else value)
  return true

/-- The product of two matrices. -/
def matrixProduct (left right : Array (Array ℚ)) : Array (Array ℚ) :=
  let columns := (right[0]?.map (·.size)).getD 0
  left.map fun row => Array.ofFn fun (j : Fin columns) =>
    (List.range row.size).foldl (fun total k => total + row[k]! * (right[k]!)[j]!) 0

/-- The transpose of a matrix with `columns` columns. -/
def matrixTranspose (matrix : Array (Array ℚ)) (columns : ℕ) : Array (Array ℚ) :=
  Array.ofFn fun (j : Fin columns) => matrix.map fun row => row[j]!

/-- A square matrix plus `c` on its diagonal. -/
def shiftDiagonal (matrix : Array (Array ℚ)) (c : ℚ) : Array (Array ℚ) :=
  matrix.mapIdx fun i row => row.mapIdx fun j value => if i = j then value + c else value

/-- **The largest dyadic constant found by bisection** that a test passes, between `low`, which
passes, and `high`. -/
def largestPassing (passes : ℚ → Bool) (low high : ℚ) : ℕ → ℚ
  | 0 => low
  | steps + 1 =>
    let middle := (low + high) / 2
    if passes middle then largestPassing passes middle high steps
    else largestPassing passes low middle steps

/-- **The smallest dyadic constant found by bisection** that a test passes, between `low` and
`high`, which passes. -/
def smallestPassing (passes : ℚ → Bool) (low high : ℚ) : ℕ → ℚ
  | 0 => high
  | steps + 1 =>
    let middle := (low + high) / 2
    if passes middle then smallestPassing passes low middle steps
    else smallestPassing passes middle high steps

/-- **A rational at or above the root of `q`**, a multiple of `2⁻⁴⁰`. -/
def sqrtAbove (q : ℚ) : ℚ :=
  let scale : ℕ := 2 ^ 40
  let n := ⌈q * (scale : ℚ) * scale⌉.toNat
  let s := Nat.sqrt n
  let above : ℕ := if s * s < n then s + 1 else s
  (above : ℚ) / scale

/-- **A dyadic rational at or above `q`**, with a numerator below `2⁵²` and a denominator at most
`2⁵³`, so that the engine's test reads it exactly. -/
def dyadicAbove (q : ℚ) : ℚ :=
  let fits (e : ℕ) : Bool := ⌈q * 2 ^ e⌉ < 2 ^ 52
  let e := ((List.range 54).reverse.find? fits).getD 0
  (⌈q * 2 ^ e⌉ : ℚ) / 2 ^ e

/-- **The solution of a linear system over `ℚ`**, by elimination with the first pivot that is not
zero, or none where a column has no pivot. -/
def solveExactly (matrix : Array (Array ℚ)) (target : Array ℚ) : Option (Array ℚ) := Id.run do
  let n := matrix.size
  let mut rows := matrix.mapIdx fun i row => row.push target[i]!
  for k in [0:n] do
    let some pivot := (List.range' k (n - k)).find? fun i => (rows[i]!)[k]! != 0
      | return none
    let lead := rows[pivot]!
    rows := rows.set! pivot rows[k]!
    let scaled := lead.map (· / lead[k]!)
    rows := rows.set! k scaled
    for i in [0:n] do
      let factor := (rows[i]!)[k]!
      if i != k && factor != 0 then
        rows := rows.set! i ((rows[i]!).mapIdx fun j value =>
          if k ≤ j then value - factor * scaled[j]! else value)
  return some (rows.map fun row => row[n]!)

/-- **The nearest multiple of `2⁻⁴⁰`**, within `2⁻⁴¹`. -/
def nearestDyadic (q : ℚ) : ℚ := (⌊q * 2 ^ 40 + 1 / 2⌋ : ℚ) / 2 ^ 40

/-- The number of bisection steps of each constant. -/
def bisectionSteps : ℕ := 16

/-- **A case of the resolved solve**: a grid and its solid sites, the drag of each site, the axis
of the flow, the axis across which the plates stand where the flow is one between two plates, and
the tolerance of the stopping test. -/
structure SolveCase where
  /-- the grid and its solid sites -/
  flowCase : FlowCase
  /-- the drag of the site at `(x, y, z)` where it is fluid -/
  drag : ℕ → ℕ → ℕ → ℚ := fun _ _ _ => 0
  /-- the axis of the flow -/
  axis : Fin 3
  /-- the axis across which two plates stand, or none for a flow with no closed form -/
  across : Option (Fin 3)
  /-- the relative tolerance `τ` of the stopping test -/
  tolerance : ℚ

/-- **An answer of a case**: the velocity of every face and the pressure of every site. -/
structure Answer (s : Shape) where
  /-- the velocity -/
  velocity : FaceField s ℚ
  /-- the pressure -/
  pressure : SiteField s ℚ

namespace SolveCase

variable (solveCase : SolveCase)

/-- The grid of the case. -/
abbrev grid : Grid ℚ := solveCase.flowCase.grid

/-- The drag of each site, zero at a solid one. -/
def siteDrag : SiteField solveCase.grid.shape ℚ :=
  fun t => if solveCase.flowCase.fluid t then solveCase.drag t.1.val t.2.1.val t.2.2.val else 0

/-- What the engine assembles the system from: the solid sites, the drag of each site, no wall
distances, no cells, no inertia, and the two open ends of the axis. -/
def assembly : Assembly ℚ solveCase.grid.shape where
  solid := fun t => !solveCase.flowCase.fluid t
  wallDistance := none
  drag := solveCase.siteDrag
  cellDrag := fun _ => 0
  inertia := 0
  opened := axisOpen solveCase.grid.shape solveCase.axis

/-- The faces that carry flow. -/
def active : FaceField solveCase.grid.shape Bool := solveCase.assembly.active

/-- The faces that exist. -/
def present : FaceField solveCase.grid.shape Bool := solveCase.assembly.present

/-- The drag of every face. -/
def faceDrag : FaceField solveCase.grid.shape ℚ :=
  Assembly.faceDrag solveCase.grid solveCase.assembly

/-- The forcing of the axis. -/
def forcing : FaceField solveCase.grid.shape ℚ :=
  axisForce solveCase.grid solveCase.active solveCase.axis

/-- The faces of the grid in flat order. -/
def faces : List ((component : Fin 3) × solveCase.grid.shape.Faces component) :=
  (List.range solveCase.grid.shape.faceTotal).filterMap solveCase.grid.shape.faceAt

/-- The faces that carry flow in flat order. -/
def activeFaces : List ((component : Fin 3) × solveCase.grid.shape.Faces component) :=
  solveCase.faces.filter fun x => solveCase.active x.1 x.2

/-- The unit field of the face of flat index `k`. -/
def unit (k : ℕ) : FaceField solveCase.grid.shape ℚ :=
  fun component i => if solveCase.grid.shape.faceIndex component i = k then 1 else 0

/-- **The momentum matrix on the faces that carry flow**, column by column from
`Flow.Kernels.momentum` of a unit field. -/
def momentumRows : Array (Array ℚ) :=
  let faces := solveCase.activeFaces.toArray
  let columns := faces.map fun x =>
    let field := solveCase.unit (solveCase.grid.shape.faceIndex x.1 x.2)
    faces.map fun y => momentum solveCase.grid field solveCase.active
      solveCase.present solveCase.faceDrag y.1 y.2
  matrixTranspose columns faces.size

/-- **The divergence matrix** from the faces that carry flow to the fluid sites, column by column
from `Flow.Kernels.divergence` of a unit field with every weight one. -/
def divergenceRows : Array (Array ℚ) :=
  let faces := solveCase.activeFaces.toArray
  let sites := solveCase.flowCase.activeSites.toArray
  let columns := faces.map fun x =>
    let field := solveCase.unit (solveCase.grid.shape.faceIndex x.1 x.2)
    sites.map fun t => divergence solveCase.grid field (fun _ _ => 1) solveCase.flowCase.fluid t
  matrixTranspose columns sites.size

/-- **The block matrix on the faces that carry flow and the fluid sites**,
`[[A, -Dᵀ], [c D, 0]]`. -/
def blockRows : Array (Array ℚ) :=
  let momentumRows := solveCase.momentumRows
  let divergenceRows := solveCase.divergenceRows
  let faces := momentumRows.size
  let sites := divergenceRows.size
  let gradientRows := (matrixTranspose divergenceRows faces).map (·.map (- ·))
  let scale := solveCase.flowCase.continuityScale
  (Array.ofFn fun (k : Fin faces) => momentumRows[k]! ++ gradientRows[k]!) ++
    Array.ofFn fun (t : Fin sites) =>
      (divergenceRows[t]!).map (scale * ·) ++ Array.replicate sites 0

/-- **The lower bound `σ` of the block matrix**, at most one, found by bisection, or the reason it
fails. -/
def lowerBound (rows : Array (Array ℚ)) : Except String ℚ := do
  let square := matrixProduct (matrixTranspose rows rows.size) rows
  let holds (c : ℚ) : Bool := positiveDefinite (shiftDiagonal square (-(c * c)))
  let σ := largestPassing holds 0 1 bisectionSteps
  unless 0 < σ && holds σ do
    throw s!"the block matrix has no positive lower bound: σ = {σ}"
  return σ

/-- **The exact answer**: the flow between two plates with no pressure, or the solution of the
block system over `ℚ`, from its matrix. -/
def exactAnswer (rows : Array (Array ℚ)) : Except String (Answer solveCase.grid.shape) := do
  let shape := solveCase.grid.shape
  if let some across := solveCase.across then
    return ⟨channelVelocity solveCase.grid solveCase.axis across, fun _ => 0⟩
  let faces := solveCase.activeFaces.toArray
  let sites := solveCase.flowCase.activeSites.toArray
  let target := (faces.map fun x => solveCase.forcing x.1 x.2) ++ Array.replicate sites.size 0
  let some solution := solveExactly rows target
    | throw "the block matrix is singular"
  let velocity := (faces.zipIdx).foldl (fun values (x, k) =>
    values.set! (shape.faceIndex x.1 x.2) solution[k]!) (Array.replicate shape.faceTotal 0)
  let pressure := (sites.zipIdx).foldl (fun values (t, k) =>
    values.set! (shape.siteIndex t) solution[faces.size + k]!) (Array.replicate shape.siteTotal 0)
  return ⟨Engine.faceField shape velocity, Engine.siteField shape pressure⟩

/-- What the exact answer fails: a face or site at which its residual does not vanish, a face
that carries no flow at which its velocity does not, or a solid site at which its pressure does
not. -/
def exactViolations (answer : Answer solveCase.grid.shape) : List String :=
  let grid := solveCase.grid
  let residual := blockResidual grid answer.velocity answer.pressure solveCase.active
    solveCase.present solveCase.faceDrag solveCase.flowCase.fluid
    solveCase.flowCase.continuityScale (fun _ _ => 1) solveCase.forcing (fun _ => 0)
  let atFaces := solveCase.faces.filterMap fun x =>
    if residual (.inl x) != 0 then some s!"residual at face {grid.shape.faceIndex x.1 x.2}"
    else if !solveCase.active x.1 x.2 && answer.velocity x.1 x.2 != 0 then
      some s!"velocity at face {grid.shape.faceIndex x.1 x.2}, which carries no flow"
    else none
  let atSites := solveCase.flowCase.sitesInOrder.filterMap fun t =>
    if residual (.inr t) != 0 then some s!"residual at site {grid.shape.siteIndex t}"
    else if !solveCase.flowCase.fluid t && answer.pressure t != 0 then
      some s!"pressure at site {grid.shape.siteIndex t}, which is solid"
    else none
  atFaces ++ atSites

/-- What the case fails of the engine's system: a drag that is negative or not a binary32 number,
or a spacing, tolerance, or forcing that is not one. -/
def systemViolations : List String :=
  let grid := solveCase.grid
  let n : ℚ := grid.shape.dim solveCase.axis
  let denominator := (n + 1) * grid.spacing solveCase.axis
  (solveCase.flowCase.sitesInOrder.filterMap fun t =>
    if 0 ≤ solveCase.siteDrag t && binary32 (solveCase.siteDrag t) then none
    else some s!"the drag of site {grid.shape.siteIndex t}") ++
  (solveCase.faces.filterMap fun x =>
    if binary32 (solveCase.faceDrag x.1 x.2) then none
    else some s!"the drag of face {grid.shape.faceIndex x.1 x.2}") ++
  ((axes.filter fun a => !(0 < grid.spacing a && binary32 (grid.spacing a))).map fun a =>
    s!"spacing {a} is not a positive binary32 number") ++
  (if binary32 solveCase.tolerance && 0 < solveCase.tolerance then []
    else ["the tolerance is not a positive binary32 number"]) ++
  (if binary32 denominator && binary32 (1 / denominator) then []
    else ["the forcing is not computed exactly in binary32"])

/-- The case of the resolved solve, or the reason the oracle refuses it. -/
def solveCaseJson : Except String Case := do
  let flowCase := solveCase.flowCase
  let grid := solveCase.grid
  let system := solveCase.systemViolations
  unless system.isEmpty do
    throw s!"case '{flowCase.name}': {system}"
  let rows := solveCase.blockRows
  let answer ← solveCase.exactAnswer rows
  let exact := solveCase.exactViolations answer
  unless exact.isEmpty do
    throw s!"case '{flowCase.name}' has no exact answer: {exact}"
  let σ ← lowerBound rows
  let velocity := faceBuffer grid.shape answer.velocity
  let pressure := siteBuffer grid.shape answer.pressure
  let lengthOf (values : Array ℚ) : ℚ :=
    sqrtAbove (values.foldl (fun total value => total + value * value) 0)
  let forceLength := lengthOf (faceBuffer grid.shape solveCase.forcing)
  let largestDrag := (faceBuffer grid.shape solveCase.faceDrag).foldl max 0
  let bounds := termBounds largestDrag flowCase.continuityScale grid.spacing
    fun a => grid.shape.dim a != 1
  let entries := grid.shape.faceTotal + grid.shape.siteTotal
  let some residual := residualBound solveCase.tolerance forceLength (lengthOf velocity)
      (lengthOf pressure) bounds σ entries
    | throw s!"case '{flowCase.name}': the bound of the residual has no positive denominator"
  let outputRounding : ℚ := 1 + 1 / 2 ^ 24
  let closed := solveCase.across.isSome
  let written := if closed then 0 else 1 / 2 ^ 41
  let allowance := dyadicAbove ((residual / σ + written) * outputRounding)
  let stated (values : Array ℚ) := if closed then values else values.map nearestDyadic
  let velocity := stated velocity
  let pressure := stated pressure
  return {
    name := flowCase.name
    shape := grid.shape
    spacing := grid.spacing
    inputs := [("fluid", mask (siteBuffer grid.shape flowCase.fluid)),
      ("drag", rationals (siteBuffer grid.shape solveCase.siteDrag)),
      ("axis", Json.num solveCase.axis.val), ("relative_tolerance", rational solveCase.tolerance)]
    outputs := [("velocity", velocity, velocity.map (|·|)),
      ("pressure", pressure, pressure.map (|·|))]
    allowances := [
      ("velocity", faceBuffer grid.shape fun component i =>
        if solveCase.active component i then allowance else 0),
      ("pressure", siteBuffer grid.shape fun t =>
        if flowCase.fluid t then allowance else 0)] }

end SolveCase

/-- The cases of the resolved solve: flow between two plates along `x` and along `y`, and flow
along `x` around an obstacle through a porous bed. -/
def solveCases : List SolveCase := [
  { flowCase :=
      { name := "flow along x between plates across y"
        grid := { shape := ⟨3, 4, 1⟩, spacing := ![1 / 2, 1 / 2, 1] }
        solid := fun _ _ _ => false }
    axis := 0
    across := some 1
    tolerance := 1 / 2 ^ 20 },
  { flowCase :=
      { name := "flow along y between plates across x"
        grid := { shape := ⟨5, 3, 1⟩, spacing := ![1 / 4, 1, 2] }
        solid := fun _ _ _ => false }
    axis := 1
    across := some 0
    tolerance := 1 / 2 ^ 20 },
  { flowCase :=
      { name := "flow around an obstacle through a porous bed"
        grid := { shape := ⟨3, 3, 2⟩, spacing := ![1 / 2, 3 / 4, 1] }
        solid := fun x y z => x == 1 && y == 1 && z == 0 }
    drag := fun x y z => ((x + 2 * y + 3 * z : ℕ) : ℚ) / 2
    axis := 0
    across := none
    tolerance := 1 / 2 ^ 20 }]

/-- The fixture of the resolved solve. -/
def solveFixture : Fixture where
  path := "flow/resolved_flow_solve.json"
  contract := solveContract
  cases := solveCases.mapM SolveCase.solveCaseJson

end Oracle

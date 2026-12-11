module

public import MicroSimulator.Contract.Flow.SolveContract
public import Oracle.Flow.BlockOperator
public import Mathlib.Data.Rat.Floor /- ⌈q⌉ -/

/-!
# The fixture of the resolved solve

`resolved_flow_solve` on two channels one site deep, every site fluid, whose exact answer is the
discrete profile of `DiscretePoiseuille`: flow along `x` between plates across `y`, and flow along
`y` between plates across `x`, each with anisotropic spacing and no drag, solved to the relative
tolerances `2⁻²⁰` and `2⁻¹⁶`. A face that carries no flow is given no allowance, so the answer
must vanish there exactly, as the theorems assume of it.

The oracle checks what the theorems of `Theory.Flow.SolveContract` assume, and refuses a case that
fails it:

* the answer is exact: the residual of `Spec.Flow.channelVelocity` with a pressure of zero,
  `Spec.Flow.blockResidual` with the forcing `Spec.Flow.axisForce`, vanishes at every face and
  site, exactly over `ℚ`, and the velocity vanishes on the faces that carry no flow, so it is the
  solution, `isBlockSolution_of_residual_eq_zero`; the spacings, the tolerance, and the forcing
  `1 / ((n + 1) h)` and its denominator are binary32 numbers, so the engine's system is this one;
* the constants hold: the momentum matrix on the faces that carry flow, less `α`, is positive
  definite, and `α < 1`, the coefficient of a face that carries no flow, whose row of the matrix is
  the identity's; `Λ² - A²` is positive definite and `1 < Λ`; and `D Dᵀ - β²` is positive
  definite, with `0 < β`. Each is tested by elimination without pivoting in exact arithmetic,
  which finds every pivot positive exactly when a symmetric matrix is positive definite, and each
  constant is the dyadic number found by bisection that passes;
* the denominator of `residualBound` is positive.

The matrices are built from the specification: a column of the momentum matrix is
`Spec.Flow.momentum` of the unit field of a face that carries flow, and a column of the divergence
matrix `Spec.Flow.divergence` of it with every weight one, as `momentumMatrix_mulVec` and
`divergenceMatrix_mulVec_one` state. Every face that carries flow exists, and the coefficient of
every face is not negative, since no face has drag, so the case meets `IsMomentumInput`.
-/

@[expose] public section

open Lean MicroSimulator MicroSimulator.Spec.Flow MicroSimulator.Contract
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

/-- The number of bisection steps of each constant. -/
def bisectionSteps : ℕ := 16

/-- **A case of the resolved solve**: a channel, the axis of the flow, the axis across which the
plates stand, and the tolerance of the stopping test. -/
structure SolveCase where
  /-- the grid and its solid sites -/
  flowCase : FlowCase
  /-- the axis of the flow -/
  axis : Fin 3
  /-- the axis across which the plates stand -/
  across : Fin 3
  /-- the relative tolerance `τ` of the stopping test -/
  tolerance : ℚ

namespace SolveCase

variable (solveCase : SolveCase)

/-- The grid of the case. -/
abbrev grid : Grid ℚ := solveCase.flowCase.grid

/-- The faces that carry flow in the system of the axis: those between two fluid sites, and
those of the axis at its two ends beside a fluid site. -/
def active : FaceField solveCase.grid.shape Bool :=
  fun component i =>
    (solveCase.flowCase.lowerFluid component i && solveCase.flowCase.upperFluid component i) ||
      (component == solveCase.axis && solveCase.flowCase.exterior component i &&
        solveCase.flowCase.present component i)

/-- No face has drag. -/
def faceDrag : FaceField solveCase.grid.shape ℚ := fun _ _ => 0

/-- The forcing of the axis. -/
def forcing : FaceField solveCase.grid.shape ℚ :=
  axisForce solveCase.grid solveCase.active solveCase.axis

/-- The exact velocity, the flow between two plates. -/
def velocity : FaceField solveCase.grid.shape ℚ :=
  channelVelocity solveCase.grid solveCase.axis solveCase.across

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
`Spec.Flow.momentum` of a unit field. -/
def momentumRows : Array (Array ℚ) :=
  let faces := solveCase.activeFaces.toArray
  let columns := faces.map fun x =>
    let field := solveCase.unit (solveCase.grid.shape.faceIndex x.1 x.2)
    faces.map fun y => momentum solveCase.grid field solveCase.active
      solveCase.flowCase.present solveCase.faceDrag y.1 y.2
  matrixTranspose columns faces.size

/-- **The divergence matrix** from the faces that carry flow to the sites, column by column from
`Spec.Flow.divergence` of a unit field with every weight one. -/
def divergenceRows : Array (Array ℚ) :=
  let faces := solveCase.activeFaces.toArray
  let sites := solveCase.flowCase.sitesInOrder.toArray
  let columns := faces.map fun x =>
    let field := solveCase.unit (solveCase.grid.shape.faceIndex x.1 x.2)
    sites.map fun t => divergence solveCase.grid field (fun _ _ => 1) solveCase.flowCase.fluid t
  matrixTranspose columns sites.size

/-- The largest row sum of the magnitudes of a matrix, an upper bound of its eigenvalues. -/
def rowBound (matrix : Array (Array ℚ)) : ℚ :=
  matrix.foldl (fun most row => max most (row.foldl (fun total x => total + |x|) 0)) 0

/-- **The constants of the case's operators**, each found by bisection, or the reason one fails. -/
def constants : Except String SolveConstants := do
  let momentumRows := solveCase.momentumRows
  let n := momentumRows.size
  let lowerHolds (c : ℚ) : Bool := c < 1 && positiveDefinite (shiftDiagonal momentumRows (-c))
  unless positiveDefinite momentumRows do
    throw "the momentum matrix is not positive definite"
  let α := largestPassing lowerHolds 0 1 bisectionSteps
  let square := matrixProduct momentumRows momentumRows
  let upperHolds (c : ℚ) : Bool :=
    1 < c && positiveDefinite (shiftDiagonal (square.map (·.map (- ·))) (c * c))
  let high := rowBound momentumRows + 2
  unless upperHolds high do
    throw "no upper bound of the momentum matrix holds"
  let Λ := smallestPassing upperHolds 1 high bisectionSteps
  let divergenceRows := solveCase.divergenceRows
  let gradientSquare := matrixProduct divergenceRows (matrixTranspose divergenceRows n)
  let gradientHolds (c : ℚ) : Bool := positiveDefinite (shiftDiagonal gradientSquare (-(c * c)))
  let β := largestPassing gradientHolds 0 (rowBound gradientSquare + 1) bisectionSteps
  unless 0 < α && 0 < β do
    throw s!"the constants are not positive: α = {α}, β = {β}"
  return ⟨α, Λ, β⟩

/-- What the exact answer fails: a face or site at which its residual does not vanish, or a face
that carries no flow at which its velocity does not. -/
def exactViolations : List String :=
  let grid := solveCase.grid
  let residual := blockResidual grid solveCase.velocity (fun _ => 0) solveCase.active
    solveCase.flowCase.present solveCase.faceDrag solveCase.flowCase.fluid
    solveCase.flowCase.continuityScale (fun _ _ => 1) solveCase.forcing (fun _ => 0)
  let atFaces := solveCase.faces.filterMap fun x =>
    if residual (.inl x) != 0 then some s!"residual at face {grid.shape.faceIndex x.1 x.2}"
    else if !solveCase.active x.1 x.2 && solveCase.velocity x.1 x.2 != 0 then
      some s!"velocity at face {grid.shape.faceIndex x.1 x.2}, which carries no flow"
    else none
  let atSites := solveCase.flowCase.sitesInOrder.filterMap fun t =>
    if residual (.inr t) != 0 then some s!"residual at site {grid.shape.siteIndex t}" else none
  atFaces ++ atSites

/-- What the case fails of the engine's system: a solid site, an axis other than `axis` and
`across` that is more than one site deep, or a spacing, tolerance, or forcing that is not a
binary32 number. -/
def systemViolations : List String :=
  let grid := solveCase.grid
  let n : ℚ := grid.shape.dim solveCase.axis
  let denominator := (n + 1) * grid.spacing solveCase.axis
  let solid := solveCase.flowCase.sitesInOrder.filter fun t => !solveCase.flowCase.fluid t
  (if solid.isEmpty then [] else ["a site is solid"]) ++
  ((axes.filter fun a => a != solveCase.axis && a != solveCase.across &&
    grid.shape.dim a != 1).map fun a => s!"axis {a} is more than one site deep") ++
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
  let exact := solveCase.exactViolations
  unless exact.isEmpty do
    throw s!"case '{flowCase.name}' has no exact answer: {exact}"
  let constants ← solveCase.constants
  let scale := flowCase.continuityScale
  let K := constants.velocityFactor scale
  let K' := constants.pressureFactor scale
  let forceLength := sqrtAbove (solveCase.faces.foldl (fun total x =>
    total + solveCase.forcing x.1 x.2 * solveCase.forcing x.1 x.2) 0)
  let velocityLength := sqrtAbove (solveCase.faces.foldl (fun total x =>
    total + solveCase.velocity x.1 x.2 * solveCase.velocity x.1 x.2) 0)
  let bounds := termBounds 0 scale grid.spacing fun a => grid.shape.dim a != 1
  let entries := grid.shape.faceTotal + grid.shape.siteTotal
  let some residual := residualBound solveCase.tolerance forceLength velocityLength 0 bounds K K'
      entries
    | throw s!"case '{flowCase.name}': the bound of the residual has no positive denominator"
  let outputRounding : ℚ := 1 + 1 / 2 ^ 24
  let velocityAllowance := dyadicAbove (K * residual * outputRounding)
  let pressureAllowance := dyadicAbove (K' * residual * outputRounding)
  let velocity := faceBuffer grid.shape solveCase.velocity
  return {
    name := flowCase.name
    shape := grid.shape
    spacing := grid.spacing
    inputs := [("fluid", mask (siteBuffer grid.shape flowCase.fluid)),
      ("drag", rationals (siteBuffer grid.shape fun _ => 0)),
      ("axis", Json.num solveCase.axis.val), ("relative_tolerance", rational solveCase.tolerance)]
    outputs := [("velocity", velocity, velocity.map (|·|)),
      ("pressure", siteBuffer grid.shape fun _ => 0, siteBuffer grid.shape fun _ => 0)]
    allowances := [
      ("velocity", faceBuffer grid.shape fun component i =>
        if solveCase.active component i then velocityAllowance else 0),
      ("pressure", siteBuffer grid.shape fun _ => pressureAllowance)] }

end SolveCase

/-- The cases of the resolved solve: flow between two plates along `x` and along `y`. -/
def solveCases : List SolveCase := [
  { flowCase :=
      { name := "flow along x between plates across y"
        grid := { shape := ⟨3, 4, 1⟩, spacing := ![1 / 2, 1 / 2, 1] }
        solid := fun _ _ _ => false }
    axis := 0
    across := 1
    tolerance := 1 / 2 ^ 20 },
  { flowCase :=
      { name := "flow along y between plates across x"
        grid := { shape := ⟨5, 3, 1⟩, spacing := ![1 / 4, 1, 2] }
        solid := fun _ _ _ => false }
    axis := 1
    across := 0
    tolerance := 1 / 2 ^ 16 }]

/-- The fixture of the resolved solve. -/
def solveFixture : Fixture where
  path := "flow/resolved_flow_solve.json"
  contract := solveContract
  cases := solveCases.mapM SolveCase.solveCaseJson

end Oracle

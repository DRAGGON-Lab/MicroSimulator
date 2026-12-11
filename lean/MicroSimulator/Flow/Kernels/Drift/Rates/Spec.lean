module

public import MicroSimulator.Engine.Grid /- FaceField, SiteField -/
public import MicroSimulator.Engine.Arithmetic /- Engine.half -/
public import Mathlib.Data.Fin.VecNotation /- ![a, b, c] -/

/-!
# The drift rates of a cell

A cell that nothing holds is carried by the flow. Before the contact solve moves the cells, the
engine asks the flow for each cell's *free motion* over a step `dt`: the velocity of its center
and the angular velocity of its axis, at the midpoint of the step. This module specifies what the
kernel must return for each cell, from what it is handed: the center and length of every cell,
its axis and radius, which cells are fixed, which sites are solid, the velocity of every face,
and the description of the grid, its shape, whether it has obstacles, its origin, its spacings,
and the step.

*Sampling.* The velocity at a point is interpolated from the velocities at the site centers, each
the mean of a site's two faces of a component, `½ (u⁻ + u⁺)`. Along each axis more than one site
deep the point's coordinate `(x - o) / h` is drawn into `[0, n - 1]`; its floor is the lower site
and the rest the weight `f` of the site above, and at the last site the axis keeps that site
alone with weight one. The weight of a corner is the product of its three axis weights, `1 - f`
below and `f` above. Where the grid has obstacles, the solid corners lose their weight, the
first corner of greatest positive weight is the *seed*, and only the corners joined to it
through faces by corners of positive weight keep theirs, each divided by the sum of those kept;
with no seed the sample is zero. The sample is the sum, over the corners of weight that is not
zero, of `w ½ (u⁻ + u⁺)` for each component. The kernel grows the joined corners by passes until
a pass adds none; each pass that adds one adds at least one of at most eight corners, so the
definition takes eight passes, which give the same corners.

*The derivative.* Along each axis more than one site deep the column `g_k` of the velocity
gradient is the central difference of the samples half a spacing up and down, times `1 / h_k`;
along an axis one site deep it is zero. From the columns and an axis `p`,

  `along = Σ_k g_k p_k`,   `across = (⟪g_0, p⟫, ⟪g_1, p⟫, ⟪g_2, p⟫)`,

the strain `½ (along + across)` and the spin `½ (along - across)`, and the axis turns at

  `spin + λ (strain - p ⟪p, strain⟫)`,

with the shape factor `λ = (a² - 1) / (a² + 1)` of the rod's aspect ratio `a = (L + 2r) / 2r`.

*The rates.* A fixed cell returns zeros. A free cell samples the derivative at its center and
axis, moves half a step to the midpoint `x + u ½dt` and the axis `p + ṗ ½dt`, which it
normalizes, and samples the derivative there. It returns the velocity at the midpoint and the
angular velocity `p × ṗ_mid` of its own axis turning at the midpoint's rate. An axis that
normalizes to zero, having no direction, returns zeros and the status `drift_degenerate_direction`.

The square root and the floor are arguments, `root` and `floor`, as the arithmetics the
definition serves do not share them: over `ℝ` they are `Real.sqrt` and `Nat.floor`, and over `ℚ`
the oracle takes `Rat.sqrt`, exact on the squares of rationals. The kernel's tests that a length
is finite have no counterpart in an ordered field, and the definition keeps only the test that it
is positive. The definition follows the kernels' order of operations, sum for sum.

`Flow.Kernels.Drift.Rates.Bridge` proves that over `ℝ` the definition is the drift of `Drift`: the
turning rate is Jeffery's, the normalization is `driftNormalized`, a step at the returned velocity
is a midpoint substep, and the angular velocity is the axis crossed with Jeffery's rate at the axis
of the midpoint. The engine
computes it as `flow_drift_rates_cell`, from `drift_axis`, `drift_velocity`, `drift_derivative`,
`drift_shape_factor`, and `drift_normalized`, run by the kernel `drift_rates` in
`cpp/metal/kernels/flow_drift.metal` and `cpp/cuda/kernels/flow_drift.cuh`, and on the CPU in
`cpp/cpu/kernels/flow_drift.hpp`.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **A vector of three components**, as the kernels' `float3`. -/
structure Vec (K : Type*) where
  /-- the `x` component -/
  x : K
  /-- the `y` component -/
  y : K
  /-- the `z` component -/
  z : K

/-- **The component of a vector along an axis.** -/
def Vec.get {K : Type*} (a : Vec K) : Fin 3 → K
  | 0 => a.x
  | 1 => a.y
  | 2 => a.z

/-- **The zero vector.** -/
instance {K : Type*} [Zero K] : Zero (Vec K) := ⟨⟨0, 0, 0⟩⟩

/-- **The drift's description of the grid and the step**, as `FlowDriftData`: the shape, whether
the grid has obstacles, the origin, the spacings, and the step. -/
structure DriftData (K : Type*) where
  /-- the number of sites along each axis -/
  shape : Shape
  /-- whether the grid has obstacles, the `w` of `shape` -/
  obstacles : Bool
  /-- the center of the first site -/
  origin : Fin 3 → K
  /-- `h`, the spacing of each axis -/
  spacing : Fin 3 → K
  /-- `dt`, the step -/
  dt : K

/-- **The status of a drift that succeeds**, `drift_ok`. -/
def driftOk : ℕ := 0

/-- **The status of an axis with no direction**, `drift_degenerate_direction`. -/
def driftDegenerateDirection : ℕ := 5

section Vectors

variable {K : Type*} [Add K] [Sub K] [Mul K]

/-- **The sum of two vectors**, component by component. -/
def vadd (a b : Vec K) : Vec K := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- **The difference of two vectors**, component by component. -/
def vsub (a b : Vec K) : Vec K := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- **A vector times a scalar**, `a * s`, component by component. -/
def vscale (a : Vec K) (s : K) : Vec K := ⟨a.x * s, a.y * s, a.z * s⟩

/-- **The dot product**, `a.x b.x + a.y b.y + a.z b.z`, summed in that order. -/
def dot (a b : Vec K) : K := a.x * b.x + a.y * b.y + a.z * b.z

/-- **The cross product**, `(a.y b.z - a.z b.y, a.z b.x - a.x b.z, a.x b.y - a.y b.x)`. -/
def cross (a b : Vec K) : Vec K :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

end Vectors

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [LT K] [LE K]
  [BEq K] [DecidableRel (α := K) (· < ·)] [DecidableRel (α := K) (· ≤ ·)]

/-- **The interpolation along one axis**, as `DriftAxis`: the lower site, the number of sites
kept, one or two, and the weight of the site above. -/
structure Axis (K : Type*) where
  /-- the lower site -/
  lower : ℕ
  /-- the number of sites kept -/
  count : ℕ
  /-- the weight of the site above -/
  fraction : K

/-- **A point's coordinate along an axis** in spacings from the first site, `(x - o) / h`. -/
def axisCoordinate (position origin spacing : K) : K :=
  (position - origin) / spacing

/-- **A coordinate drawn into `[0, top]`**, as `clamp`. -/
def clampCoordinate (coordinate top : K) : K :=
  if coordinate < 0 then 0 else if top < coordinate then top else coordinate

/-- **The interpolation along one axis**, as `drift_axis`: the one site of an axis one site deep;
otherwise the floor of the drawn-in coordinate and the rest, or the last site alone. -/
def driftAxis (floor : K → ℕ) (position origin spacing : K) (dimension : ℕ) : Axis K :=
  if dimension = 1 then ⟨0, 1, 0⟩
  else
    let coordinate :=
      clampCoordinate (axisCoordinate position origin spacing) ((dimension - 1 : ℕ) : K)
    let lower := floor coordinate
    if dimension - 1 ≤ lower then ⟨dimension - 1, 1, 0⟩
    else ⟨lower, 2, coordinate - (lower : K)⟩

/-- **The sites an axis keeps and their weights**: `1 - f` for the lower and `f` for the one
above. -/
def axisCorners (axis : Axis K) : List (ℕ × K) :=
  (List.range axis.count).map fun j => (axis.lower + j, if j = 0 then 1 - axis.fraction
    else axis.fraction)

/-- **The corners of a sample and their weights**, `w_x w_y w_z`, in the kernels' order: `x`
outermost, then `y`, then `z`. -/
def corners (ax ay az : Axis K) : List ((Fin 3 → ℕ) × K) :=
  (axisCorners ax).flatMap fun cx => (axisCorners ay).flatMap fun cy =>
    (axisCorners az).map fun cz => (![cx.1, cy.1, cz.1], cx.2 * cy.2 * cz.2)

/-- **The steps between two coordinates**, `a > b ? a - b : b - a`. -/
def coordinateSteps (a b : ℕ) : ℕ := if b < a then a - b else b - a

/-- **The distance of two corners** in steps along the axes. -/
def cornerDistance (a b : Fin 3 → ℕ) : ℕ :=
  coordinateSteps (a 0) (b 0) + coordinateSteps (a 1) (b 1) + coordinateSteps (a 2) (b 2)

/-- **The seed**: the first corner of greatest positive weight, if any. -/
def seed (weights : List K) : Option ℕ :=
  (List.range weights.length).foldl (fun chosen i =>
    let w := weights.getD i 0
    if decide (0 < w) && (match chosen with
        | none => true
        | some j => decide (weights.getD j 0 < w)) then some i else chosen) none

/-- **One pass of the growth of the joined corners**: each corner of positive weight not yet
joined is joined where a joined corner, as the pass has left them, is one step away. -/
def connectPass (coordinates : List (Fin 3 → ℕ)) (weights : List K) (connected : List Bool) :
    List Bool :=
  (List.range coordinates.length).foldl (fun joined i =>
    if weights.getD i 0 ≤ 0 ∨ joined.getD i false = true then joined
    else if (List.range coordinates.length).any (fun j => joined.getD j false &&
        cornerDistance (coordinates.getD i 0) (coordinates.getD j 0) == 1) then
      joined.set i true
    else joined) connected

/-- **The weights a sample keeps** where the grid has obstacles: zero at a solid corner and at a
corner not joined to the seed, and the others divided by their sum; none where no corner has
positive weight. -/
def keptWeights (coordinates : List (Fin 3 → ℕ)) (openWeights : List K) : Option (List K) :=
  match seed openWeights with
  | none => none
  | some first =>
    let initial := (List.range coordinates.length).map (· == first)
    let connected := (connectPass coordinates openWeights)^[8] initial
    let held := (List.range openWeights.length).map fun i =>
      if connected.getD i false then openWeights.getD i 0 else 0
    let total := held.foldl (· + ·) 0
    some (held.map (· / total))

variable (floor : K → ℕ) (data : DriftData K) (solid : SiteField data.shape Bool)
  (faces : FaceField data.shape K)

/-- **The sum of a site's two faces** of a component, `u⁻ + u⁺`, at the site with the given
coordinates. -/
def faceSum (coordinate : Fin 3 → ℕ) (component : Fin 3) : K :=
  match data.shape.siteOf coordinate with
  | some i => faces component (data.shape.lowerFace component i) +
      faces component (data.shape.upperFace component i)
  | none => 0

/-- **Whether the site at the given coordinates is solid.** -/
def solidAt (coordinate : Fin 3 → ℕ) : Bool :=
  match data.shape.siteOf coordinate with
  | some i => solid i
  | none => false

/-- **The fluid velocity at a point**, as `drift_velocity`: the sum over the corners of weight
that is not zero of `w ½ (u⁻ + u⁺)`, with the weights kept where the grid has obstacles. -/
def sample (point : Vec K) : Vec K :=
  let all := corners (driftAxis floor point.x (data.origin 0) (data.spacing 0) data.shape.nx)
    (driftAxis floor point.y (data.origin 1) (data.spacing 1) data.shape.ny)
    (driftAxis floor point.z (data.origin 2) (data.spacing 2) data.shape.nz)
  let coordinates := all.map (·.1)
  let weights := all.map (·.2)
  let kept : Option (List K) :=
    if data.obstacles then
      keptWeights coordinates
        ((List.range all.length).map fun i =>
          if solidAt data solid (coordinates.getD i 0) then 0 else weights.getD i 0)
    else some weights
  match kept with
  | none => 0
  | some final =>
    (List.range all.length).foldl (fun result i =>
      let w := final.getD i 0
      if w == 0 then result
      else
        let coordinate := coordinates.getD i 0
        ⟨result.x + w * half * faceSum data faces coordinate 0,
          result.y + w * half * faceSum data faces coordinate 1,
          result.z + w * half * faceSum data faces coordinate 2⟩) 0

/-- **The offset of half a spacing** along an axis. -/
def offset (axis : Fin 3) (halfStep : K) : Vec K :=
  ⟨if axis = 0 then halfStep else 0, if axis = 1 then halfStep else 0,
    if axis = 2 then halfStep else 0⟩

/-- **A column of the velocity gradient**, as `drift_derivative` forms `gradient[k]`: the central
difference of the samples half a spacing up and down, times `1 / h`; zero along an axis one site
deep. -/
def gradientColumn (point : Vec K) (axis : Fin 3) : Vec K :=
  if data.shape.dim axis = 1 then 0
  else
    let halfStep := data.spacing axis * half
    vscale (vsub (sample floor data solid faces (vadd point (offset axis halfStep)))
      (sample floor data solid faces (vsub point (offset axis halfStep))))
      (1 / data.spacing axis)

omit [Div K] [NatCast K] [LT K] [LE K] [BEq K] [DecidableRel (α := K) (· < ·)]
  [DecidableRel (α := K) (· ≤ ·)] in
/-- **The rate at which an axis turns** in a gradient of columns `g`: the spin plus `λ` times
the strain across the axis. -/
def turning (g : Vec (Vec K)) (axis : Vec K) (shape : K) : Vec K :=
  let along := vadd (vadd (vscale g.x axis.x) (vscale g.y axis.y)) (vscale g.z axis.z)
  let across : Vec K := ⟨dot g.x axis, dot g.y axis, dot g.z axis⟩
  let strain := vscale (vadd along across) half
  let spin := vscale (vsub along across) half
  vadd spin (vscale (vsub strain (vscale axis (dot axis strain))) shape)

/-- **The velocity and turning rate** at a point and axis, as `DriftDerivative`. -/
structure Derivative (K : Type*) where
  /-- the fluid velocity at the point -/
  velocity : Vec K
  /-- the rate at which the axis turns -/
  orientation : Vec K

/-- **The derivative at a point and axis**, as `drift_derivative`: the sample at the point, and
the turning rate in the gradient there where the axis turns. -/
def derivative (point axis : Vec K) (shape : K) (rotates : Bool) : Derivative K :=
  let g : Vec (Vec K) := ⟨gradientColumn floor data solid faces point 0,
    gradientColumn floor data solid faces point 1, gradientColumn floor data solid faces point 2⟩
  ⟨sample floor data solid faces point, if rotates then turning g axis shape else 0⟩

omit [NatCast K] [LT K] [LE K] [BEq K] [DecidableRel (α := K) (· < ·)]
  [DecidableRel (α := K) (· ≤ ·)] in
/-- **The shape factor of a rod** of length `L` and radius `r`, as `drift_shape_factor`:
`(a a - 1) / (a a + 1)` for `a = (L + 2r) / 2r`. -/
def shapeFactor (L r : K) : K :=
  let aspect := (L + (1 + 1) * r) / ((1 + 1) * r)
  (aspect * aspect - 1) / (aspect * aspect + 1)

omit [NatCast K] [LE K] [BEq K] [DecidableRel (α := K) (· ≤ ·)] in
/-- **The unit vector along `v`**, as `drift_normalized`: `v * (1 / |v|)` where the length is
positive, and zero otherwise. -/
def normalized (root : K → K) (v : Vec K) : Vec K :=
  let magnitude := root (dot v v)
  if 0 < magnitude then vscale v (1 / magnitude) else 0

/-- **What the kernel returns for a cell**: the velocity, the angular velocity, and the
status. -/
structure Rates (K : Type*) where
  /-- the velocity of the center at the midpoint -/
  velocity : Vec K
  /-- the angular velocity of the axis -/
  angular : Vec K
  /-- `drift_ok` or `drift_degenerate_direction` -/
  status : ℕ

/-- **The derivative at a cell's center and axis**, at the start of the step. -/
def start (position direction : Vec K) (L r : K) : Derivative K :=
  derivative floor data solid faces position direction (shapeFactor L r) true

omit [Div K] [NatCast K] [LT K] [LE K] [BEq K] [DecidableRel (α := K) (· < ·)]
  [DecidableRel (α := K) (· ≤ ·)] in
/-- **The midpoint**, `x + u ½dt`, of a cell at `position` moving at the start's velocity. -/
def midpoint (position : Vec K) (begin : Derivative K) : Vec K :=
  vadd position (vscale begin.velocity (data.dt * half))

omit [NatCast K] [LE K] [BEq K] [DecidableRel (α := K) (· ≤ ·)] in
/-- **The axis at the midpoint**, `p + ṗ ½dt` normalized, of an axis turning at the start's
rate. -/
def midDirection (root : K → K) (direction : Vec K) (begin : Derivative K) : Vec K :=
  normalized root (vadd direction (vscale begin.orientation (data.dt * half)))

/-- **The drift rates of a cell**, as `flow_drift_rates_cell`: zeros for a fixed cell and for an
axis with no direction at the midpoint, and otherwise the velocity at the midpoint and the
angular velocity `p × ṗ_mid`. -/
def rates (root : K → K) (fixed : Bool) (position direction : Vec K) (L r : K) : Rates K :=
  if fixed then ⟨0, 0, driftOk⟩
  else
    let begin := start floor data solid faces position direction L r
    let axis := midDirection data root direction begin
    if dot axis axis == 0 then ⟨0, 0, driftDegenerateDirection⟩
    else
      let middle := derivative floor data solid faces (midpoint data position begin) axis
        (shapeFactor L r) true
      ⟨middle.velocity, cross direction middle.orientation, driftOk⟩

end Flow.Kernels

end MicroSimulator

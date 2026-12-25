module

public import MicroSimulator.Grid.Examples /- the grids of the worked examples -/
public import MicroSimulator.Transport.Scheme.Lattice /- latticeTransportGrid -/
public import MicroSimulator.Transport.Scheme.Limited /- limitedRate, vanLeerFaceValue -/

/-!
# A step of transport on the lattice

`FaceFlux` and `Limited` give the rate of change of a concentration from the conductance and the
flow between two sites, whatever the sites are. This module says what both are on a lattice whose
faces carry a velocity, and works out backward Euler steps there.

A backward Euler step is an equation for the new concentrations, and an example of one needs them
exactly. It therefore chooses the concentrations after the step, and the equation gives those before
it, `Case.before`.
-/

@[expose] public section

namespace MicroSimulator

namespace LatticeStep

variable {s : Shape}

/-- **Whether a site is below another** along an axis: one step lower. -/
def isBelow (axis : Fin 3) (a b : s.Sites) : Bool :=
  let here := Lattice.coordinate a
  let there := Lattice.coordinate b
  (List.finRange 3).all (fun other => other = axis || here other = there other) &&
    here axis + 1 = there axis

section Definitions

variable {K : Type} [Field K] (h : Fin 3 → K) (w : s.Face → K)

/-- **What a site sends to the sites above it**: the velocity of the face between them over the
spacing. -/
def upward (a b : s.Sites) : K :=
  ((List.finRange 3).map fun axis =>
    if isBelow axis a b then w ⟨axis, s.upperFace axis a⟩ / h axis else 0).sum

/-- **The flow from a site to another**, per unit time and unit site volume. -/
def flow (a b : s.Sites) : K := upward h w a b - upward h w b a

/-- What a face carries out of one site it carries into the other. -/
theorem flow_antisymm (a b : s.Sites) :
    flow h w a b = -flow h w b a := by
  unfold flow
  ring

/-- **The site beyond** `a` from `b`: the neighbor of `a` on the other side along the axis that
joins them, where it is fluid. -/
def beyond (fluid : s.Sites → Bool) (a b : s.Sites) : Option s.Sites :=
  s.sites.find? fun c => fluid c && (List.finRange 3).any fun axis =>
    (isBelow axis b a && isBelow axis a c) ||
      (isBelow axis c a && isBelow axis a b)

/-- **The value a face carries** from `a` to `b`: the upwind value, with the increment of van Leer
where the scheme is limited and there is a site beyond. -/
def faceValue [LT K] [DecidableLT K] (limited : Bool) (fluid : s.Sites → Bool) (c : s.Sites → K)
    (a b : s.Sites) : K :=
  match if limited then beyond fluid a b else none with
  | some far => vanLeerFaceValue (c a) (c b) (c far)
  | none => c a

end Definitions

/-! ## Worked examples -/

/-- **The lattice of an example**, with what it holds. -/
structure Case (s : Shape) where
  /-- the spacing of each axis -/
  h : Fin 3 → ℚ
  /-- the sites that are fluid -/
  fluid : s.Sites → Bool
  /-- whether both ends along `x` are open to a reservoir -/
  reservoirs : Bool
  /-- the concentrations of the reservoirs below and above -/
  held : ℚ × ℚ := (3, 1 / 2)
  /-- the diffusivity, as the square of a number, which is therefore not negative -/
  rootD : ℚ := 1 / 2
  /-- whether cells slow diffusion in some sites more than in others -/
  crowded : Bool := false
  /-- the length of the step -/
  Δt : ℚ := 1 / 4

namespace Case

variable (ex : Case s)

/-- The velocity of each face: zero on one that touches a solid or closes the lattice. -/
def velocity (x : s.Face) : ℚ :=
  let i := Lattice.coordinate x.2
  let last := s.dim x.1
  let site (k : ℕ) := (s.siteOf fun axis => if axis = x.1 then k else i axis).any ex.fluid
  let onEdge := i x.1 = 0 || i x.1 = last
  let below := i x.1 - 1
  let above := i x.1
  let isOpen :=
    if !onEdge then site below && site above
    else x.1 = 0 && ex.reservoirs && (if i 0 = 0 then site above else site below)
  if isOpen then
    let seed := above * 5 + i (x.1 + 1) * 3 + i (x.1 + 2) * 7 + x.1 * 11
    ((seed ^ 2 + above) % 17 : ℕ) / 8 - 1
  else 0

/-- **The concentration after the step**: zero in a solid, and elsewhere a term of each coordinate.
The second differences of the terms are powers of two, which the limiter of van Leer divides by, so
the concentration before the step is exact in binary. Along `x` every ratio of successive
differences is positive and the limiter acts; along `y` it meets an extremum. -/
def after (t : s.Sites) : ℚ :=
  if ex.fluid t then
    (([0, 1, 4, 9, 12, 13].getD t.1 0 + [6, 3, 2, 5, 6].getD t.2.1 0 + 3 * t.2.2 + 8 : ℕ) : ℚ) / 8
  else 0

/-- The loss rate, zero in a solid. Where more flows into a site than out of it, it is larger by the
difference, so that each row of the step's equations has a positive sum. -/
def lossRate (t : s.Sites) : ℚ :=
  if ex.fluid t then
    let gain := ∑ axis, (ex.velocity ⟨axis, s.lowerFace axis t⟩ -
      ex.velocity ⟨axis, s.upperFace axis t⟩) / ex.h axis
    |FluidGrid.scatter 5 1 t / 4 + max 0 gain|
  else 0

theorem lossRate_nonneg (t : s.Sites) : 0 ≤ ex.lossRate t := by
  unfold lossRate
  split
  · exact abs_nonneg _
  · exact le_rfl

/-- **The share of the diffusivity that a site keeps.** Where a medium is crowded it is a quarter or
three quarters, whose harmonic mean is three eighths and therefore exact in binary. -/
def share (t : s.Sites) : ℚ :=
  if ex.crowded then (if (t.1.val + t.2.1.val ^ 2 + t.2.2.val) % 3 = 0 then 1 / 4 else 3 / 4) else 1

/-- A site keeps no less than nothing. -/
theorem share_nonneg (t : s.Sites) : 0 ≤ ex.share t := by
  unfold share
  split_ifs <;> norm_num

/-- The grid with its faces closed at the ends. -/
def closed : TransportGrid s.Sites ℚ :=
  latticeTransportGrid (ex.rootD * ex.rootD) ex.h (mul_self_nonneg _) ex.share ex.share_nonneg
    (fun t => ex.fluid t = true) (flow ex.h ex.velocity)
    (flow_antisymm ex.h ex.velocity) ex.lossRate ex.lossRate_nonneg

/-- Whether a site shares a face with a reservoir below it, or with one above it. -/
def onReservoir (up : Bool) (t : s.Sites) : Bool :=
  ex.reservoirs && ex.fluid t &&
    (if up then Lattice.coordinate t 0 + 1 = s.nx else Lattice.coordinate t 0 = 0)

/-- The conductance of the face to a reservoir. -/
def edgeConductance (t : s.Sites) : ℚ :=
  |if ex.onReservoir false t || ex.onReservoir true t then
    ex.rootD * ex.rootD * ex.share t / ex.h 0 ^ 2 else 0|

/-- The flow out to a reservoir. -/
def edgeFlow (t : s.Sites) : ℚ :=
  if ex.onReservoir true t then ex.velocity ⟨0, s.upperFace 0 t⟩ / ex.h 0
  else if ex.onReservoir false t then -ex.velocity ⟨0, s.lowerFace 0 t⟩ / ex.h 0
  else 0

/-- The concentration of the reservoir that a site is open to. -/
def edgeValue (t : s.Sites) : ℚ :=
  if ex.onReservoir true t then ex.held.2 else ex.held.1

/-- The grid of the example, open to its reservoirs. -/
def grid : TransportGrid s.Sites ℚ :=
  ex.closed.withBoundary ex.edgeConductance ex.edgeFlow fun _ => abs_nonneg _

/-- What the reservoirs feed each site. -/
def fed : s.Sites → ℚ :=
  TransportGrid.boundarySource ex.edgeConductance ex.edgeFlow ex.edgeValue

/-- The source, zero in a solid. -/
def source (t : s.Sites) : ℚ := if ex.fluid t then FluidGrid.scatter 5 2 t / 4 else 0

/-- **The concentration before the step**: that after it, less what the step adds at the rate of
change there. It is zero in a solid. -/
def before (limited : Bool) (t : s.Sites) : ℚ :=
  if ex.fluid t then
    ex.after t - ex.Δt * ex.grid.limitedRate (faceValue limited ex.fluid ex.after) ex.after
      (fun i => ex.source i + ex.fed i) t
  else 0

/-- **The worked example of a step**: the concentrations that solve its equations.

The error of a computed solution is bounded by the residual it leaves. Each row of the equations has
its only positive entry on the diagonal, and a sum of at least one, so under the upwind scheme no
error exceeds the largest residual. The scale is therefore the same at every fluid site: the largest
sum of the sizes of the terms of an equation. -/
def worked (name : String) (limited : Bool) : Example :=
  let φ := faceValue limited ex.fluid ex.after
  let before := ex.before limited
  let fed := ex.fed
  let size (t : s.Sites) : ℚ :=
    if ex.fluid t then
      |ex.after t| + |before t| + ex.Δt * (
        ∑ j, (ex.grid.k t j * (|ex.after t| + |ex.after j|) +
          |ex.grid.u t j| * (|φ t j| + |φ j t|)) + ex.grid.lam t * |ex.after t| +
          |ex.source t| + |fed t|)
    else 0
  let largest := (s.sites.map size).foldl max 0
  let flag (b : Bool) : ℚ := if b then 1 else 0
  { name := name, shape := s, h := ex.h
    inputs := [
      ("solid", .sites (indicator fun t => !ex.fluid t)), ("velocity", .faces ex.velocity),
      ("concentration before", .sites before), ("source", .sites ex.source),
      ("loss rate", .sites ex.lossRate), ("diffusivity", .number (ex.rootD * ex.rootD)),
      ("share of the diffusivity", .sites ex.share),
      ("open to reservoirs", .number (flag ex.reservoirs)),
      ("reservoirs", .list [ex.held.1, ex.held.2]),
      ("limited", .number (flag limited)), ("step", .number ex.Δt)]
    answers := [("concentration after",
      ⟨.sites ex.after, .sites fun t => if ex.fluid t then largest else 0⟩)] }

end Case

/-- A channel with posts, between two reservoirs. -/
def channel : Case ⟨6, 5, 2⟩ where
  h := ![1, 1 / 2, 2]
  fluid t := !((t.1.val = 2 && t.2.1.val = 2) || (t.1.val = 4 && t.2.1.val = 3 && t.2.2.val = 1))
  reservoirs := true

/-- The same channel with cells that slow diffusion in it. -/
def biofilm : Case ⟨6, 5, 2⟩ := { channel with crowded := true }

/-- A closed layer with one solid site. -/
def layer : Case ⟨4, 5, 1⟩ where
  h := ![1 / 2, 1, 1]
  fluid t := !(t.1.val = 1 && t.2.1.val = 3)
  reservoirs := false

/-- **The worked examples of a step of transport**, under each scheme. -/
def examples : List Example := [
  channel.worked "a channel between reservoirs, upwind" false,
  channel.worked "a channel between reservoirs, limited" true,
  biofilm.worked "a channel crowded with cells" false,
  layer.worked "a closed layer, upwind" false,
  layer.worked "a closed layer, limited" true]

end LatticeStep

end MicroSimulator

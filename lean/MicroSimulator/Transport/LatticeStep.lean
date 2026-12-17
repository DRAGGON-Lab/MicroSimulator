module

public import MicroSimulator.Grid.Examples /- the grids of the worked examples -/
public import MicroSimulator.Transport.Lattice /- latticeTransportGrid -/
public import MicroSimulator.Transport.Limited /- limitedRate, vanLeerFaceValue -/

/-!
# A step of transport on the lattice

`FaceFlux` and `Limited` give the rate of change of a concentration from the conductance and the
flow between two sites, whatever the sites are. This module says what both are on a lattice whose
faces carry a velocity, and evaluates an explicit step there.

A face of velocity `w` along an axis of spacing `h` carries the volume `w / h` per unit time and
unit site volume from the site below it to the site above it. On a periodic axis the last site is
below the first. At the two ends along `x` the sites share a face with a reservoir.

The limited scheme needs the site *beyond* the upwind one, on its far side from the face. Where that
site is solid, or past the edge of the lattice, the face carries the upwind value alone.
-/

@[expose] public section

namespace MicroSimulator

namespace LatticeStep

variable {s : Shape}

/-- **Whether a site is below another** along an axis: one step lower, or the last below the first
where the axis is periodic. -/
def isBelow (periodic : Fin 3 → Bool) (axis : Fin 3) (a b : s.Sites) : Bool :=
  let here := Lattice.coordinate a
  let there := Lattice.coordinate b
  (List.finRange 3).all (fun other => other = axis || here other = there other) &&
    (here axis + 1 = there axis ||
      (periodic axis && here axis + 1 = s.dim axis && there axis = 0 && 2 < s.dim axis))

section Definitions

variable {K : Type} [Field K] (periodic : Fin 3 → Bool) (h : Fin 3 → K) (w : s.Face → K)

/-- **What a site sends to the sites above it**: the velocity of the face between them over the
spacing. -/
def upward (a b : s.Sites) : K :=
  ((List.finRange 3).map fun axis =>
    if isBelow periodic axis a b then w ⟨axis, s.upperFace axis a⟩ / h axis else 0).sum

/-- **The flow from a site to another**, per unit time and unit site volume. -/
def flow (a b : s.Sites) : K := upward periodic h w a b - upward periodic h w b a

/-- What a face carries out of one site it carries into the other. -/
theorem flow_antisymm (a b : s.Sites) :
    flow periodic h w a b = -flow periodic h w b a := by
  unfold flow
  ring

/-- **The site beyond** `a` from `b`: the neighbor of `a` on the other side along the axis that
joins them, where it is fluid. -/
def beyond (fluid : s.Sites → Bool) (a b : s.Sites) : Option s.Sites :=
  s.sites.find? fun c => fluid c && (List.finRange 3).any fun axis =>
    (isBelow periodic axis b a && isBelow periodic axis a c) ||
      (isBelow periodic axis c a && isBelow periodic axis a b)

/-- **The value a face carries** from `a` to `b`: the upwind value, with the increment of van Leer
where the scheme is limited and there is a site beyond. -/
def faceValue [LT K] [DecidableLT K] (limited : Bool) (fluid : s.Sites → Bool) (c : s.Sites → K)
    (a b : s.Sites) : K :=
  match if limited then beyond periodic fluid a b else none with
  | some far => vanLeerFaceValue (c a) (c b) (c far)
  | none => c a

end Definitions

/-! ## Worked examples -/

/-- **A step of an example.** -/
structure Step (s : Shape) where
  /-- the spacing of each axis -/
  h : Fin 3 → ℚ
  /-- the sites that are fluid -/
  fluid : s.Sites → Bool
  /-- the axes that are periodic -/
  periodic : Fin 3 → Bool := fun _ => false
  /-- whether both ends along `x` are open to a reservoir -/
  reservoirs : Bool
  /-- the concentrations of the reservoirs below and above -/
  held : ℚ × ℚ := (3, 1 / 2)
  /-- the diffusivity, as the square of a number, which is therefore not negative -/
  rootD : ℚ := 1 / 2
  /-- the length of the step -/
  Δt : ℚ := 1 / 128

namespace Step

variable (step : Step s)

/-- The velocity of each face: zero on one that touches a solid or closes the lattice. -/
def velocity (x : s.Face) : ℚ :=
  let i := Lattice.coordinate x.2
  let last := s.dim x.1
  let around := step.periodic x.1
  let site (k : ℕ) := (s.siteOf fun axis => if axis = x.1 then k else i axis).any step.fluid
  let onEdge := i x.1 = 0 || i x.1 = last
  let below := if i x.1 = 0 then last - 1 else i x.1 - 1
  let above := if i x.1 = last then 0 else i x.1
  let isOpen :=
    if !onEdge then site below && site above
    else if around then site below && site above
    else x.1 = 0 && step.reservoirs && (if i 0 = 0 then site above else site below)
  if isOpen then
    let seed := above * 5 + i (x.1 + 1) * 3 + i (x.1 + 2) * 7 + x.1 * 11
    ((seed ^ 2 + above) % 17 : ℕ) / 8 - 1
  else 0

/-- The concentration: zero in a solid, and rising and falling from site to site elsewhere. -/
def c (t : s.Sites) : ℚ := if step.fluid t then FluidGrid.scatter 23 2 t / 8 else 0

/-- The loss rate, zero in a solid. -/
def lossRate (t : s.Sites) : ℚ := |if step.fluid t then FluidGrid.scatter 5 1 t / 4 else 0|

/-- The source, zero in a solid. -/
def source (t : s.Sites) : ℚ := if step.fluid t then FluidGrid.scatter 7 5 t / 2 else 0

/-- The grid with its faces closed at the ends. -/
def closed : TransportGrid s.Sites ℚ :=
  latticeTransportGrid (step.rootD * step.rootD) step.h (mul_self_nonneg _) step.periodic
    (fun t => step.fluid t = true) (flow step.periodic step.h step.velocity)
    (flow_antisymm step.periodic step.h step.velocity) step.lossRate fun _ => abs_nonneg _

/-- Whether a site shares a face with a reservoir below it, or with one above it. -/
def onReservoir (up : Bool) (t : s.Sites) : Bool :=
  step.reservoirs && step.fluid t &&
    (if up then Lattice.coordinate t 0 + 1 = s.nx else Lattice.coordinate t 0 = 0)

/-- The conductance of the face to a reservoir. -/
def edgeConductance (t : s.Sites) : ℚ :=
  |if step.onReservoir false t || step.onReservoir true t then
    step.rootD * step.rootD / step.h 0 ^ 2 else 0|

/-- The flow out to a reservoir. -/
def edgeFlow (t : s.Sites) : ℚ :=
  if step.onReservoir true t then step.velocity ⟨0, s.upperFace 0 t⟩ / step.h 0
  else if step.onReservoir false t then -step.velocity ⟨0, s.lowerFace 0 t⟩ / step.h 0
  else 0

/-- The concentration of the reservoir that a site is open to. -/
def edgeValue (t : s.Sites) : ℚ :=
  if step.onReservoir true t then step.held.2 else step.held.1

/-- The grid of the step, open to its reservoirs. -/
def grid : TransportGrid s.Sites ℚ :=
  step.closed.withBoundary step.edgeConductance step.edgeFlow fun _ => abs_nonneg _

/-- **The worked example of a step**: `c + Δt · rate(c)`. -/
def worked (name : String) (limited : Bool) : Example :=
  let φ := faceValue step.periodic limited step.fluid step.c
  let fed := TransportGrid.boundarySource step.edgeConductance step.edgeFlow step.edgeValue
  let after (t : s.Sites) : ℚ :=
    if step.fluid t then
      step.c t + step.Δt * step.grid.limitedRate φ step.c (fun i => step.source i + fed i) t
    else 0
  let size (t : s.Sites) : ℚ :=
    if step.fluid t then
      |step.c t| + step.Δt * (∑ j, (step.grid.k t j * (|step.c t| + |step.c j|) +
        |step.grid.u t j| * (|φ t j| + |φ j t|)) + step.grid.lam t * |step.c t| +
        |step.source t| + |fed t|)
    else 0
  let flag (b : Bool) : ℚ := if b then 1 else 0
  { name := name, shape := s, h := step.h
    inputs := [
      ("solid", .sites (indicator fun t => !step.fluid t)), ("velocity", .faces step.velocity),
      ("concentration", .sites step.c), ("source", .sites step.source),
      ("loss rate", .sites step.lossRate), ("diffusivity", .number (step.rootD * step.rootD)),
      ("periodic", .list ((List.finRange 3).map fun axis => flag (step.periodic axis))),
      ("open to reservoirs", .number (flag step.reservoirs)),
      ("reservoirs", .list [step.held.1, step.held.2]),
      ("limited", .number (flag limited)), ("step", .number step.Δt)]
    answers := [("concentration after", ⟨.sites after, .sites size⟩)] }

end Step

/-- A channel with posts, between two reservoirs. -/
def channel : Step ⟨6, 5, 2⟩ where
  h := ![1, 1 / 2, 2]
  fluid t := !((t.1.val = 2 && t.2.1.val = 2) || (t.1.val = 4 && t.2.1.val = 3 && t.2.2.val = 1))
  reservoirs := true

/-- A closed layer that repeats along `x` and `y`, with one solid site. -/
def layer : Step ⟨4, 5, 1⟩ where
  h := ![1 / 2, 1, 1]
  fluid t := !(t.1.val = 1 && t.2.1.val = 3)
  periodic := ![true, true, false]
  reservoirs := false

/-- **The worked examples of a step of transport**, under each scheme. -/
def examples : List Example := [
  channel.worked "a channel between reservoirs, upwind" false,
  channel.worked "a channel between reservoirs, limited" true,
  layer.worked "a layer that repeats, upwind" false,
  layer.worked "a layer that repeats, limited" true]

end LatticeStep

end MicroSimulator

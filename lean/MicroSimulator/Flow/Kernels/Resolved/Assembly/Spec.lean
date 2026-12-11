module

public import MicroSimulator.Engine.Arithmetic /- Engine.half -/
public import MicroSimulator.Engine.Grid /- Grid, FaceField, SiteField -/

/-!
# The assembly of the resolved flow system

The kernels of the resolved solver are handed masks and coefficients that the host assembles
once for a system, in code that every backend shares: which sites are fluid, which faces exist,
which carry flow, the drag of every face, and the weight continuity gives every face. This module
specifies that assembly from what the engine builds a system from: the grid, which sites are
solid, the distance of each site's center from the nearest wall where the grid states one, the
drag of each site and that of the cells in it, the inertia of a step, and which exterior faces a
boundary opens.

*Masks.* A site is fluid where it is not solid. A face *exists* where a fluid site lies beside it.
A face between two sites *carries flow* where both are fluid; an exterior face, one with a site
on one side only, carries flow where the boundary opens it and its site is fluid.

*Drag.* A site's drag is its own and that of its cells, `drag + cells`. A face that carries flow
has the mean drag of the fluid sites beside it plus the inertia,

  `(Σ drag) / count + inertia`,

and every other face zero. Where the grid states the distance of its walls, the drag of a face
that carries flow adds, for each direction of an axis more than one site deep in which the face
does not meet a face that carries flow, the difference between what a wall at the stated
distance `θ` is to hold and what the momentum operator's own arithmetic holds,

  `(1 / θ - hold) / h²`,

with `hold` one for a held zero one spacing away, two for a wall half a spacing away, and zero
at the end of the grid along the face's own axis. Where no distance is stated in a direction the
difference is `(hold - hold) / h²`, zero.

*The reach of a wall.* A distance is stated toward the next face in a direction where that face
does not *conduct*, that is where a solid site lies beside it. The stated distance at a point
is interpolated linearly between the centers of sites, level beyond the outermost. It is read at
the face's own center, `here`, at the next face's, `next`, and at the one beyond that,
`beyond`. Then the wall stands at

* `1/10` of a spacing where `here` is not positive;
* `here / (here - next)`, and no nearer than `1/10`, where `next` is not positive, the wall
  standing where the distance falls to zero;
* `1 + next / (next - beyond)`, and no farther than `3/2`, where `beyond` is negative;
* `3/2` otherwise.

The points read lie half a spacing along the face's own axis from a site's center and on whole
sites along the others, so the definition takes them in half spacings, as integers, and the
weights of the interpolation are `0`, `½`, or `1`.

*Weights.* A face that carries flow where the grid states the distance of its walls has, for
each axis across it more than one site deep, the distances `a` below and `b` above to a wall,
taking the end of the grid as a wall half a spacing away. With both, its weight is multiplied by
`gapWeight a b = (a + b)³ / (6 a b)`; with one, `θ`, by `wallWeight θ = (θ + ½)² / (2θ)`; with
none, by one. Every other face, and every face of a grid that states no distance, has weight one.

*The boundary of one axis.* A flow along one axis opens both ends of that axis, as `axisOpen`.

The definitions follow the engine's order of operations: the drag of a site is summed with that
of its cells, the drags of the fluid sites beside a face are summed from zero, below and then
above, and divided by their count; the wall drag is summed from zero over the directions in the
kernels' order; the weight is a product from one over the axes in order. Each comparison of a
distance is the engine's: `max` returns its first argument unless it is less than the second, and
`min` its first unless the second is less.

The engine assembles the system in the constructor of `ResolvedFlowSystem`, with the reach and the
weight in `WallGeometry`, its `reach`, `distance`, and `flux_weight`, and the hold of the momentum
operator in `face_hold`, in `cpp/core/flow_resolved_system.hpp`; `axis_flow_boundary`, in
`cpp/core/flow_grid.hpp`, opens the ends of an axis. The three backends hand the kernels the masks,
drag, and weights of that one assembly.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open _root_.MicroSimulator.Lattice

/-- **What a resolved flow system is assembled from**, on a grid of shape `s`: which sites are
solid, the distance of each site's center from the nearest wall where the grid states one, the
drag of each site and of the cells in it, the inertia of a step, and which exterior faces the
boundary opens. -/
structure Assembly (K : Type*) (s : Shape) where
  /-- `obstacles`, whether each site is solid -/
  solid : SiteField s Bool
  /-- `wall_distance`, the distance of each site's center from the nearest wall, where the grid
  states one -/
  wallDistance : Option (SiteField s K)
  /-- `drag`, the drag of each site -/
  drag : SiteField s K
  /-- the drag of the cells in each site -/
  cellDrag : SiteField s K
  /-- `inertia`, what a step adds to the drag of every face that carries flow -/
  inertia : K
  /-- the exterior faces the boundary opens -/
  opened : FaceField s Bool

/-- **The faces a flow along one axis opens**: the faces of that axis's component at both of its
ends. -/
def axisOpen (s : Shape) (axis : Fin 3) : FaceField s Bool :=
  fun component i =>
    component == axis &&
      (Lattice.coordinate i component == 0 || Lattice.coordinate i component == s.dim component)

/-- **An exterior face**: one with no site on one of its sides. -/
def exterior (s : Shape) (component : Fin 3) (i : s.Faces component) : Bool :=
  (s.lowerSite component i).isNone || (s.upperSite component i).isNone

namespace Assembly

section Masks

variable {K : Type*} {s : Shape} (a : Assembly K s)

/-- **A fluid site**: one that is not solid. -/
def fluid (i : s.Sites) : Bool := !a.solid i

/-- **Whether a site beside a face is fluid**: false where there is none. -/
def fluidBeside (site : Option s.Sites) : Bool :=
  match site with
  | some t => a.fluid t
  | none => false

/-- **Whether the site below a face is fluid.** -/
def lowerFluid (component : Fin 3) (i : s.Faces component) : Bool :=
  a.fluidBeside (s.lowerSite component i)

/-- **Whether the site above a face is fluid.** -/
def upperFluid (component : Fin 3) (i : s.Faces component) : Bool :=
  a.fluidBeside (s.upperSite component i)

/-- **A face that exists**: a fluid site lies beside it. -/
def present (component : Fin 3) (i : s.Faces component) : Bool :=
  a.lowerFluid component i || a.upperFluid component i

/-- **A face that carries flow**: an exterior face the boundary opens beside a fluid site, and
any other face between two fluid sites. -/
def active (component : Fin 3) (i : s.Faces component) : Bool :=
  if exterior s component i then a.opened component i && a.present component i
  else a.lowerFluid component i && a.upperFluid component i

/-- **A face that conducts**: no solid site lies beside it. -/
def conducts (component : Fin 3) (i : s.Faces component) : Bool :=
  (match s.lowerSite component i with
    | some t => !a.solid t
    | none => true) &&
  (match s.upperSite component i with
    | some t => !a.solid t
    | none => true)

end Masks

section Distance

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] {s : Shape}

/-- **Where a point falls between sites along an axis**, from its coordinate in half spacings:
the site below it, `base`, and how far past it the point lies, in half spacings, `0`, `1`, or `2`.
The point is first held within the grid's centers, and `base` is at most one below the last. -/
def cell (s : Shape) (axis : Fin 3) (at2 : ℤ) : ℕ × ℕ :=
  let last := s.dim axis - 1
  let clamped : ℕ := (max 0 (min at2 (2 * (last : ℤ)))).toNat
  let base := min (clamped / 2) (last - 1)
  (base, clamped - 2 * base)

/-- **The share of a part**: `0`, `½`, or `1` for a part of `0`, `1`, or `2` half spacings. -/
def partShare (part : ℕ) : K :=
  if part = 0 then 0 else if part = 1 then half else 1

/-- **The stated distance at a point**, given in half spacings: the sum, from zero over the eight
corners of the cell of sites around it in order, of each corner's share times the distance at its
site, passing over a corner whose share is zero. A corner takes the part of each axis along which
it is high, and one less the part along the others. -/
def distanceAt (wd : SiteField s K) (at2 : Fin 3 → ℤ) : K :=
  (List.range 8).foldl (fun value corner =>
    let high (axis : Fin 3) : Bool := corner / 2 ^ axis.val % 2 == 1
    let factor (axis : Fin 3) : K :=
      if high axis then partShare (cell s axis (at2 axis)).2
      else 1 - partShare (cell s axis (at2 axis)).2
    let vanishes := axes.any fun axis =>
      if high axis then (cell s axis (at2 axis)).2 == 0 else (cell s axis (at2 axis)).2 == 2
    let site := s.siteOf fun axis => (cell s axis (at2 axis)).1 + if high axis then 1 else 0
    if vanishes then value
    else match site with
      | some t => value + 1 * factor 0 * factor 1 * factor 2 * wd t
      | none => value) 0

end Distance

section Walls

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [LT K] [LE K]
  [DecidableRel (α := K) (· < ·)] [DecidableRel (α := K) (· ≤ ·)]

/-- **The nearest a wall is taken to stand** to a face's center, `1/10` of a spacing. -/
def reachFloor : K := 1 / ((10 : ℕ) : K)

/-- **The farthest a face reaches for a wall**, `3/2` of a spacing. -/
def reachLimit : K := ((3 : ℕ) : K) / ((2 : ℕ) : K)

/-- **The center of a face**, in half spacings: its coordinates, less half a spacing along its
own axis. -/
def faceCenter {s : Shape} (component : Fin 3) (i : s.Faces component) : Fin 3 → ℤ :=
  fun axis => 2 * (Lattice.coordinate i axis : ℤ) - if axis = component then 1 else 0

/-- **A point moved** by whole spacings along an axis, in half spacings. -/
def moved (at2 : Fin 3 → ℤ) (axis : Fin 3) (up : Bool) : Fin 3 → ℤ :=
  fun other => if other = axis then at2 other + (if up then 2 else -2) else at2 other

/-- **The distance of a wall from interpolated distances**: the distance `here` at a face's
center, `next` at the next face's, and `beyond` at the one after, as `reach` takes them. -/
def wallReach (here next beyond : K) : K :=
  if ¬ (0 < here) then reachFloor
  else if next ≤ 0 then
    let ratio := here / (here - next)
    if ratio < reachFloor then reachFloor else ratio
  else if beyond < 0 then
    let farther := 1 + next / (next - beyond)
    if reachLimit < farther then reachLimit else farther
  else reachLimit

variable {s : Shape} (a : Assembly K s)

/-- **The distance from a face's center to a wall** in a direction, in spacings: none along an
axis one site deep, at the end of the grid, or where the next face conducts, and otherwise
`wallReach` of the stated distances. -/
def reach (wd : SiteField s K) (component : Fin 3) (i : s.Faces component) (d : Direction) :
    Option K :=
  if s.dim d.1 = 1 then none
  else
    match shift i d.1 d.2 with
    | none => none
    | some j =>
      if a.conducts component j then none
      else
        let center := faceCenter component i
        let toNext := moved center d.1 d.2
        some (wallReach (distanceAt wd center) (distanceAt wd toNext)
          (distanceAt wd (moved toNext d.1 d.2)))

/-- **The distance to a wall across a face** in a direction: half a spacing at the end of the
grid, and the reach otherwise. -/
def across (wd : SiteField s K) (component : Fin 3) (i : s.Faces component) (d : Direction) :
    Option K :=
  match shift i d.1 d.2 with
  | none => some half
  | some _ => a.reach wd component i d

/-- **The factor of an axis in a face's weight**: `(a + b)³ / (6 a b)` between walls at `a` and
`b`, `(θ + ½)² / (2θ)` beside one wall at `θ`, and none beside no wall. -/
def weightFactor (lower upper : Option K) : Option K :=
  match lower, upper with
  | some below, some above =>
    let span := below + above
    some (span * span * span / (((6 : ℕ) : K) * below * above))
  | some wall, none | none, some wall =>
    some ((wall + half) * (wall + half) / (((2 : ℕ) : K) * wall))
  | none, none => none

/-- **What one axis makes of a face's weight**: nothing along the face's own axis or an axis one
site deep, and otherwise the product with the axis's factor, if it has one. -/
def weightStep (wd : SiteField s K) (component : Fin 3) (i : s.Faces component) (weight : K)
    (axis : Fin 3) : K :=
  if axis = component ∨ s.dim axis = 1 then weight
  else
    match weightFactor (a.across wd component i (axis, false))
        (a.across wd component i (axis, true)) with
    | some factor => weight * factor
    | none => weight

/-- **The weight of a face**: where the grid states the distance of its walls and the face
carries flow, the product from one of the factors of the axes across it in order; one
otherwise. -/
def fluxWeight (component : Fin 3) (i : s.Faces component) : K :=
  match a.wallDistance with
  | some wd => if a.active component i then axes.foldl (a.weightStep wd component i) 1 else 1
  | none => 1

/-- **What the momentum operator's own arithmetic holds** in a direction it does not read a face
that carries flow, as a multiple of `1 / h²`: along the face's own axis one where there is a next
face and zero at the end of the grid; across it one where the next face exists and two
otherwise. -/
def faceHold (component : Fin 3) (i : s.Faces component) (d : Direction) : K :=
  match shift i d.1 d.2 with
  | some j => if d.1 = component then 1 else if a.present component j then 1 else 1 + 1
  | none => if d.1 = component then 0 else 1 + 1

end Walls

section Drag

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [LT K] [LE K]
  [DecidableRel (α := K) (· < ·)] [DecidableRel (α := K) (· ≤ ·)]

variable (grid : Grid K) (a : Assembly K grid.shape)

/-- **What one direction adds to the wall drag** of a face: the difference between what the
wall is to hold, `1 / θ`, or the operator's own hold where no distance is stated, and the
operator's own hold, over `h²`. -/
def wallTerm (wd : SiteField grid.shape K) (component : Fin 3) (i : grid.shape.Faces component)
    (d : Direction) : K :=
  let faces := a.faceHold component i d
  let stands := match a.reach wd component i d with
    | some θ => 1 / θ
    | none => faces
  (stands - faces) * grid.inverseSpacingSquared d.1

/-- **What one direction makes of the wall drag** of a face: nothing along an axis one site
deep or where the face meets a face that carries flow, and otherwise the sum with its term. -/
def wallDragStep (wd : SiteField grid.shape K) (component : Fin 3)
    (i : grid.shape.Faces component) (total : K) (d : Direction) : K :=
  if grid.shape.dim d.1 = 1 then total
  else match shift i d.1 d.2 with
    | some j => if a.active component j then total else total + wallTerm grid a wd component i d
    | none => total + wallTerm grid a wd component i d

/-- **The wall drag of a face**: the terms of the directions along axes more than one site deep
in which the face does not meet a face that carries flow, summed from zero in the kernels'
order. -/
def wallDrag (wd : SiteField grid.shape K) (component : Fin 3) (i : grid.shape.Faces component) :
    K :=
  directions.foldl (wallDragStep grid a wd component i) 0

/-- **The drag of a site**: its own and that of its cells. -/
def siteDrag (t : grid.shape.Sites) : K := a.drag t + a.cellDrag t

/-- **The drag of a site beside a face**, added to a sum where the site is fluid. -/
def addDrag (sum : K) (site : Option grid.shape.Sites) : K :=
  match site with
  | some t => if a.fluid t then sum + siteDrag grid a t else sum
  | none => sum

/-- **The count of fluid sites beside a face**, added to a count where the site is fluid. -/
def addCount (count : K) (site : Option grid.shape.Sites) : K :=
  if a.fluidBeside site then count + 1 else count

/-- **The drag of a face before its walls**: the mean drag of the fluid sites beside it, below
and then above, summed from zero, plus the inertia. -/
def meanDrag (component : Fin 3) (i : grid.shape.Faces component) : K :=
  addDrag grid a (addDrag grid a 0 (grid.shape.lowerSite component i))
      (grid.shape.upperSite component i) /
    addCount grid a (addCount grid a 0 (grid.shape.lowerSite component i))
      (grid.shape.upperSite component i) + a.inertia

/-- **The drag of a face**: on a face that carries flow, the mean drag and the inertia, plus the
wall drag where the grid states the distance of its walls; zero on any other face. -/
def faceDrag (component : Fin 3) (i : grid.shape.Faces component) : K :=
  if a.active component i then
    match a.wallDistance with
    | some wd => meanDrag grid a component i + wallDrag grid a wd component i
    | none => meanDrag grid a component i
  else 0

end Drag

end Assembly

end Flow.Kernels

end MicroSimulator

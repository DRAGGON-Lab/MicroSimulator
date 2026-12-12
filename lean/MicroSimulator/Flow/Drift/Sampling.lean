module

public import MicroSimulator.Grid.Fluid /- FluidGrid -/

/-!
# The velocity at a point

The flow is known on the faces of the grid, and a cell is anywhere. The velocity at a site is the
mean of those on its two faces along each axis, and the velocity at a point is interpolated between
the sites around it, at most two along each axis and so at most eight. A point beyond the first or
the last site of an axis takes the velocity there.

A solid site has no velocity to give, and neither has fluid on the far side of a wall. So the sites
that count are those joined to the fluid site of greatest weight by steps between fluid sites of the
eight, and their weights are divided by their sum. Where there is no solid that sum is one.

The derivative along an axis is the difference of the velocities half a spacing to either side.
-/

@[expose] public section

namespace MicroSimulator

variable {K : Type*} [Zero K] [One K] [Add K] [Sub K] [Mul K] [Div K] [NatCast K] [OfNat K 2]
  [LT K] [DecidableLT K]

/-- **The sites beside a coordinate** of an axis of `n` sites, given in spacings from the first, and
the weight of each. -/
def besideOnAxis (floor : K → ℕ) (n : ℕ) (coordinate : K) : List (ℕ × K) :=
  let last : K := ((n - 1 : ℕ) : K)
  if n = 1 ∨ coordinate < 0 then [(0, 1)]
  else if last < coordinate then [(n - 1, 1)]
  else
    let lower := floor coordinate
    if n - 1 ≤ lower then [(n - 1, 1)]
    else [(lower, 1 - (coordinate - (lower : K))), (lower + 1, coordinate - (lower : K))]

namespace FluidGrid

variable (g : FluidGrid K)

/-- **The fluid sites around a point** that have a weight, for a grid whose first site is at
`origin`. -/
def fluidBeside (floor : K → ℕ) (origin x : Fin 3 → K) : List (g.shape.Sites × K) :=
  let along (axis : Fin 3) :=
    besideOnAxis floor (g.shape.dim axis) ((x axis - origin axis) / g.h axis)
  let corners := (along 0).flatMap fun a => (along 1).flatMap fun b => (along 2).map fun c =>
    (g.shape.siteOf fun | 0 => a.1 | 1 => b.1 | 2 => c.1, a.2 * b.2 * c.2)
  corners.filterMap fun (site, weight) =>
    (site.filter g.fluid).bind fun t => if 0 < weight then some (t, weight) else none

/-- **The sites joined to the one of greatest weight**, the first of them where several have it. At
most eight sites are joined in at most seven steps. -/
def joinedSites {s : Shape} (sites : List (s.Sites × K)) : List (s.Sites × K) :=
  let greatest : Option (s.Sites × K) → s.Sites × K → Option (s.Sites × K)
    | none, t => some t
    | some best, t => if best.2 < t.2 then some t else some best
  let near (a b : s.Sites) : Bool := a == b || (List.finRange 3).any fun axis =>
    a.shift axis true == some b || a.shift axis false == some b
  (fun joined => sites.filter fun t => joined.any fun j => near j.1 t.1)^[7]
    (sites.foldl greatest none).toList

/-- **The velocity at a point**, from the velocities on the faces; zero inside a solid. -/
def velocityAt (floor : K → ℕ) (origin : Fin 3 → K) (u : g.shape.Face → K) (x : Fin 3 → K) :
    Fin 3 → K :=
  let sites := joinedSites (g.fluidBeside floor origin x)
  let total := (sites.map (·.2)).sum
  fun axis => (sites.map fun (t, weight) => weight / total *
    ((u ⟨axis, g.shape.lowerFace axis t⟩ + u ⟨axis, g.shape.upperFace axis t⟩) / 2)).sum

/-- **The velocity gradient at a point**: the derivative of each component along each axis, zero
along an axis one site deep. -/
def gradientAt (floor : K → ℕ) (origin : Fin 3 → K) (u : g.shape.Face → K) (x : Fin 3 → K)
    (component axis : Fin 3) : K :=
  if g.shape.dim axis = 1 then 0
  else
    let beside (up : Bool) : Fin 3 → K := fun i =>
      if i = axis then (if up then x i + g.h i / 2 else x i - g.h i / 2) else x i
    (g.velocityAt floor origin u (beside true) component -
      g.velocityAt floor origin u (beside false) component) / g.h axis

end FluidGrid

end MicroSimulator

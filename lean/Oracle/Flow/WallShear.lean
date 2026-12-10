module

public import MicroSimulator.Contract.Flow.WallShear
public import Oracle.Flow.Cases
/-!
# The fixture of the wall shear stress

`resolved_flow_wall_shear` on every flow case, each with axes that are periodic and a viscosity
of its own.

The stress takes square roots, and the fixture's values are exact only where each root is of the
square of a rational, `IsSquareSums` of `Theory.Flow.WallShear`. So the velocities are made from
the velocity at each site's center: at a fluid site it is a scaled Pythagorean pair, such as
`(3, 4, 0) / 8` or `(0, -5, 12) / 8`, whose every sum of squares is a square. Along each line of
faces of a component the faces are set from one end, each the reflection of the one before
through the center of the site between them, `u⁺ = 2 c - u⁻`, so that their mean is the
center. Where the site between them is solid the next face takes a dyadic value of its own, and
faces between two solid sites, which the kernel does not read, keep it. A line starts from its
lower or its upper end, with a zero or with a value that is not zero, so that exterior faces with
and without velocity, which are and are not walls, are at both ends of every axis.

The distance `reach` is zero at some sites and positive at others, solid sites and sites with no
wall beside them included. The oracle refuses a case in which a fluid site's sums of squares are
not squares.
-/

@[expose] public section

open Lean MicroSimulator MicroSimulator.Spec.Flow MicroSimulator.Contract

namespace Oracle

/-- Pythagorean pairs, and pairs with a zero, whose sum of squares is a square. -/
def centerPairs : List (ℚ × ℚ) :=
  [(3, 4), (4, -3), (-5, 12), (12, 5), (-8, -6), (0, 0), (0, 7), (6, 0), (-15, 8), (20, -21)]

/-- The velocity at the center of the site at a flat index, along a component: a Pythagorean
pair over `8` in two components, and zero in the third. -/
def centerAt (k : ℕ) (component : Fin 3) : ℚ :=
  let pair := centerPairs.getD ((k * 7 + 3) % centerPairs.length) (0, 0)
  let still := (k * 5 + 1) % 3
  let first := if still = 0 then 1 else 0
  if component.val = still then 0
  else if component.val = first then pair.1 / 8 else pair.2 / 8

/-- The faces of a line of `n` sites, from the lower end with `anchor`, each face above a fluid
site the reflection of the one below through the site's center, and each face above a solid
site its own value. -/
def lineFromBelow (n : ℕ) (fluid : ℕ → Bool) (center free : ℕ → ℚ) (anchor : ℚ) : Array ℚ :=
  (List.range n).foldl (fun faces j =>
    faces.push (if fluid j then 2 * center j - faces.back! else free (j + 1))) #[anchor]

/-- The faces of a line of `n` sites, from the upper end with `anchor`, each face below a fluid
site the reflection of the one above through the site's center, and each face below a solid
site its own value. -/
def lineFromAbove (n : ℕ) (fluid : ℕ → Bool) (center free : ℕ → ℚ) (anchor : ℚ) : Array ℚ :=
  ((List.range n).reverse.foldl (fun faces j =>
    faces.push (if fluid j then 2 * center j - faces.back! else free j)) #[anchor]).reverse

namespace FlowCase

variable (flowCase : FlowCase)

/-- The flat index of the site at a coordinate. -/
def siteKey (x y z : ℕ) : ℕ :=
  (x * flowCase.grid.shape.ny + y) * flowCase.grid.shape.nz + z

/-- The velocity of a face of the wall shear case: the face's place along the line of faces of
its component that holds it, set from the centers of the line's fluid sites. -/
def shearVelocity : FaceField flowCase.grid.shape ℚ :=
  fun component i =>
    let (x, y, z) := (i.1.val, i.2.1.val, i.2.2.val)
    let n := flowCase.grid.shape.dim component
    let at_ : ℕ → ℕ × ℕ × ℕ := fun j => match component with
      | 0 => (j, y, z)
      | 1 => (x, j, z)
      | 2 => (x, y, j)
    let along : ℕ := match component with
      | 0 => x
      | 1 => y
      | 2 => z
    let key := fun j => let (a, b, c) := at_ j; flowCase.siteKey a b c
    let fluid := fun j => let (a, b, c) := at_ j; flowCase.fluidAt a b c
    let center := fun j => centerAt (key j) component
    let free := fun j => dyadicAt 3 (key j * 3 + component.val + j)
    let line := key 0 * 3 + component.val
    let anchor : ℚ := if line % 4 < 2 then 0 else ((line * 5 + 2) % 7 + 1 : ℕ) / 4
    let faces := if line % 2 = 0 then lineFromBelow n fluid center free anchor
      else lineFromAbove n fluid center free anchor
    faces[along]!

/-- The distance of each site's center from a solid wall: zero at every third site, and a
positive dyadic at the others. -/
def shearReach : SiteField flowCase.grid.shape ℚ :=
  fun i =>
    let k := flowCase.grid.shape.siteIndex i
    if k % 3 = 0 then 0 else ((k * 11 + 3) % 13 + 1 : ℕ) / 16

/-- The buffers of the wall shear stress for the case, with the axes that are periodic and the
viscosity. -/
def wallShearBuffers (periodic : Fin 3 → Bool) (viscosity : ℚ) : WallShearBuffers ℚ where
  velocity := faceBuffer flowCase.grid.shape flowCase.shearVelocity
  fluid := siteBuffer flowCase.grid.shape flowCase.fluid
  periodic := periodic
  viscosity := viscosity
  reach := siteBuffer flowCase.grid.shape flowCase.shearReach

/-- Whether a rational is the square of a rational. -/
def isSquare (s : ℚ) : Bool := Rat.sqrt s * Rat.sqrt s == s

/-- The fluid sites at which a sum of squares whose root the stress may take is not a
square. -/
def wallShearViolations : List ℕ :=
  (List.finRange flowCase.grid.shape.nx).flatMap fun x =>
    (List.finRange flowCase.grid.shape.ny).flatMap fun y =>
      (List.finRange flowCase.grid.shape.nz).filterMap fun z =>
        let i : flowCase.grid.shape.Sites := (x, y, z)
        let exact := isSquare (wholeSquare flowCase.grid flowCase.shearVelocity i) &&
          (List.finRange 3).all fun normal =>
            isSquare (tangentialSquare flowCase.grid flowCase.shearVelocity i normal)
        if flowCase.fluid i && !exact then some (flowCase.grid.shape.siteIndex i) else none

/-- A scalar flag as JSON, `1` where it holds. -/
def flag (held : Bool) : Json := Json.num (if held then 1 else 0)

/-- The case of the wall shear stress, or the sites at which a sum of squares is not a
square. -/
def wallShearCase (periodic : Fin 3 → Bool) (viscosity : ℚ) : Except String Case := do
  let violations := flowCase.wallShearViolations
  unless violations.isEmpty do
    throw s!"case '{flowCase.name}' has sums of squares that are not squares at sites \
      {violations}"
  let buffers := flowCase.wallShearBuffers periodic viscosity
  return {
    name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    inputs := [("velocity", rationals buffers.velocity), ("fluid", mask buffers.fluid),
      ("periodic_x", flag (periodic 0)), ("periodic_y", flag (periodic 1)),
      ("periodic_z", flag (periodic 2)), ("viscosity", rational viscosity),
      ("reach", rationals buffers.reach)]
    outputs := [("shear", wallShearBuffer flowCase.grid Rat.sqrt buffers,
      wallShearBoundBuffer flowCase.grid buffers)] }

end FlowCase

/-- The axes that are periodic and the viscosity of each flow case, in the order of
`flowCases`: the channel periodic along `z`, the grid one site deep along `z` periodic along
`y`, and the cube periodic along `x`. -/
def wallShearSettings : List ((Fin 3 → Bool) × ℚ) :=
  [(![false, false, true], 7 / 4), (![false, true, false], 3 / 2),
    (![true, false, false], 5 / 8)]

/-- The fixture of the wall shear stress. -/
def wallShearFixture : Fixture where
  path := "flow/resolved_flow_wall_shear.json"
  contract := wallShearContract
  cases := (flowCases.zip wallShearSettings).mapM fun (flowCase, periodic, viscosity) =>
    flowCase.wallShearCase periodic viscosity

end Oracle

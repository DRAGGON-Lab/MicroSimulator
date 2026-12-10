module

public import MicroSimulator.Contract.Buffer
public import Oracle.Fixture
public import Mathlib.Data.Fin.VecNotation
/-!
# The cases of the drift kernels

A drift case is a grid, which of its sites are solid, the velocity of every face, the drift's
description of the grid and the step, and a few cells, each with a center, a length, an axis, and
a radius. Every value is a dyadic rational with a small numerator, exact in binary32.

The cases are chosen so that the kernel's branches are decided on exact values: the points a
free cell samples lie where their coordinates and corner weights are exact. Their fields are
built from a few profiles, a shear along one axis and a uniform drift along another, so that the
samples, their gradients, and the midpoints are dyadic.
-/

@[expose] public section

open MicroSimulator MicroSimulator.Spec.Flow

namespace Oracle

/-- A cell of a drift case. -/
structure DriftCell where
  /-- whether the cell is fixed -/
  fixed : Bool := false
  /-- the center -/
  position : Fin 3 → ℚ
  /-- the length -/
  length : ℚ
  /-- the axis -/
  direction : Fin 3 → ℚ
  /-- the radius -/
  radius : ℚ

/-- A case of a drift kernel. -/
structure DriftCase where
  /-- the name of the case -/
  name : String
  /-- the number of sites along each axis -/
  shape : Shape
  /-- the spacing of each axis -/
  spacing : Fin 3 → ℚ
  /-- the center of the first site -/
  origin : Fin 3 → ℚ
  /-- whether the grid states that it has obstacles -/
  obstacles : Bool
  /-- whether the site at `(x, y, z)` is solid -/
  solid : ℕ → ℕ → ℕ → Bool
  /-- the velocity of the face of a component at `(x, y, z)` of the component's lattice -/
  velocity : Fin 3 → ℕ → ℕ → ℕ → ℚ
  /-- the step -/
  dt : ℚ
  /-- the cells -/
  cells : List DriftCell

namespace DriftCase

variable (driftCase : DriftCase)

/-- The velocity of every face. -/
def faces : FaceField driftCase.shape ℚ :=
  fun component i => driftCase.velocity component i.1.val i.2.1.val i.2.2.val

/-- Which sites are solid. -/
def solidSites : SiteField driftCase.shape Bool :=
  fun i => driftCase.solid i.1.val i.2.1.val i.2.2.val

end DriftCase

/-- A cell of four values: three components and a fourth. -/
def quad (v : Fin 3 → ℚ) (w : ℚ) : List ℚ := [v 0, v 1, v 2, w]

/-- A dyadic value from an index and a seed, spread over `[-5/2, 5/2]` in steps of `1/8`. -/
def driftDyadic (seed k : ℕ) : ℚ := (((k * 29 + 7 + seed * 11) % 41 : ℕ) : ℚ) / 8 - 5 / 2

/-- A field with no step in it: every value of a component its own dyadic, at faces the kernel
reads and faces it does not, from a seed. -/
def scattered (seed : ℕ) : Fin 3 → ℕ → ℕ → ℕ → ℚ :=
  fun component x y z => driftDyadic (seed + component.val) (x * 7 + y * 3 + z * 5)

/-- A shear along `y` of the `x` velocity, `u_x = s y` at the site centers, with a uniform drift
`c` along `y` and `w` along `z`. -/
def shear (s c w : ℚ) : Fin 3 → ℕ → ℕ → ℕ → ℚ :=
  fun component _ y _ => match component with
    | 0 => s * y
    | 1 => c
    | 2 => w

/-- A shear along `x` of the `y` velocity, `u_y = s x` at the site centers, with a uniform drift
`c` along `x` and `w` along `z`. -/
def crossShear (s c w : ℚ) : Fin 3 → ℕ → ℕ → ℕ → ℚ :=
  fun component x _ _ => match component with
    | 0 => c
    | 1 => s * x
    | 2 => w

/-- The cases of the drift kernels.

* An open box with no step, of anisotropic spacing and an origin off zero, its field scattered:
  rods of several shape factors at the box's interior and beyond its ends along every axis, an
  axis that is not a unit vector, a sphere, a fixed cell, and an axis with no direction. The
  grid states no obstacles, and solid sites the kernel must not read.
* A channel with obstacles and no step: points whose corners are partly solid, wholly solid, and
  split from the seed by a solid corner, so that the kept weights are divided by sums that are
  not powers of two, and a point whose two open corners, split by solid ones, weigh the same, so
  that the first is the seed.
* A shear with a step, `u_x = ¾ y` with a drift of `½` along `y`, one site deep along `z`: a
  sphere whose axis turns at the start so that the axis at the midpoint has a rational length,
  rods that start where the gradient vanishes, beyond the first site, and are carried into the
  shear, and rods beyond the last site.
* The same shear with obstacles: spheres and a rod carried next to a solid site, so that the
  samples at the midpoint are divided by the weights kept.
* A shear across, `u_y = 15/32 x` with drifts of `½` along `x` and `¼` along `z`, with a step: a
  rod along `x` whose spin and strain turn it the same way, so that its rate at the start, shape
  factor included, moves its axis at the midpoint to `(4/5, 3/5, 0)`. -/
def driftCases : List DriftCase := [
  { name := "open box, no step"
    shape := ⟨4, 3, 3⟩
    spacing := ![1 / 2, 1, 1 / 4]
    origin := ![1 / 4, -1 / 2, 0]
    obstacles := false
    solid := fun x y _ => x == 1 && y == 1
    velocity := scattered 3
    dt := 0
    cells := [
      { fixed := true, position := ![7 / 8, 1 / 2, 1 / 8], length := 3, direction := ![0, 0, 1],
        radius := 1 / 2 },
      { position := ![9 / 8, 1 / 4, 5 / 16], length := 3 / 2, direction := ![1, 0, 0],
        radius := 1 / 4 },
      { position := ![-1 / 2, 3 / 4, 3 / 8], length := 1, direction := ![3 / 8, 1 / 2, 0],
        radius := 1 / 2 },
      { position := ![3, 5 / 2, 1], length := 5 / 2, direction := ![0, -3 / 4, 1],
        radius := 1 / 4 },
      { position := ![5 / 4, 0, 1 / 4], length := 0, direction := ![0, 1, 0], radius := 1 / 2 },
      { position := ![1, 1, 1 / 4], length := 1, direction := ![0, 0, 0], radius := 1 / 2 },
      { position := ![1 / 2, -1, -1 / 2], length := 7 / 4, direction := ![0, 0, -1],
        radius := 1 / 8 }] },
  { name := "channel with obstacles"
    shape := ⟨5, 4, 2⟩
    spacing := ![1 / 2, 1 / 2, 1]
    origin := ![0, 0, 1 / 2]
    obstacles := true
    solid := fun x y z => (x == 2 && (y == 1 || y == 2)) || (x == 4 && y == 3 && z == 1) ||
      (x == 1 && y == 3 && z == 1)
    velocity := scattered 5
    dt := 0
    cells := [
      { position := ![3 / 4, 5 / 8, 3 / 4], length := 2, direction := ![0, 1, 0],
        radius := 1 / 4 },
      { position := ![1, 3 / 4, 1 / 2], length := 1, direction := ![1, 0, 0], radius := 1 / 2 },
      { position := ![15 / 8, 11 / 8, 5 / 4], length := 1 / 2, direction := ![0, 0, 1],
        radius := 1 / 4 },
      { position := ![1 / 4, 1 / 4, 1], length := 3, direction := ![-3 / 8, 0, 1 / 2],
        radius := 1 / 2 },
      { position := ![9 / 8, 1, 3 / 2], length := 1, direction := ![0, -1, 0], radius := 1 / 4 },
      { position := ![3 / 4, 5 / 4, 3 / 2], length := 1, direction := ![0, 0, 1],
        radius := 1 / 4 },
      { fixed := true, position := ![1, 1, 1], length := 1, direction := ![1, 0, 0],
        radius := 1 / 2 }] },
  { name := "shear with a step"
    shape := ⟨3, 6, 1⟩
    spacing := ![1 / 2, 1, 2]
    origin := ![0, 0, 0]
    obstacles := false
    solid := fun x y _ => x == 1 && y == 2
    velocity := shear (3 / 4) (1 / 2) (1 / 4)
    dt := 4
    cells := [
      { position := ![1 / 2, 2, 0], length := 0, direction := ![1, 0, 0], radius := 1 / 2 },
      { position := ![1 / 4, 3, 1], length := 0, direction := ![0, 1, 0], radius := 1 / 4 },
      { position := ![3 / 4, -1 / 2, 1 / 2], length := 3 / 2, direction := ![1, 0, 0],
        radius := 1 / 4 },
      { position := ![1 / 4, -1 / 2, 0], length := 1, direction := ![0, 1, 0], radius := 1 / 2 },
      { position := ![1 / 2, 3, -1], length := 1, direction := ![0, 0, 1], radius := 1 / 4 },
      { position := ![5 / 4, 11 / 2, 0], length := 2, direction := ![0, -1, 0],
        radius := 1 / 2 },
      { fixed := true, position := ![1 / 2, 2, 0], length := 2, direction := ![0, 1, 0],
        radius := 1 / 4 }] },
  { name := "shear with obstacles and a step"
    shape := ⟨8, 6, 1⟩
    spacing := ![1 / 2, 1, 2]
    origin := ![0, 0, 0]
    obstacles := true
    solid := fun x y _ => (x == 4 && (y == 1 || y == 3)) || (x == 6 && y == 3)
    velocity := shear (3 / 4) (1 / 2) (1 / 4)
    dt := 4
    cells := [
      { position := ![1 / 4, 1, 0], length := 0, direction := ![1, 0, 0], radius := 1 / 2 },
      { position := ![2, -1 / 2, 0], length := 3 / 2, direction := ![1, 0, 0],
        radius := 1 / 4 },
      { position := ![3 / 4, 3 / 2, 0], length := 0, direction := ![0, 1, 0],
        radius := 1 / 2 }] },
  { name := "cross shear with a step"
    shape := ⟨6, 8, 1⟩
    spacing := ![1, 1 / 2, 2]
    origin := ![0, 0, 0]
    obstacles := false
    solid := fun x y _ => x == 2 && y == 3
    velocity := crossShear (15 / 32) (1 / 2) (1 / 4)
    dt := 4
    cells := [
      { position := ![3 / 2, 1 / 2, 0], length := 1, direction := ![1, 0, 0],
        radius := 1 / 2 }] }]

end Oracle

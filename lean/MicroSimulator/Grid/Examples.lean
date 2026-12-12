module

public import MicroSimulator.Example /- Quantity, indicator -/
public import MicroSimulator.Grid.Fluid /- FluidGrid -/
public import Mathlib.Data.Fin.VecNotation /- ![a, b, c] -/

/-!
# The grids of the worked examples

Small devices, each with an inlet and an outlet at its two ends along `x`. Between them they hold
walls inside the fluid and at its edge, an axis one site deep, and spacings that differ.

The fields on them take values with few binary digits, so that floating-point numbers hold them
exactly, and each varies from place to place, so that a value read from the wrong place changes the
answer.
-/

@[expose] public section

namespace MicroSimulator.FluidGrid

/-- **A device with an inlet and an outlet** at its ends along `x`. -/
def device (shape : Shape) (h : Fin 3 → ℚ) (solid : ℕ → ℕ → ℕ → Bool) : FluidGrid ℚ :=
  around shape h (fun t => solid t.1 t.2.1 t.2.2) fun x => x.1 == 0

/-- A channel with a post in the stream and another at a wall, and three different spacings. -/
def channelWithPosts : FluidGrid ℚ :=
  device ⟨6, 7, 2⟩ ![3 / 4, 5 / 4, 1 / 2] fun x y z =>
    ((x == 2 || x == 3) && y == 3) || (x == 4 && y == 5 && z == 1)

/-- A channel one site deep. -/
def oneSiteDeep : FluidGrid ℚ :=
  device ⟨5, 4, 1⟩ ![1, 1 / 2, 2] fun x y _ => x == 2 && y == 1

/-- A cube with no solid in it. -/
def openCube : FluidGrid ℚ :=
  device ⟨3, 3, 3⟩ ![1, 1, 1] fun _ _ _ => false

/-- The open cube with its middle site marked solid, while the faces around it still carry flow. No
device has such a site. It asks whether a solid site's pressure is left unread and its divergence
left at zero. -/
def solidAmongFlow : FluidGrid ℚ :=
  { openCube with fluid := fun t => t != ((1, 1, 1) : Lattice 3 3 3) }

/-- A grid small enough to ask for each face alone. -/
def smallCorner : FluidGrid ℚ :=
  device ⟨3, 2, 2⟩ ![1, 1 / 2, 1 / 4] fun x y z => x == 1 && y == 0 && z == 0

/-- **The example grids**, with what each is. -/
def examples : List (String × FluidGrid ℚ) := [
  ("a channel with posts", channelWithPosts), ("a channel one site deep", oneSiteDeep),
  ("an open cube", openCube), ("a solid site among faces that carry flow", solidAmongFlow)]

variable (g : FluidGrid ℚ)

/-- **The same grid with its spacings as rounded numbers.** -/
def rounded (g : FluidGrid ℚ) : FluidGrid Rounded :=
  { g with h := fun axis => g.h axis }

/-- What every example says of its grid: the fluid sites, the faces that carry flow, and the faces
that touch fluid. -/
def masks : List (String × Quantity g.shape) := [
  ("fluid", .sites (indicator g.fluid)), ("carries flow", .faces (indicator g.carries)),
  ("touches fluid", .faces (indicator g.touchesFluid))]

/-- **An example on a grid**, from its name, the inputs it adds to the masks, and its answers. -/
def worked (name : String) (inputs : List (String × Quantity g.shape))
    (answers : List (String × Answer g.shape)) : Example where
  name := name
  shape := g.shape
  h := g.h
  inputs := g.masks ++ inputs
  answers := answers

/-- A number from a place and a seed, scattered over `0, …, n - 1`. The square makes the differences
between neighbors vary from place to place too. -/
def scatter (n seed : ℕ) {nx ny nz : ℕ} (i : Lattice nx ny nz) : ℚ :=
  (((i.1 * 5 + i.2.1 * 3 + i.2.2 * 7 + seed * 11 + 4) ^ 2 + i.2.1 * 2 + i.1) % n : ℕ)

/-- **A velocity**, between `-5/2` and `5/2`, and zero on the faces that carry no flow. -/
def velocity (x : g.shape.Face) : ℚ :=
  if g.carries x then scatter 41 x.1 x.2 / 8 - 5 / 2 else 0

/-- **A stream** that runs one way along every axis, between `1` and `3`, and zero on the faces
that carry no flow. -/
def stream (x : g.shape.Face) : ℚ :=
  if g.carries x then scatter 17 x.1 x.2 / 8 + 1 else 0

/-- **A pressure**, between `-5/2` and `5/2`, given in the solid too, where it must not be read. -/
def pressure (t : g.shape.Sites) : ℚ := scatter 41 3 t / 8 - 5 / 2

/-- **The share of each face that is open**, between `1/2` and `3/2`. -/
def openShare (x : g.shape.Face) : ℚ := scatter 9 x.1 x.2 / 8 + 1 / 2

/-- **One at a single place**, and zero elsewhere. -/
def unitAt {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℚ := Pi.single i 1

/-- The faces that carry flow. -/
def carryingFaces : List g.shape.Face := g.shape.faces.filter g.carries

end MicroSimulator.FluidGrid

module

public import MicroSimulator.Grid.Examples /- FluidGrid, the example grids -/
public import Mathlib.Analysis.Real.Sqrt /- √ -/

/-!
# The shear stress at a wall

Fluid that moves past a wall pulls on it, and whatever grows there feels the pull. The *shear
stress* is the viscosity `μ` times how fast the velocity falls toward the wall, where it vanishes.

The solver reports one stress for each site. It takes the velocity `c` at the middle of the site,
the mean of the two faces along each axis. Toward a wall half a spacing away the part of `c` that
runs along the wall falls to zero over `h / 2`, so the stress is `2 μ |c_t| / h`. Where the device
states another distance `r` from the site to a solid, the whole of `c` falls to zero over it, and
the stress is `μ |c| / r`. A site with several walls reports the largest stress.

A wall is a solid site, or the edge of the grid where no fluid crosses it and the axis does not
repeat.

The square root is an argument, because the worked examples are computed in rational numbers, whose
root is exact only for squares.
-/

@[expose] public section

namespace MicroSimulator.FluidGrid

section Definitions

variable {K : Type*} [Zero K] [Add K] [Mul K] [Div K] [OfNat K 2] [LT K] [DecidableLT K] [Max K]
  [DecidableEq K] (g : FluidGrid K) (root : K → K) (u : g.shape.Face → K) (periodic : Fin 3 → Bool)
  (μ : K) (r : g.shape.Sites → K)

/-- **The velocity at the middle of a site** along an axis. -/
def center (t : g.shape.Sites) (c : Fin 3) : K :=
  (u ⟨c, g.shape.lowerFace c t⟩ + u ⟨c, g.shape.upperFace c t⟩) / 2

/-- **The square of the velocity along a wall** that faces the axis `n`. -/
def alongSq (t : g.shape.Sites) (n : Fin 3) : K :=
  let sq (c : Fin 3) : K := if c = n then 0 else g.center u t c * g.center u t c
  sq 0 + sq 1 + sq 2

/-- **The stress of a site's velocity on a wall** in a direction, and zero where there is none. -/
def stressToward (t : g.shape.Sites) (d : Lattice.Direction) : K :=
  let plane := 2 * μ * root (g.alongSq u t d.1) / g.h d.1
  if g.shape.dim d.1 = 1 then 0
  else match Lattice.shift t d.1 d.2 with
    | some s =>
      if g.fluid s then 0
      else if 0 < r t then
        μ * root (g.center u t 0 * g.center u t 0 + g.center u t 1 * g.center u t 1 +
          g.center u t 2 * g.center u t 2) / r t
      else plane
    | none =>
      let edge := if d.2 then g.shape.upperFace d.1 t else g.shape.lowerFace d.1 t
      if periodic d.1 ∨ u ⟨d.1, edge⟩ ≠ 0 then 0 else plane

/-- **The wall shear stress at a site**: the largest of any wall beside it. -/
def wallShear (t : g.shape.Sites) : K :=
  let toward := g.stressToward root u periodic μ r t
  if g.fluid t then
    max (max (max (toward (0, false)) (toward (0, true)))
      (max (toward (1, false)) (toward (1, true)))) (max (toward (2, false)) (toward (2, true)))
  else 0

end Definitions

section Theorems

variable {g : FluidGrid ℝ} {u : g.shape.Face → ℝ} {periodic : Fin 3 → Bool} {μ : ℝ}
  {r : g.shape.Sites → ℝ} {t : g.shape.Sites}

/-- **No wall beside a fluid site feels more** than the stress the site reports. -/
theorem stressToward_le_wallShear (fluid : g.fluid t) (d : Lattice.Direction) :
    g.stressToward Real.sqrt u periodic μ r t d ≤ g.wallShear Real.sqrt u periodic μ r t := by
  obtain ⟨axis, up⟩ := d
  rw [wallShear, ite_eq_left fluid]
  fin_cases axis <;> cases up <;> simp

/-- **A stress is never negative.** -/
theorem stressToward_nonneg (μ_nonneg : 0 ≤ μ) (h_pos : ∀ axis, 0 < g.h axis)
    (d : Lattice.Direction) : 0 ≤ g.stressToward Real.sqrt u periodic μ r t d := by
  have := h_pos d.1
  unfold stressToward
  cases Lattice.shift t d.1 d.2 <;> dsimp only <;> split_ifs <;> positivity

/-- **Fluid at rest pulls on nothing.** -/
theorem wallShear_of_still (still : u = 0) : g.wallShear Real.sqrt u periodic μ r t = 0 := by
  have none_pulls : ∀ d, g.stressToward Real.sqrt u periodic μ r t d = 0 := fun d => by
    unfold stressToward
    cases Lattice.shift t d.1 d.2 <;> simp [alongSq, center, still]
  simp [wallShear, none_pulls]

end Theorems

section Examples

variable (g : FluidGrid ℚ)

/-- **A flow whose speeds are rational.** The velocity at the middle of every site vanishes along
the axis `still`, and is three and four times one number along the other two, so that every root
the stress takes is of a square. The number changes along `still`. Along each line the velocity
alternates between two values, whose mean is that at the middle. -/
def rationalSpeeds (still : Fin 3) (x : g.shape.Face) : ℚ :=
  let layer : ℚ := (Lattice.coordinate x.2 still % 4 + 1 : ℕ) / 8
  let middle := if x.1 = still then 0 else if x.1 = still + 1 then 3 * layer else -4 * layer
  let others := (List.finRange 3).filter (· ≠ x.1) |>.map (Lattice.coordinate x.2)
  let line := others.foldl (fun n c => 3 * n + c) x.1.val % 5
  let first : ℚ := if line < 2 then 0 else if line = 2 then 2 * middle else line / 4
  if Lattice.coordinate x.2 x.1 % 2 = 0 then first else 2 * middle - first

/-- **The stress at each site**, worked out on a grid. -/
def wallShearOf (name : String) (still : Fin 3) (μ : ℚ) : Example :=
  let u := g.rationalSpeeds still
  let periodic (axis : Fin 3) : Bool := axis == still + 1
  let flag (axis : Fin 3) : Quantity g.shape := .number (if periodic axis then 1 else 0)
  let r (t : g.shape.Sites) : ℚ := scatter 5 9 t / 4
  g.worked name [("velocity", .faces u), ("repeats along x", flag 0), ("repeats along y", flag 1),
      ("repeats along z", flag 2), ("viscosity", .number μ), ("distance to a solid", .sites r)]
    [("wall shear", .ofSites (g.rounded.wallShear Rounded.sqrt (u ·) periodic μ (r ·)))]

/-- **The worked examples of the wall shear stress**: on each grid, a flow still along each axis. -/
def wallShearExamples : List Example :=
  examples.flatMap fun (name, g) =>
    [g.wallShearOf name 0 (7 / 4), g.wallShearOf name 1 (3 / 2), g.wallShearOf name 2 (5 / 8)]

end Examples

end MicroSimulator.FluidGrid

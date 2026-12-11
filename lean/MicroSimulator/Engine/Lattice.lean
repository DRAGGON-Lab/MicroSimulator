module

public import MicroSimulator.Engine.Layout /- Lattice -/
public import Mathlib.Data.Nat.Dist /- Nat.dist -/
public import Mathlib.Basic.Real.Basic /- ℝ -/

/-!
# The lattice

The engine's grid is a rectangular *lattice* of `nx × ny × nz` sites. Two sites are *neighbors*
when they are one step apart along exactly one axis, which is to say that the differences of
their three indices sum to one. Each site has at most six neighbors, and the face between two
neighbors is the only kind of face there is. A device marks each site as fluid or solid, and a
face is *open* between two neighboring fluid sites. The spacing between two neighbors is the
spacing of the axis along which they differ.

`Transport.Scheme.Lattice` makes the lattice a transport grid, and `Flow.Scheme.Depth.Lattice`
makes its columns a pressure grid.
-/

@[expose] public section

namespace MicroSimulator

namespace Lattice

variable {nx ny nz : ℕ}

/-- **Neighbors.** Two sites one step apart along exactly one axis. -/
def IsNeighbor (a b : Lattice nx ny nz) : Prop :=
  (a.1 : ℕ).dist b.1 + (a.2.1 : ℕ).dist b.2.1 + (a.2.2 : ℕ).dist b.2.2 = 1

instance (a b : Lattice nx ny nz) : Decidable (IsNeighbor a b) :=
  inferInstanceAs (Decidable (_ = 1))

/-- Being neighbors is mutual. -/
theorem isNeighbor_comm (a b : Lattice nx ny nz) : IsNeighbor a b ↔ IsNeighbor b a := by
  unfold IsNeighbor
  rw [Nat.dist_comm (a.1 : ℕ), Nat.dist_comm (a.2.1 : ℕ), Nat.dist_comm (a.2.2 : ℕ)]

/-- No site is its own neighbor. -/
theorem not_isNeighbor_self (a : Lattice nx ny nz) : ¬ IsNeighbor a a := by
  simp [IsNeighbor]

/-- **Open faces.** The face between two neighboring fluid sites. -/
def IsOpen (fluid : Lattice nx ny nz → Prop) (a b : Lattice nx ny nz) : Prop :=
  IsNeighbor a b ∧ fluid a ∧ fluid b

instance (fluid : Lattice nx ny nz → Prop) [DecidablePred fluid] (a b : Lattice nx ny nz) :
    Decidable (IsOpen fluid a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Being joined by an open face is mutual. -/
theorem isOpen_comm (fluid : Lattice nx ny nz → Prop) (a b : Lattice nx ny nz) :
    IsOpen fluid a b ↔ IsOpen fluid b a := by
  unfold IsOpen
  rw [isNeighbor_comm a b]
  tauto

end Lattice

open _root_.MicroSimulator.Lattice

/-- **The spacing between two neighbors**: the spacing of the axis along which they differ. -/
def faceSpacing {nx ny nz : ℕ} (hx hy hz : ℝ) (a b : Lattice nx ny nz) : ℝ :=
  if a.1 ≠ b.1 then hx else if a.2.1 ≠ b.2.1 then hy else hz

/-- The spacing between two sites does not depend on their order. -/
theorem faceSpacing_comm {nx ny nz : ℕ} (hx hy hz : ℝ) (a b : Lattice nx ny nz) :
    faceSpacing hx hy hz a b = faceSpacing hx hy hz b a := by
  unfold faceSpacing
  simp only [ne_comm (a := a.1), ne_comm (a := a.2.1)]

end MicroSimulator

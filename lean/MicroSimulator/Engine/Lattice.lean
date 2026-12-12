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

An axis may be *periodic*, and then its last site is the neighbor of its first. The difference of
two indices along it is the shorter way around. On a periodic axis of three sites or more the
neighbors of a site below and above differ, so a pair of neighbors still shares one face; on one of
two sites they are the same site, and the two faces between the pair count here as one.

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

/-- **The steps between two indices** of an axis of `n` sites: their difference, or the shorter way
around where the axis is periodic. -/
def axisSteps (periodic : Bool) (n i j : ℕ) : ℕ :=
  if periodic then min (i.dist j) (n - i.dist j) else i.dist j

/-- The steps between two indices do not depend on their order. -/
theorem axisSteps_comm (periodic : Bool) (n i j : ℕ) :
    axisSteps periodic n i j = axisSteps periodic n j i := by
  simp only [axisSteps, Nat.dist_comm i j]

/-- **Neighbors on a lattice with periodic axes.** Two sites one step apart along exactly one axis,
where the step around a periodic axis counts. -/
def IsWrappedNeighbor (periodic : Fin 3 → Bool) (a b : Lattice nx ny nz) : Prop :=
  axisSteps (periodic 0) nx a.1 b.1 + axisSteps (periodic 1) ny a.2.1 b.2.1 +
    axisSteps (periodic 2) nz a.2.2 b.2.2 = 1

instance (periodic : Fin 3 → Bool) (a b : Lattice nx ny nz) :
    Decidable (IsWrappedNeighbor periodic a b) :=
  inferInstanceAs (Decidable (_ = 1))

/-- **Without a periodic axis the neighbors are the lattice's.** -/
theorem isWrappedNeighbor_iff (a b : Lattice nx ny nz) :
    IsWrappedNeighbor (fun _ => false) a b ↔ IsNeighbor a b := by
  simp [IsWrappedNeighbor, IsNeighbor, axisSteps]

/-- **The first and the last site of a periodic axis are neighbors.** -/
theorem isWrappedNeighbor_wrap {periodic : Fin 3 → Bool} (wraps : periodic 0 = true)
    (wide : 2 ≤ nx) (y : Fin ny) (z : Fin nz) :
    IsWrappedNeighbor periodic ((⟨0, by omega⟩ : Fin nx), y, z)
      ((⟨nx - 1, by omega⟩ : Fin nx), y, z) := by
  have steps : min (Nat.dist 0 (nx - 1)) (nx - Nat.dist 0 (nx - 1)) = 1 := by
    rw [Nat.dist_eq_sub_of_le (Nat.zero_le _)]
    omega
  have none : ∀ (p : Bool) (n i : ℕ), axisSteps p n i i = 0 := by
    intro p n i
    cases p <;> simp [axisSteps]
  simp only [IsWrappedNeighbor, none, add_zero]
  simpa only [axisSteps, wraps, ↓reduceIte] using steps

/-- **Open faces on a lattice with periodic axes.** The face between two neighboring fluid
sites. -/
def IsOpen (periodic : Fin 3 → Bool) (fluid : Lattice nx ny nz → Prop) (a b : Lattice nx ny nz) :
    Prop :=
  IsWrappedNeighbor periodic a b ∧ fluid a ∧ fluid b

instance (periodic : Fin 3 → Bool) (fluid : Lattice nx ny nz → Prop) [DecidablePred fluid]
    (a b : Lattice nx ny nz) : Decidable (IsOpen periodic fluid a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Being joined by an open face is mutual. -/
theorem isOpen_comm (periodic : Fin 3 → Bool) (fluid : Lattice nx ny nz → Prop)
    (a b : Lattice nx ny nz) : IsOpen periodic fluid a b ↔ IsOpen periodic fluid b a := by
  unfold IsOpen IsWrappedNeighbor
  rw [axisSteps_comm _ _ (a.1 : ℕ), axisSteps_comm _ _ (a.2.1 : ℕ), axisSteps_comm _ _ (a.2.2 : ℕ)]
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

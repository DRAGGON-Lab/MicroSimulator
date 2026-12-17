module

public import MicroSimulator.Grid.Lattice /- Lattice -/
public import MicroSimulator.Transport.FaceFlux /- TransportGrid -/
public import Mathlib.Data.Nat.Dist /- Nat.dist -/

/-!
# The lattice is a transport grid

`TransportGrid` is stated over any finite set of sites, so that no theorem depends on the shape of
the grid. A box of sites becomes one by saying which pairs of sites share a face. Two sites are
*neighbors* when they are one step apart along exactly one axis, and on a periodic axis the step may
go around, which makes the last site a neighbor of the first. The face between two neighboring fluid
sites is open, with the conductance `D / h²` for the spacing `h` of the axis between them. Every
other pair shares nothing, so a solid site exchanges nothing.

The conservation and positivity theorems of `FaceFlux` and `TimeStep` then hold on the lattice. A
face that a site shares with a reservoir beyond the lattice is not a face between sites: what leaves
through it is part of the site's loss `λ`, and what enters is part of its source.
-/

@[expose] public section

namespace MicroSimulator

namespace Lattice

variable {nx ny nz : ℕ}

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
def IsNeighbor (periodic : Fin 3 → Bool) (a b : Lattice nx ny nz) : Prop :=
  axisSteps (periodic 0) nx a.1 b.1 + axisSteps (periodic 1) ny a.2.1 b.2.1 +
    axisSteps (periodic 2) nz a.2.2 b.2.2 = 1

instance (periodic : Fin 3 → Bool) (a b : Lattice nx ny nz) : Decidable (IsNeighbor periodic a b) :=
  inferInstanceAs (Decidable (_ = 1))

/-- **Open faces on a lattice with periodic axes.** The face between two neighboring fluid
sites. -/
def IsOpen (periodic : Fin 3 → Bool) (fluid : Lattice nx ny nz → Prop) (a b : Lattice nx ny nz) :
    Prop :=
  IsNeighbor periodic a b ∧ fluid a ∧ fluid b

instance (periodic : Fin 3 → Bool) (fluid : Lattice nx ny nz → Prop) [DecidablePred fluid]
    (a b : Lattice nx ny nz) : Decidable (IsOpen periodic fluid a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Being joined by an open face is mutual. -/
theorem isOpen_comm (periodic : Fin 3 → Bool) (fluid : Lattice nx ny nz → Prop)
    (a b : Lattice nx ny nz) : IsOpen periodic fluid a b ↔ IsOpen periodic fluid b a := by
  unfold IsOpen IsNeighbor
  rw [axisSteps_comm _ _ (a.1 : ℕ), axisSteps_comm _ _ (a.2.1 : ℕ), axisSteps_comm _ _ (a.2.2 : ℕ)]
  tauto

/-- **The spacing between two neighbors**: that of the axis along which they differ. -/
def spacing {K : Type*} (h : Fin 3 → K) (a b : Lattice nx ny nz) : K :=
  if a.1 ≠ b.1 then h 0 else if a.2.1 ≠ b.2.1 then h 1 else h 2

/-- The spacing between two sites does not depend on their order. -/
theorem spacing_comm {K : Type*} (h : Fin 3 → K) (a b : Lattice nx ny nz) :
    spacing h a b = spacing h b a := by
  unfold spacing
  simp only [ne_comm (a := a.1), ne_comm (a := a.2.1)]

end Lattice

open MicroSimulator.Lattice

/-- **The transport grid of a lattice**, with a spacing `h` along each axis and the flow a velocity
field states through each face. -/
def latticeTransportGrid {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {nx ny nz : ℕ} (D : K) (h : Fin 3 → K) (D_nonneg : 0 ≤ D)
    (periodic : Fin 3 → Bool) (fluid : Lattice nx ny nz → Prop) [DecidablePred fluid]
    (flow : Lattice nx ny nz → Lattice nx ny nz → K) (flow_antisymm : ∀ a b, flow a b = -flow b a)
    (lam : Lattice nx ny nz → K) (lam_nonneg : ∀ a, 0 ≤ lam a) :
    TransportGrid (Lattice nx ny nz) K where
  k a b := if IsOpen periodic fluid a b then D / spacing h a b ^ 2 else 0
  u a b := if IsOpen periodic fluid a b then flow a b else 0
  lam := lam
  k_symm a b := by simp only [isOpen_comm periodic fluid a b, spacing_comm h a b]
  k_nonneg a b := by split_ifs <;> positivity
  u_antisymm a b := by
    simp only [isOpen_comm periodic fluid a b]
    split_ifs
    · exact flow_antisymm a b
    · exact neg_zero.symm
  lam_nonneg := lam_nonneg

end MicroSimulator

module

public import MicroSimulator.Scheme.Flow.PressureGrid /- PressureGrid, harmonicMean -/
public import MicroSimulator.Scheme.Transport.FaceFlux /- TransportGrid -/
public import Mathlib.Data.Nat.Dist /- Nat.dist -/

/-!
# The lattice

`TransportGrid` and `PressureGrid` are stated over any finite set of sites, so that no theorem
depends on the shape of the grid. The engine's grid is a rectangular *lattice* of
`nx × ny × nz` sites, and this module shows that it is one of them.

Two sites of the lattice are *neighbors* when they are one step apart along exactly one axis,
which is to say that the differences of their three indices sum to one. Each site has at most six
neighbors, and the face between two neighbors is the only kind of face there is.

A device marks each site as fluid or solid. The lattice becomes a transport grid by giving the
face between two neighboring fluid sites the conductance `D / h²`, for the spacing `h` of the
axis along which they differ, and the flow the velocity field
states for it, and every other pair of sites nothing: a face with solid on either side is closed.
The columns of a shallow device become a pressure grid by giving the face between two neighboring
columns the harmonic mean of their conductances.

So the conservation and positivity theorems of `FaceFlux` and `TimeStep`, and the symmetry and
maximum principle of `PressureGrid`, hold for the grids the engine solves on.
-/

@[expose] public section

namespace MicroSimulator

/-- **The lattice** of `nx × ny × nz` sites. -/
abbrev Lattice (nx ny nz : ℕ) : Type :=
  Fin nx × Fin ny × Fin nz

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

/-- **The transport grid of a lattice with a spacing along each axis.** Neighboring fluid sites
share a face of conductance `D / h²`, for the spacing `h` of the axis along which they differ. -/
noncomputable def anisotropicTransportGrid {nx ny nz : ℕ} (D hx hy hz : ℝ) (D_nonneg : 0 ≤ D)
    (fluid : Lattice nx ny nz → Prop) [DecidablePred fluid]
    (flow : Lattice nx ny nz → Lattice nx ny nz → ℝ) (flow_antisymm : ∀ a b, flow a b = -flow b a)
    (lam : Lattice nx ny nz → ℝ) (lam_nonneg : ∀ a, 0 ≤ lam a) :
    TransportGrid (Lattice nx ny nz) where
  k a b := if IsOpen fluid a b then D / faceSpacing hx hy hz a b ^ 2 else 0
  u a b := if IsOpen fluid a b then flow a b else 0
  lam := lam
  k_symm a b := by
    simp only [isOpen_comm fluid a b, faceSpacing_comm hx hy hz a b]
  k_nonneg a b := by
    split_ifs
    · positivity
    · exact le_rfl
  u_antisymm a b := by
    simp only [isOpen_comm fluid a b]
    split_ifs
    · exact flow_antisymm a b
    · exact neg_zero.symm
  lam_nonneg := lam_nonneg

/-- **The transport grid of a lattice.** Neighboring fluid sites share a face of conductance
`D / h²` that carries the flow the velocity field states; every other face is closed. -/
noncomputable def latticeTransportGrid {nx ny nz : ℕ} (D h : ℝ) (D_nonneg : 0 ≤ D)
    (fluid : Lattice nx ny nz → Prop) [DecidablePred fluid]
    (flow : Lattice nx ny nz → Lattice nx ny nz → ℝ) (flow_antisymm : ∀ a b, flow a b = -flow b a)
    (lam : Lattice nx ny nz → ℝ) (lam_nonneg : ∀ a, 0 ≤ lam a) :
    TransportGrid (Lattice nx ny nz) where
  k a b := if IsOpen fluid a b then D / h ^ 2 else 0
  u a b := if IsOpen fluid a b then flow a b else 0
  lam := lam
  k_symm a b := by
    simp only [isOpen_comm fluid a b]
  k_nonneg a b := by
    split_ifs
    · positivity
    · exact le_rfl
  u_antisymm a b := by
    simp only [isOpen_comm fluid a b]
    split_ifs
    · exact flow_antisymm a b
    · exact neg_zero.symm
  lam_nonneg := lam_nonneg

/-- **A face with solid on either side is closed.** -/
theorem latticeTransportGrid_k_of_solid {nx ny nz : ℕ} {D h : ℝ} {D_nonneg : 0 ≤ D}
    {fluid : Lattice nx ny nz → Prop} [DecidablePred fluid]
    {flow : Lattice nx ny nz → Lattice nx ny nz → ℝ} {flow_antisymm : ∀ a b, flow a b = -flow b a}
    {lam : Lattice nx ny nz → ℝ} {lam_nonneg : ∀ a, 0 ≤ lam a} {a b : Lattice nx ny nz}
    (solid : ¬ fluid a) :
    (latticeTransportGrid D h D_nonneg fluid flow flow_antisymm lam lam_nonneg).k a b = 0 := by
  have closed : ¬ IsOpen fluid a b := fun open_face => solid open_face.2.1
  change (if IsOpen fluid a b then D / h ^ 2 else 0) = 0
  simp only [closed, ↓reduceIte]

/-- **The pressure grid of the columns of a shallow device.** Neighboring columns share a face
whose conductance is the harmonic mean of theirs over the square of the spacing along the axis
that joins them. The columns are a lattice one site deep. -/
noncomputable def columnPressureGrid {nx ny : ℕ} (hx hy : ℝ) (conductance : Lattice nx ny 1 → ℝ)
    (conductance_nonneg : ∀ a, 0 ≤ conductance a) : PressureGrid (Lattice nx ny 1) where
  w a b :=
    if IsNeighbor a b then
      harmonicMean (conductance a) (conductance b) / faceSpacing hx hy 1 a b ^ 2
    else 0
  w_symm a b := by
    simp only [isNeighbor_comm a b, harmonicMean_comm (a := conductance a),
      faceSpacing_comm hx hy 1 a b]
  w_nonneg a b := by
    split_ifs
    · exact div_nonneg (harmonicMean_nonneg (conductance_nonneg a) (conductance_nonneg b))
        (sq_nonneg _)
    · exact le_rfl

/-- **A column of no conductance is closed on every side.** -/
theorem columnPressureGrid_w_of_closed {nx ny : ℕ} {hx hy : ℝ}
    {conductance : Lattice nx ny 1 → ℝ} {conductance_nonneg : ∀ a, 0 ≤ conductance a}
    {a b : Lattice nx ny 1} (closed : conductance a = 0) :
    (columnPressureGrid hx hy conductance conductance_nonneg).w a b = 0 := by
  change (if IsNeighbor a b then
    harmonicMean (conductance a) (conductance b) / faceSpacing hx hy 1 a b ^ 2 else 0) = 0
  rw [closed, harmonicMean_zero_left, zero_div]
  split_ifs <;> rfl

end MicroSimulator

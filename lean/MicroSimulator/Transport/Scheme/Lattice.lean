module

public import MicroSimulator.Engine.Lattice /- IsOpen, faceSpacing -/
public import MicroSimulator.Transport.Scheme.FaceFlux /- TransportGrid -/

/-!
# The lattice is a transport grid

`TransportGrid` is stated over any finite set of sites, so that no theorem depends on the shape
of the grid. The lattice becomes a transport grid by giving the face between two neighboring fluid
sites the conductance `D / h²`, for the spacing `h` of the axis along which they differ, and the
flow the velocity field states for it, and every other pair of sites nothing: a face with solid on
either side is closed. So the conservation and positivity theorems of `FaceFlux` and `TimeStep`
hold for the grids the engine solves on.
-/

@[expose] public section

namespace MicroSimulator

open _root_.MicroSimulator.Lattice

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

end MicroSimulator

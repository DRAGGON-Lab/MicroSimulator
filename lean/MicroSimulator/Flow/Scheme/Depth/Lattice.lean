module

public import MicroSimulator.Engine.Lattice /- IsNeighbor, faceSpacing -/
public import MicroSimulator.Flow.Scheme.PressureGrid /- PressureGrid, harmonicMean -/

/-!
# The columns of a shallow device are a pressure grid

`PressureGrid` is stated over any finite set of sites. The columns of a shallow device are a
lattice one site deep, and they become a pressure grid by giving the face between two neighboring
columns the harmonic mean of their conductances over the square of the spacing between them. So
the symmetry and maximum principle of `PressureGrid` hold between the columns of the grids the
depth-averaged solver solves on. The boundary is not part of this grid: an open end of a column
enters the solver's system through its boundary conductance, which
`Flow.Kernels.Depth.Operator.Bridge` covers.
-/

@[expose] public section

namespace MicroSimulator

open _root_.MicroSimulator.Lattice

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

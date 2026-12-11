module

public import MicroSimulator.Flow.Scheme.PressureGrid /- harmonicMean -/

/-!
# The flux between two columns of the shallow solver

The depth-averaged solver carries fluid between two neighboring columns in proportion to the
harmonic mean of their conductances, driven by the fall of the pressure between them and by the
mean of the forces of their cells. This module states that flux, `shallowFaceFlux`, and the
conductance of a column with cells, `shallowConductance`, and inverts the flux for the fall of the
pressure: half of each column lies between the two centers, and the two halves resist in series.
-/

@[expose] public section

namespace MicroSimulator

/-- **The flux through the face between two columns** of the shallow solver: the harmonic mean
of their conductances times the fall of the pressure over the spacing, and the same mean times
the mean of the forces of their cells. The engine computes the first part in `velocity` of
`DepthAveragedFlowSystem` and the second in `body_flux`, in `cpp/core/flow_depth_system.hpp`,
with `harmonic_mean` of `cpp/core/flow_grid.hpp`. -/
noncomputable def shallowFaceFlux (h cl cu pl pu fl fu : ℝ) : ℝ :=
  -harmonicMean cl cu * (pu - pl) / h + harmonicMean cl cu * (fl / 2 + fu / 2)

/-- **The conductance of a column with cells**, `c₀ / (1 + H² d / 12)` for the conductance `c₀`
of the empty column, the gap `H` and the depth-averaged drag `d`. The engine computes it in the
constructor of `ShallowFlowReduction`, as `conductance_`, in
`cpp/core/flow_depth_system.hpp`. -/
noncomputable def shallowConductance (c₀ H d : ℝ) : ℝ :=
  c₀ / (1 + H ^ 2 * d / 12)

variable {h cl cu pl pu fl fu c₀ H d : ℝ}

/-- **The fall of the pressure across a face**, from its flux: the flux times the mean of the
resistances of the two columns, less the mean of the forces of their cells, times the spacing.
Half of each column lies between the two centers, and the two halves resist in series. -/
theorem sub_eq_of_shallowFaceFlux (h_ne_zero : h ≠ 0) (cl_pos : 0 < cl) (cu_pos : 0 < cu) :
    pl - pu = h * (shallowFaceFlux h cl cu pl pu fl fu * ((1 / cl + 1 / cu) / 2)
      - (fl + fu) / 2) := by
  have sum_pos : 0 < cl + cu := by linarith
  unfold shallowFaceFlux harmonicMean
  simp only [sum_pos, ↓reduceIte]
  field_simp
  ring

/-- **The resistance of a column with cells** is that of its floor and roof and that of its
cells, added: `1 / c = 1 / c₀ + H² d / (12 c₀)`. -/
theorem one_div_shallowConductance (c₀_ne_zero : c₀ ≠ 0) (d_nonneg : 0 ≤ d) :
    1 / shallowConductance c₀ H d = 1 / c₀ + H ^ 2 * d / (12 * c₀) := by
  have resistance_pos : 0 < 1 + H ^ 2 * d / 12 := by positivity
  unfold shallowConductance
  field_simp

/-- The conductance of a column with cells is positive. -/
theorem shallowConductance_pos (c₀_pos : 0 < c₀) (d_nonneg : 0 ≤ d) :
    0 < shallowConductance c₀ H d := by
  unfold shallowConductance
  positivity

end MicroSimulator

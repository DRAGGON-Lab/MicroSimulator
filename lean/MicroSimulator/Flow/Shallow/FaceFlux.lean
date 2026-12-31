module

public import MicroSimulator.Flow.Resolved.Forcing /- force -/
public import Mathlib.Tactic.FieldSimp /- field_simp -/
public import Mathlib.Tactic.Linarith /- linarith, nlinarith -/
public import Mathlib.Tactic.Positivity /- positivity -/
public import Mathlib.Tactic.Ring /- ring -/

/-!
# The flow between the sites of a shallow device

The shallow solver holds one pressure for each site of fluid, or one for each column where every
column has the same depth and no cell holds the fluid back. Fluid moves between two neighbors
through the face they share, as Darcy's law has it: the *mobility* `m` of the face times the force
on it, the fall of the pressure across the face and the push of the cells.

Each site has the mobility of its column, less what the cells there take from it. Half of each of
two neighbors lies between their centers, and two conductors in series conduct as the *harmonic
mean* of the two, `2ab / (a + b)`. A site of no mobility, which is how a wall enters, closes the
face, and a shallow column beside a deep one limits the flow between them. At an open edge of the
grid there is half a site alone. The cells push the fluid of each half site between the two
pressures, so a face takes half of the push of each site beside it, `FluidGrid.halvesBeside`.

Cells lower the mobility of a site: their resistance and that of the floor and roof add.
-/

@[expose] public section

namespace MicroSimulator

/-- **The harmonic mean**, `2ab / (a + b)`, and zero where both are zero. -/
def harmonicMean {K : Type*} [Zero K] [Add K] [Mul K] [Div K] [OfNat K 2] [LT K] [DecidableLT K]
    (a b : K) : K :=
  if 0 < a + b then 2 * a * b / (a + b) else 0

/-- **The mobility of a face** from those of the sites: the harmonic mean between two sites, and
twice that of its one site at an open edge, which is half a spacing away. -/
def FluidGrid.faceMobility {K : Type*} [Zero K] [Add K] [Mul K] [Div K] [OfNat K 2] [LT K]
    [DecidableLT K] (g : FluidGrid K) (m : g.shape.Sites → K) (x : g.shape.Face) : K :=
  match g.shape.lowerSite x.1 x.2, g.shape.upperSite x.1 x.2 with
  | some s, some t => harmonicMean (m s) (m t)
  | some t, none | none, some t => 2 * m t
  | none, none => 0

/-- **The shallow velocity on a face** that carries flow: its mobility times the force on it, which
is the fall of the pressure and the push of the cells in the half sites beside it. -/
def FluidGrid.shallowVelocity {K : Type*} [Zero K] [Add K] [Sub K] [Mul K] [Div K] [OfNat K 2]
    [LT K] [DecidableLT K] (g : FluidGrid K) (m p : g.shape.Sites → K) (held : g.shape.Face → K)
    (pushes : Fin 3 → g.shape.Sites → K) (x : g.shape.Face) : K :=
  if g.carries x then g.faceMobility m x * (g.force p held 0 x + g.halvesBeside (pushes x.1) x)
  else 0

/-- **The flux between two columns** whose mobilities are `cl` and `cu` a distance `h` apart, with
pressures `pl` and `pu`, and cells that push by `fl` and `fu`. -/
noncomputable def shallowFaceFlux (h cl cu pl pu fl fu : ℝ) : ℝ :=
  harmonicMean cl cu * ((pl - pu) / h + (fl + fu) / 2)

/-- **The conductance of a site with cells**, `c₀ / (1 + H² d / 12)`, for the conductance `c₀` of
the empty site, the gap `H` and the drag `d` of the cells there. -/
noncomputable def shallowConductance (c₀ H d : ℝ) : ℝ :=
  c₀ / (1 + H ^ 2 * d / 12)

section HarmonicMean

variable {a b : ℝ}

/-- The harmonic mean does not depend on the order of its arguments. -/
theorem harmonicMean_comm : harmonicMean a b = harmonicMean b a := by
  unfold harmonicMean
  rw [add_comm b a]
  split_ifs
  · ring
  · rfl

/-- **A closed column closes the face.** -/
theorem harmonicMean_zero_left : harmonicMean 0 b = 0 := by
  unfold harmonicMean
  split_ifs <;> simp

/-- **Two conductors in series.** Half of each column lies between two centers, with conductances
`2a` and `2b`, and in series they conduct as the harmonic mean:
`1 / (1/(2a) + 1/(2b)) = 2ab / (a + b)`. -/
theorem harmonicMean_series (a_pos : 0 < a) (b_pos : 0 < b) :
    harmonicMean a b = 1 / (1 / (2 * a) + 1 / (2 * b)) := by
  have sum_pos : 0 < a + b := by linarith
  unfold harmonicMean
  simp only [sum_pos, ↓reduceIte]
  field_simp
  ring

/-- **The shallower column limits the flux.** The mean is at most twice the smaller of the two. -/
theorem harmonicMean_le_two_mul (a_nonneg : 0 ≤ a) :
    harmonicMean a b ≤ 2 * a := by
  unfold harmonicMean
  split_ifs with sum_pos
  · rw [div_le_iff₀ sum_pos]
    nlinarith
  · linarith

/-- The harmonic mean of conductances is not negative. -/
theorem harmonicMean_nonneg (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b) : 0 ≤ harmonicMean a b := by
  unfold harmonicMean
  split_ifs
  · positivity
  · exact le_rfl

end HarmonicMean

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

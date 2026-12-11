module

public import MicroSimulator.Flow.Model.Examples.BrinkmanClosure /- the closure and its bound -/
public import MicroSimulator.Coupling.Scheme.Exchange /- spread, sum_spread -/
public import MicroSimulator.Flow.Scheme.PressureGrid /- PressureGrid, harmonicMean -/
public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_range_sub' -/
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic /- LinearMap.injective_iff_surjective -/

/-!
# The force of cells on the shallow solver

Cells in a gap act on the fluid twice. Their drag density `d`, averaged over the depth, lowers
the mobility of the column, and what they exert besides, the *source* `s` averaged over the depth,
drives the column as a pressure gradient does. Both are stated over the viscosity, as the engine
holds them, so the force on a unit volume of fluid is `μ s`.

## The column

The shallow solver works in units of the tallest column, of gap `Hmax`: a pressure of the reduced
system is a pressure in pascals over `12μ / Hmax²`. A column of gap `H` has the conductance and
the force

  `c = H (H / Hmax)² / (1 + H² d / 12)`,   `F = (Hmax² / 12) s`,

and carries the flux `c (F - ∇P)` for the reduced pressure `P`. In pascals that is

  `q = -H m (∇p - μ s)`,   `m = (H² / 12μ) / (1 + H² d / 12)`,

the flux of `Shallow` with the force `μ s` beside the pressure gradient, and a force along an
axis drives a flux along it.

## Where the rule comes from

For flow between two plates through a uniform bed of drag density `k²`, under a pressure that
falls by `G` per unit length and a uniform force `f` on a unit volume along the channel, the
balance of momentum is `μ (u'' - k² u) + f = -G`. The profile of `BrinkmanChannel` for the fall
`G + f` solves it: a force acts exactly as a fall of pressure does, and the flux through the
depth is the sum of the flux the pressure drives and the flux the force drives. The solver does
not carry that flux. It carries `H m (G + f)` with the series closure `m` of `Shallow`, and
`BrinkmanClosure` bounds the difference: with `a = k H / 2`,

  `|H m (G + f) - ∫₀ᴴ u| ≤ (2 |G + f| / (μ k³)) a⁵ (1 + 2a²) / (15 (3 + a²))`,

and the closure never carries less than the exact profile in the direction of the drive.

## The faces

Between two columns of conductances `a` and `b`, a spacing `Δ` apart, the flux is

  `-hm(a, b) (p_b - p_a) / Δ + hm(a, b) (F_a + F_b) / 2`,

the harmonic mean of the conductances times the arithmetic mean of the forces. An open face of
the boundary holds a pressure `P` half a spacing from the center of its column and carries
`±(2c / Δ) (P - p) + c F`. The interior rule is the boundary rule applied to each of the two
half columns, meeting at one pressure on the face: the two halves are conductors in series, each
driven by its own force.

## The pressure system

A *forced pressure grid* is a `PressureGrid` with, for each column, the conductance `b ≥ 0` to a
pressure `P` held beyond its open faces, and with the flux `g_ij = -g_ji` the force drives
through each face and `e_i` out through the open faces. The engine solves

  `(A p)_i = (L p)_i + b_i p_i = b_i P_i - (Σ_j g_ij + e_i)`.

The force is in the right-hand side alone, as the divergence of the flux it drives, so the
operator keeps what `PressureGrid` proves of it: it is symmetric and positive, and on a connected
grid with one held pressure it is definite, so there is exactly one solution. A pressure solves
the system exactly when the whole flux, the part the pressure drives and the part the force
drives, balances at every column. What then leaves through the open faces sums to zero. The
engine solves the forced system with every held pressure at zero and adds the result to the
solution without force; the sum solves the whole system.

## A run of columns

For `n + 1` columns in a row between two ports, every face carries the same flux `Q` once each
column balances, and adding the pressure drops along the row gives

  `Q Δ Σ_i 1 / c_i = P_lower - P_upper + Δ Σ_i F_i`.

The row is `n + 1` resistors in series, and the forces add to the pressure difference. With the
two ports at one pressure the flux has the sign of the total force: cells that push the fluid
along the channel drive a flow along it.

## The force the cells return

Cells spread their sources over the sites of the grid with weights that sum to one, and the
source at a site is what it receives over the viscosity and the volume of a voxel. The column
takes the mean over its sites. The force on a unit volume, `μ s`, times the gap and the area of
the column is then what the column's sites received, and over all columns it is the total the
cells deposited.

## What is and is not stated

The column is stated for the solver's default mobility, which is that of flow between plates; a
mobility given per site replaces the factor `(H / Hmax)²`. The grid is a graph with one held
pressure for each column, where the engine holds one for each open face: a column with two open
faces has the sum of their conductances and the mean of their pressures weighted by them. The
run of columns is one axis with a port at each end. Arithmetic is real.

The engine computes the column in the constructor of `ShallowFlowReduction` with `column_force`
and `pressure_scale`, the forced flux in `body_flux`, and the right-hand side and the operator in
`DepthAveragedFlowSystem`, all in `cpp/core/flow_depth_system.hpp`, which the three backends
share. The flux a pressure drives is `velocity` there, `depth_flow_velocity_double` in
`cpp/cuda/kernels/flow_depth.cu`, and `depth_pair_velocity` in
`cpp/metal/kernels/flow_depth.metal`.
-/

@[expose] public section

open Real

namespace MicroSimulator

open Numerics

/-! ## The column -/

/-- **The conductance of a column** of gap `H` in units of the tallest column, of gap `Hmax`,
with drag density `d` averaged over the depth: `H (H / Hmax)² / (1 + H² d / 12)`. The engine
computes it in the constructor of `ShallowFlowReduction` and returns it from `conductance`, in
`cpp/core/flow_depth_system.hpp`, which the three backends share. -/
noncomputable def columnConductance (H Hmax d : ℝ) : ℝ :=
  H * ((H / Hmax) * (H / Hmax)) / (1 + H * H * d / 12)

/-- **The force on a column** in units of the reduced system, `(Hmax² / 12) s` for the source `s`
averaged over the depth. The engine computes it in the constructor of `ShallowFlowReduction` and
returns it from `column_force`, in `cpp/core/flow_depth_system.hpp`, which the three backends
share. -/
noncomputable def columnForce (Hmax s : ℝ) : ℝ :=
  Hmax * Hmax / 12 * s

/-- **The pressure scale**, `12μ / Hmax²`: what turns a pressure of the reduced system into
pascals. The engine computes it as `pressure_scale`, in `cpp/core/flow_depth_system.hpp`, which
the three backends share. -/
noncomputable def pressureScale (μ Hmax : ℝ) : ℝ :=
  12 * μ / (Hmax * Hmax)

section Column

variable {μ H Hmax d s : ℝ}

/-- **The column's conductance is that of `Shallow`**, `H m`, in units of the pressure scale. It
ties the number the solver holds to the mobility `m = (H² / 12μ) / (1 + H² d / 12)`. -/
theorem columnConductance_eq (μ_ne_zero : μ ≠ 0) (Hmax_ne_zero : Hmax ≠ 0) :
    columnConductance H Hmax d = H * shallowMobility μ H d * pressureScale μ Hmax := by
  have open_gap : H * ((H / Hmax) * (H / Hmax)) =
      H * (H ^ 2 / (12 * μ)) * (12 * μ / (Hmax * Hmax)) := by
    field_simp
  unfold columnConductance shallowMobility pressureScale
  rw [open_gap]
  ring

/-- **The reduced force is the source times the viscosity**, in units of the pressure scale. It
is used to read the solver's force as the force `μ s` on a unit volume of fluid. -/
theorem pressureScale_mul_columnForce (Hmax_ne_zero : Hmax ≠ 0) :
    pressureScale μ Hmax * columnForce Hmax s = μ * s := by
  unfold pressureScale columnForce
  field_simp

/-- **The flux of a column under a force.** For a pressure gradient `∇p` in pascals, the flux
`c (F - ∇P)` the solver carries is `q = -H m (∇p - μ s)`: the force `μ s` on a unit volume acts
beside the pressure gradient with the opposite sign, through the mobility the drag has lowered.
It fixes the sign and the scale of the force in the solver's units. -/
theorem columnConductance_mul_columnForce_sub (gradP : ℝ) (μ_ne_zero : μ ≠ 0)
    (Hmax_ne_zero : Hmax ≠ 0) :
    columnConductance H Hmax d * (columnForce Hmax s - gradP / pressureScale μ Hmax) =
      -(H * shallowMobility μ H d) * (gradP - μ * s) := by
  have scale_ne_zero : pressureScale μ Hmax ≠ 0 := by
    unfold pressureScale
    positivity
  have force := pressureScale_mul_columnForce (μ := μ) (s := s) Hmax_ne_zero
  have reduced : pressureScale μ Hmax * (columnForce Hmax s - gradP / pressureScale μ Hmax) =
      μ * s - gradP := by
    rw [mul_sub, force, mul_div_cancel₀ _ scale_ne_zero]
  rw [columnConductance_eq μ_ne_zero Hmax_ne_zero, mul_assoc, reduced]
  ring

/-- A column's conductance is not negative, so it is a conductance of a `PressureGrid`. -/
theorem columnConductance_nonneg (H_nonneg : 0 ≤ H) (d_nonneg : 0 ≤ d) :
    0 ≤ columnConductance H Hmax d := by
  unfold columnConductance
  have squared : 0 ≤ (H / Hmax) * (H / Hmax) := mul_self_nonneg _
  positivity

/-- **Drag only lowers a column's conductance**: cells never open a passage. -/
theorem columnConductance_le (H_nonneg : 0 ≤ H) (d_nonneg : 0 ≤ d) :
    columnConductance H Hmax d ≤ columnConductance H Hmax 0 := by
  have open_nonneg : 0 ≤ H * ((H / Hmax) * (H / Hmax)) :=
    mul_nonneg H_nonneg (mul_self_nonneg _)
  have one_le_resistance : 1 ≤ 1 + H * H * d / 12 := by
    have added_nonneg : 0 ≤ H * H * d / 12 := by positivity
    linarith
  unfold columnConductance
  simp only [mul_zero, zero_div, add_zero, div_one]
  exact div_le_self open_nonneg one_le_resistance

end Column

/-! ## Where the rule comes from -/

section Channel

variable {G f μ k H y : ℝ}

/-- The Brinkman profile turns with its drive. -/
theorem brinkmanChannel_neg : brinkmanChannel (-G) μ k H y = -brinkmanChannel G μ k H y := by
  unfold brinkmanChannel
  ring

/-- **The balance of momentum with a body force**, `μ (u'' - k² u) + f = -G`. The Brinkman
profile for the fall `G + f` is the flow under the fall `G` and the force `f` on a unit volume:
a force along the channel acts as a fall of pressure. -/
theorem momentum_brinkmanChannel_add_force (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    μ * (-((G + f) / μ) * (cosh (k * (y - H / 2)) / cosh (k * H / 2))
      - k ^ 2 * brinkmanChannel (G + f) μ k H y) + f = -G := by
  have balance := momentum_brinkmanChannel (G := G + f) (H := H) (y := y) μ_ne_zero k_ne_zero
  linarith

/-- **The flux under a pressure and a force is the sum of the two fluxes.** It is why the solver
may solve for the force alone and add the flow the ports drive. -/
theorem integral_brinkmanChannel_add_force (k_ne_zero : k ≠ 0) :
    ∫ y in (0 : ℝ)..H, brinkmanChannel (G + f) μ k H y =
      (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y)
        + ∫ y in (0 : ℝ)..H, brinkmanChannel f μ k H y := by
  rw [integral_brinkmanChannel k_ne_zero, integral_brinkmanChannel k_ne_zero,
    integral_brinkmanChannel k_ne_zero]
  ring

/-- **The closure errs toward the drive.** Whatever the signs of the pressure fall and the
force, the flux `H m (G + f)` of the solver's mobility is not less than the exact flux in the
direction of `G + f`. -/
theorem shallow_sub_integral_brinkmanChannel_mul_nonneg (μ_pos : 0 < μ) (k_pos : 0 < k)
    (H_pos : 0 < H) :
    0 ≤ (H * shallowMobility μ H (k ^ 2) * (G + f)
      - ∫ y in (0 : ℝ)..H, brinkmanChannel (G + f) μ k H y) * (G + f) := by
  rcases le_total 0 (G + f) with forward | backward
  · have below := integral_brinkmanChannel_le_shallow forward μ_pos k_pos H_pos
    exact mul_nonneg (by linarith) forward
  · have below := integral_brinkmanChannel_le_shallow (G := -(G + f)) (by linarith) μ_pos k_pos
      H_pos
    simp only [brinkmanChannel_neg, intervalIntegral.integral_neg] at below
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) backward

/-- **The solver's flux under a force is within a fifth-order term of the exact one.** With
`a = k H / 2`, the flux `H m (G + f)` differs from the flux of the Brinkman profile by at most
`(2 |G + f| / (μ k³)) a⁵ (1 + 2a²) / (15 (3 + a²))`, whatever the signs of the fall and the
force. It bounds what the series closure costs in a uniform bed that pushes the fluid. -/
theorem abs_shallow_sub_integral_brinkmanChannel_le (μ_pos : 0 < μ) (k_pos : 0 < k)
    (H_pos : 0 < H) :
    |H * shallowMobility μ H (k ^ 2) * (G + f)
        - ∫ y in (0 : ℝ)..H, brinkmanChannel (G + f) μ k H y| ≤
      2 * |G + f| / (μ * k ^ 3) *
        ((k * H / 2) ^ 5 * (1 + 2 * (k * H / 2) ^ 2) / (15 * (3 + (k * H / 2) ^ 2))) := by
  rcases le_total 0 (G + f) with forward | backward
  · have below := integral_brinkmanChannel_le_shallow forward μ_pos k_pos H_pos
    have close := shallow_sub_integral_brinkmanChannel_le forward μ_pos k_pos H_pos
    rw [abs_of_nonneg forward, abs_of_nonneg (by linarith)]
    exact close
  · have below := integral_brinkmanChannel_le_shallow (G := -(G + f)) (by linarith) μ_pos k_pos
      H_pos
    have close := shallow_sub_integral_brinkmanChannel_le (G := -(G + f)) (by linarith) μ_pos
      k_pos H_pos
    simp only [brinkmanChannel_neg, intervalIntegral.integral_neg] at below close
    rw [abs_of_nonpos backward, abs_of_nonpos (by linarith)]
    linarith

end Channel

/-! ## The faces -/

/-- **The flux the force drives through a face between two columns**: the harmonic mean of
their conductances times the arithmetic mean of their forces. The engine computes it as
`body_flux`, in `cpp/core/flow_depth_system.hpp`, which the three backends share. -/
noncomputable def bodyFlux (a b forceA forceB : ℝ) : ℝ :=
  harmonicMean a b * (1 / 2 * forceA + 1 / 2 * forceB)

/-- **The flux through a face between two columns**, from the lower column `a` to the upper
column `b`: what the pressure drives and what the force drives. The engine computes the first
as `velocity`, in `cpp/core/flow_depth_system.hpp`, as `depth_flow_velocity_double`, in
`cpp/cuda/kernels/flow_depth.cu`, and as `depth_pair_velocity`, in
`cpp/metal/kernels/flow_depth.metal`, and adds the second, from `body_flux`. -/
noncomputable def faceFlux (a b forceA forceB pA pB Δ : ℝ) : ℝ :=
  -harmonicMean a b * (pB - pA) / Δ + bodyFlux a b forceA forceB

/-- **The flux into a column through an open lower face**, along the axis, with the pressure
`held` half a spacing outside the column's center: `(2c / Δ) (held - p) + c F`. The engine
computes the first term as `velocity`, with the conductance of `face_conductance`, and the second
as `body_flux`, in `cpp/core/flow_depth_system.hpp`, which the three backends share. -/
noncomputable def lowerPortFlux (c force held p Δ : ℝ) : ℝ :=
  2 * c / Δ * (held - p) + c * force

/-- **The flux out of a column through an open upper face**, along the axis:
`-(2c / Δ) (held - p) + c F`. The engine computes the first term as `velocity`, with the
conductance of `face_conductance`, and the second as `body_flux`, in
`cpp/core/flow_depth_system.hpp`, which the three backends share. -/
noncomputable def upperPortFlux (c force held p Δ : ℝ) : ℝ :=
  -2 * c / Δ * (held - p) + c * force

section Faces

variable {a b c forceA forceB force pA pB held p Δ : ℝ}

/-- **A face is two half columns in series.** There is one pressure on the face at which the
lower column, as through an open upper face, and the upper column, as through an open lower
face, carry the same flux, and that flux is the face's. It is where the harmonic mean of the
conductances and the arithmetic mean of the forces come from. -/
theorem exists_faceFlux_eq_portFlux (a_pos : 0 < a) (b_pos : 0 < b) (Δ_pos : 0 < Δ) :
    ∃ onFace, upperPortFlux a forceA onFace pA Δ = faceFlux a b forceA forceB pA pB Δ ∧
      lowerPortFlux b forceB onFace pB Δ = faceFlux a b forceA forceB pA pB Δ := by
  have sum_pos : 0 < a + b := by linarith
  refine ⟨(2 * a * pA + 2 * b * pB + Δ * (a * forceA - b * forceB)) / (2 * (a + b)), ?_, ?_⟩
  · unfold upperPortFlux faceFlux bodyFlux harmonicMean
    simp only [sum_pos, ↓reduceIte]
    field_simp
    ring
  · unfold lowerPortFlux faceFlux bodyFlux harmonicMean
    simp only [sum_pos, ↓reduceIte]
    field_simp
    ring

/-- The flux through a face times the resistance of its two half columns is the fall of
pressure across it and the push of the two forces. -/
theorem faceFlux_mul_resistance (a_pos : 0 < a) (b_pos : 0 < b) (Δ_pos : 0 < Δ) :
    faceFlux a b forceA forceB pA pB Δ * (Δ * ((1 / a + 1 / b) / 2)) =
      pA - pB + Δ * ((forceA + forceB) / 2) := by
  have sum_pos : 0 < a + b := by linarith
  unfold faceFlux bodyFlux harmonicMean
  simp only [sum_pos, ↓reduceIte]
  field_simp
  ring

/-- The flux through an open lower face times the resistance of its half column is the fall of
pressure across it and the push of the force. -/
theorem lowerPortFlux_mul_resistance (c_pos : 0 < c) (Δ_pos : 0 < Δ) :
    lowerPortFlux c force held p Δ * (Δ * (1 / c / 2)) = held - p + Δ * (force / 2) := by
  unfold lowerPortFlux
  field_simp

/-- The flux through an open upper face times the resistance of its half column is the fall of
pressure across it and the push of the force. -/
theorem upperPortFlux_mul_resistance (c_pos : 0 < c) (Δ_pos : 0 < Δ) :
    upperPortFlux c force held p Δ * (Δ * (1 / c / 2)) = p - held + Δ * (force / 2) := by
  unfold upperPortFlux
  field_simp
  ring

end Faces

/-! ## The pressure system -/

/-- **A forced pressure grid.** A pressure grid with a pressure held beyond the open faces of
its columns, and the flux a force drives through each face. -/
structure ForcedPressureGrid (ι : Type*) [Fintype ι] where
  /-- the columns and the conductances of the faces between them -/
  grid : PressureGrid ι
  /-- `b`, the conductance of a column to the pressure held beyond its open faces -/
  b : ι → ℝ
  /-- `P`, the pressure held beyond the open faces of a column -/
  P : ι → ℝ
  /-- `g`, the flux the force drives from one column to another through their face -/
  g : ι → ι → ℝ
  /-- `e`, the flux the force drives out of a column through its open faces -/
  e : ι → ℝ
  /-- fluid flows from high pressure to low through an open face -/
  b_nonneg : ∀ i, 0 ≤ b i
  /-- what the force drives out of one column through a face, it drives into the other -/
  g_antisymm : ∀ i j, g i j = -g j i

namespace ForcedPressureGrid

variable {ι : Type*} [Fintype ι] (system : ForcedPressureGrid ι) (p q : ι → ℝ)

/-- **The operator** of the pressure system, `(A p)_i = (L p)_i + b_i p_i`. The engine computes
it as `apply`, with the `boundary_conductance` of each column, in
`cpp/core/flow_depth_system.hpp`, as `depth_flow_operator_double`, in
`cpp/cuda/kernels/flow_depth.cu`, and as `depth_operator_site`, in
`cpp/metal/kernels/flow_depth.metal`. -/
def apply (i : ι) : ℝ :=
  system.grid.outflow p i + system.b i * p i

/-- **The divergence of the forced flux**: what the force drives out of column `i`,
`Σ_j g_ij + e_i`. -/
def forcedOutflow (i : ι) : ℝ :=
  ∑ j, system.g i j + system.e i

/-- **The right-hand side**, `b_i P_i - (Σ_j g_ij + e_i)`: the held pressure through the open
faces, less the divergence of the forced flux. The engine assembles it in the constructor of
`DepthAveragedFlowSystem` and returns it from `right_hand_side`, in
`cpp/core/flow_depth_system.hpp`, which the three backends share. -/
def rhs (i : ι) : ℝ :=
  system.b i * system.P i - system.forcedOutflow i

/-- **The flux from column `i` to column `j`**: what the pressure drives and what the force
drives. -/
def flux (i j : ι) : ℝ :=
  system.grid.w i j * (p i - p j) + system.g i j

/-- **The flux out of column `i` through its open faces.** -/
def portFlux (i : ι) : ℝ :=
  system.b i * (p i - system.P i) + system.e i

/-- **The net flux out of column `i`**, through its faces and its open faces. -/
def net (i : ι) : ℝ :=
  ∑ j, system.flux p i j + system.portFlux p i

/-- **A solution**: a pressure with `A p` equal to the right-hand side at every column. -/
def IsSolution : Prop :=
  ∀ i, system.apply p i = system.rhs i

/-- **A held grid.** Some column has an open face. -/
def IsHeld : Prop :=
  ∃ s, 0 < system.b s

/-- **The grid without the force**: the same conductances and held pressures. -/
def unforced : ForcedPressureGrid ι where
  grid := system.grid
  b := system.b
  P := system.P
  g := fun _ _ => 0
  e := fun _ => 0
  b_nonneg := system.b_nonneg
  g_antisymm := fun _ _ => neg_zero.symm

/-- **The grid at rest**: the same conductances and force, with every held pressure zero. The
engine solves this system for what the cells drive. -/
def atRest : ForcedPressureGrid ι where
  grid := system.grid
  b := system.b
  P := fun _ => 0
  g := system.g
  e := system.e
  b_nonneg := system.b_nonneg
  g_antisymm := system.g_antisymm

variable {p q}

/-- **The force leaves the operator as it is.** The operator of a forced grid is that of the
grid without the force, so what holds of one holds of the other. -/
theorem apply_unforced (i : ι) : system.unforced.apply p i = system.apply p i :=
  rfl

/-- **The force enters the right-hand side alone**, as the divergence of the flux it drives. -/
theorem rhs_eq_unforced_sub (i : ι) :
    system.rhs i = system.unforced.rhs i - system.forcedOutflow i := by
  simp [rhs, forcedOutflow, unforced]

/-- **The net flux out of a column is the residual of the system there.** -/
theorem net_eq_apply_sub_rhs (i : ι) : system.net p i = system.apply p i - system.rhs i := by
  simp only [net, flux, portFlux, apply, rhs, forcedOutflow, PressureGrid.outflow,
    Finset.sum_add_distrib]
  ring

/-- **A solved pressure conserves volume at every column.** A pressure solves the system exactly
when the flux the pressure drives and the flux the force drives, together, balance at every
column. -/
theorem isSolution_iff_net_eq_zero : system.IsSolution p ↔ ∀ i, system.net p i = 0 := by
  refine forall_congr' fun i => ?_
  rw [net_eq_apply_sub_rhs, sub_eq_zero]

/-- The flux between two columns is one flux, counted with opposite signs from its two ends. -/
theorem flux_antisymm (i j : ι) : system.flux p i j = -system.flux p j i := by
  simp only [flux]
  rw [system.grid.w_symm j i, system.g_antisymm i j]
  ring

/-- The forced fluxes between columns cancel in total. -/
theorem sum_sum_g : ∑ i, ∑ j, system.g i j = 0 := by
  have swapped : ∑ i, ∑ j, system.g i j = -∑ i, ∑ j, system.g i j := by
    nth_rewrite 1 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => system.g_antisymm j i
  linarith

/-- **The divergence of the forced flux sums to what the force drives out of the grid.** -/
theorem sum_forcedOutflow : ∑ i, system.forcedOutflow i = ∑ i, system.e i := by
  simp only [forcedOutflow, Finset.sum_add_distrib, sum_sum_g, zero_add]

/-- **What leaves through the open faces sums to zero.** At a solution, the fluid the pressure
and the force carry out of the grid through some open faces enters through others. -/
theorem sum_portFlux (solves : system.IsSolution p) : ∑ i, system.portFlux p i = 0 := by
  have balanced : ∑ i, system.net p i = 0 :=
    Finset.sum_eq_zero fun i _ => (system.isSolution_iff_net_eq_zero.mp solves) i
  have between : ∑ i, ∑ j, system.flux p i j = 0 := by
    have split : ∑ i, ∑ j, system.flux p i j =
        ∑ i, system.grid.outflow p i + ∑ i, ∑ j, system.g i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [flux, PressureGrid.outflow, Finset.sum_add_distrib]
    rw [split, system.grid.sum_outflow, system.sum_sum_g, add_zero]
  simp only [net, Finset.sum_add_distrib] at balanced
  linarith

/-- **The operator is symmetric**, `Σ_i q_i (A p)_i = Σ_i p_i (A q)_i`, with or without a
force. -/
theorem sum_mul_apply_comm : ∑ i, q i * system.apply p i = ∑ i, p i * system.apply q i := by
  simp only [apply, mul_add, Finset.sum_add_distrib]
  rw [system.grid.sum_mul_outflow_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The energy of a pressure** is that of the faces and that of the open faces,
`Σ_i p_i (A p)_i = ½ Σ_i Σ_j w_ij (p_i - p_j)² + Σ_i b_i p_i²`. -/
theorem sum_mul_apply :
    ∑ i, p i * system.apply p i =
      1 / 2 * ∑ i, ∑ j, system.grid.w i j * (p i - p j) ^ 2 + ∑ i, system.b i * p i ^ 2 := by
  simp only [apply, mul_add, Finset.sum_add_distrib]
  rw [system.grid.sum_mul_outflow]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The operator is positive**, `0 ≤ Σ_i p_i (A p)_i`, with or without a force. -/
theorem sum_mul_apply_nonneg : 0 ≤ ∑ i, p i * system.apply p i := by
  have between := system.grid.sum_mul_outflow_nonneg (p := p)
  have held : 0 ≤ ∑ i, system.b i * p i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (system.b_nonneg i) (sq_nonneg _)
  have split : ∑ i, p i * system.apply p i =
      ∑ i, p i * system.grid.outflow p i + ∑ i, system.b i * p i ^ 2 := by
    simp only [apply, mul_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **The operator is definite.** On a connected grid with a held pressure, a pressure of no
energy is zero at every column. -/
theorem eq_zero_of_energy_eq_zero (connected : system.grid.IsConnected) (held : system.IsHeld)
    (no_energy : ∑ i, p i * system.apply p i = 0) (i : ι) : p i = 0 := by
  have between := system.grid.sum_mul_outflow_nonneg (p := p)
  have ports_nonneg : ∀ j ∈ Finset.univ, 0 ≤ system.b j * p j ^ 2 :=
    fun j _ => mul_nonneg (system.b_nonneg j) (sq_nonneg _)
  have ports := Finset.sum_nonneg ports_nonneg
  have split : ∑ i, p i * system.apply p i =
      ∑ i, p i * system.grid.outflow p i + ∑ i, system.b i * p i ^ 2 := by
    simp only [apply, mul_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have no_energy_between : ∑ i, p i * system.grid.outflow p i = 0 := by linarith
  have no_energy_ports : ∑ i, system.b i * p i ^ 2 = 0 := by linarith
  obtain ⟨s, s_open⟩ := held
  have at_port := (Finset.sum_eq_zero_iff_of_nonneg ports_nonneg).mp no_energy_ports s
    (Finset.mem_univ s)
  have square_zero : p s ^ 2 = 0 := (mul_eq_zero.mp at_port).resolve_left s_open.ne'
  have port_zero : p s = 0 := pow_eq_zero_iff two_ne_zero |>.mp square_zero
  rw [system.grid.eq_of_energy_eq_zero connected no_energy_between i s, port_zero]

/-- The operator adds. -/
theorem apply_add (i : ι) :
    system.apply (p + q) i = system.apply p i + system.apply q i := by
  have between : ∑ j, system.grid.w i j * (p i + q i - (p j + q j)) =
      ∑ j, system.grid.w i j * (p i - p j) + ∑ j, system.grid.w i j * (q i - q j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [apply, PressureGrid.outflow, Pi.add_apply]
  rw [between]
  ring

/-- The operator scales. -/
theorem apply_smul (scale : ℝ) (i : ι) :
    system.apply (scale • p) i = scale * system.apply p i := by
  simp only [apply, PressureGrid.outflow, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- **Two pressures with one image are one pressure**, on a connected grid with a held
pressure. -/
theorem eq_of_apply_eq (connected : system.grid.IsConnected) (held : system.IsHeld)
    (same : ∀ i, system.apply p i = system.apply q i) (i : ι) : p i = q i := by
  have difference : ∀ j, system.apply (p + (-1 : ℝ) • q) j = 0 := by
    intro j
    rw [apply_add, apply_smul, same j]
    ring
  have no_energy : ∑ j, (p + (-1 : ℝ) • q) j * system.apply (p + (-1 : ℝ) • q) j = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [difference j, mul_zero]
  have zero := system.eq_zero_of_energy_eq_zero connected held no_energy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at zero
  linarith

/-- **The forced system has exactly one solution**, on a connected grid with a held pressure,
whatever the force. A solve that converges can therefore converge to one pressure only. -/
theorem existsUnique_isSolution (connected : system.grid.IsConnected) (held : system.IsHeld) :
    ∃! p, system.IsSolution p := by
  let A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun p i => system.apply p i
      map_add' := fun p q => funext fun i => system.apply_add i
      map_smul' := fun scale p => funext fun i => system.apply_smul scale i }
  have injective : Function.Injective A := fun p q same =>
    funext fun i => system.eq_of_apply_eq connected held (fun j => congrFun same j) i
  obtain ⟨p, image⟩ := (LinearMap.injective_iff_surjective.mp injective) system.rhs
  refine ⟨p, fun i => congrFun image i, fun q solves => ?_⟩
  exact funext fun i => system.eq_of_apply_eq connected held
    (fun j => (solves j).trans (congrFun image j).symm) i

/-- **The force and the ports are solved apart and added.** A pressure that solves the grid
without the force, added to one that solves the grid at rest, solves the whole system. It is how
the engine combines what the cells drive with what the ports drive. -/
theorem isSolution_add (ports : system.unforced.IsSolution p)
    (force : system.atRest.IsSolution q) : system.IsSolution (p + q) := by
  intro i
  have from_ports : system.apply p i = system.b i * system.P i := by
    have solved := ports i
    simpa [rhs, forcedOutflow, unforced, apply] using solved
  have from_force : system.apply q i = -system.forcedOutflow i := by
    have solved := force i
    simpa [rhs, forcedOutflow, atRest, apply] using solved
  rw [apply_add, from_ports, from_force, rhs]
  ring

end ForcedPressureGrid

/-! ## A run of columns -/

/-- **The flux through face `k` of a run** of `n + 1` columns between two ports, with face `0`
open below column `0` and face `n + 1` open above `n`. The engine computes it as the sum
of `velocity` and `body_flux`, in `cpp/core/flow_depth_system.hpp`, with the first also as
`depth_flow_velocity_double`, in `cpp/cuda/kernels/flow_depth.cu`, and as `depth_pair_velocity`,
in `cpp/metal/kernels/flow_depth.metal`. -/
noncomputable def runFlux (c force p : ℕ → ℝ) (pLower pUpper Δ : ℝ) (n k : ℕ) : ℝ :=
  if 0 < k ∧ k < n + 1 then
    faceFlux (c (k - 1)) (c k) (force (k - 1)) (force k) (p (k - 1)) (p k) Δ
  else if k = 0 then lowerPortFlux (c 0) (force 0) pLower (p 0) Δ
  else upperPortFlux (c n) (force n) pUpper (p n) Δ

section Run

variable {c force p : ℕ → ℝ} {pLower pUpper Δ : ℝ} {n k : ℕ}

/-- The first face of a run is the open lower face of its first column. -/
theorem runFlux_zero :
    runFlux c force p pLower pUpper Δ n 0 = lowerPortFlux (c 0) (force 0) pLower (p 0) Δ := by
  simp [runFlux]

/-- A face within a run lies between two columns. -/
theorem runFlux_succ (k_lt : k < n) :
    runFlux c force p pLower pUpper Δ n (k + 1) =
      faceFlux (c k) (c (k + 1)) (force k) (force (k + 1)) (p k) (p (k + 1)) Δ := by
  have inside : 0 < k + 1 ∧ k + 1 < n + 1 := by omega
  simp [runFlux, inside]

/-- The last face of a run is the open upper face of its last column. -/
theorem runFlux_last :
    runFlux c force p pLower pUpper Δ n (n + 1) =
      upperPortFlux (c n) (force n) pUpper (p n) Δ := by
  simp [runFlux]

/-- Half of the first and of the last of a row of numbers, with the means of each two
neighbors, is the sum of the row. -/
private theorem half_add_sum_means (h : ℕ → ℝ) (n : ℕ) :
    h 0 / 2 + ∑ j ∈ Finset.range n, (h j + h (j + 1)) / 2 + h n / 2 =
      ∑ i ∈ Finset.range (n + 1), h i := by
  induction n with
  | zero => simp
  | succ n step =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1)]
    linarith

/-- **A run of columns is resistors in series, and the forces add to the pressure difference.**
Where every column balances, each face of the run carries a flux `Q` with
`Q Δ Σ_i 1 / c_i = P_lower - P_upper + Δ Σ_i F_i`. -/
theorem runFlux_mul_resistance (c_pos : ∀ i ≤ n, 0 < c i) (Δ_pos : 0 < Δ)
    (balances : ∀ i ≤ n, runFlux c force p pLower pUpper Δ n i =
      runFlux c force p pLower pUpper Δ n (i + 1))
    (k_le : k ≤ n + 1) :
    runFlux c force p pLower pUpper Δ n k * (Δ * ∑ i ∈ Finset.range (n + 1), 1 / c i) =
      pLower - pUpper + Δ * ∑ i ∈ Finset.range (n + 1), force i := by
  have same : ∀ m, m ≤ n + 1 → runFlux c force p pLower pUpper Δ n m =
      runFlux c force p pLower pUpper Δ n k := by
    have to_first : ∀ m, m ≤ n + 1 → runFlux c force p pLower pUpper Δ n m =
        runFlux c force p pLower pUpper Δ n 0 := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m previous =>
        intro m_le
        rw [← balances m (by omega)]
        exact previous (by omega)
    exact fun m m_le => (to_first m m_le).trans (to_first k k_le).symm
  have lower : runFlux c force p pLower pUpper Δ n k * (Δ * (1 / c 0 / 2)) =
      pLower - p 0 + Δ * (force 0 / 2) := by
    rw [← same 0 (by omega), runFlux_zero]
    exact lowerPortFlux_mul_resistance (c_pos 0 (by omega)) Δ_pos
  have upper : runFlux c force p pLower pUpper Δ n k * (Δ * (1 / c n / 2)) =
      p n - pUpper + Δ * (force n / 2) := by
    rw [← same (n + 1) le_rfl, runFlux_last]
    exact upperPortFlux_mul_resistance (c_pos n le_rfl) Δ_pos
  have inner : ∀ j ∈ Finset.range n,
      runFlux c force p pLower pUpper Δ n k * (Δ * ((1 / c j + 1 / c (j + 1)) / 2)) =
        (p j - p (j + 1)) + Δ * ((force j + force (j + 1)) / 2) := by
    intro j j_in
    have j_lt := Finset.mem_range.mp j_in
    rw [← same (j + 1) (by omega), runFlux_succ j_lt]
    exact faceFlux_mul_resistance (c_pos j (by omega)) (c_pos (j + 1) (by omega)) Δ_pos
  have summed := Finset.sum_congr rfl inner
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub',
    ← Finset.mul_sum] at summed
  have resistances : 1 / c 0 / 2 + ∑ j ∈ Finset.range n, (1 / c j + 1 / c (j + 1)) / 2
      + 1 / c n / 2 = ∑ i ∈ Finset.range (n + 1), 1 / c i :=
    half_add_sum_means (fun i => 1 / c i) n
  have forces := half_add_sum_means force n
  rw [← resistances, ← forces]
  linear_combination lower + upper + summed

/-- **With the ports at one pressure, a force along the run drives a flux along it.** Where the
forces of the columns sum to a positive number and every column balances, every face carries a
positive flux: cells that push the fluid drive a flow, in the direction they push. Where a port
states a speed the flux is fixed, and the force changes the pressure instead. -/
theorem runFlux_pos (c_pos : ∀ i ≤ n, 0 < c i) (Δ_pos : 0 < Δ)
    (balances : ∀ i ≤ n, runFlux c force p pLower pLower Δ n i =
      runFlux c force p pLower pLower Δ n (i + 1))
    (k_le : k ≤ n + 1) (pushes : 0 < ∑ i ∈ Finset.range (n + 1), force i) :
    0 < runFlux c force p pLower pLower Δ n k := by
  have resistance_pos : 0 < Δ * ∑ i ∈ Finset.range (n + 1), 1 / c i :=
    mul_pos Δ_pos (Finset.sum_pos
      (fun i i_in => one_div_pos.mpr (c_pos i (by have := Finset.mem_range.mp i_in; omega)))
      ⟨0, Finset.mem_range.mpr (by omega)⟩)
  have series := runFlux_mul_resistance c_pos Δ_pos balances k_le
  have drive_pos : 0 < pLower - pLower + Δ * ∑ i ∈ Finset.range (n + 1), force i := by
    have pushed := mul_pos Δ_pos pushes
    linarith
  rw [← series] at drive_pos
  exact (mul_pos_iff_of_pos_right resistance_pos).mp drive_pos

/-- **A force against the run drives a flux against it**, with the ports at one pressure. -/
theorem runFlux_neg (c_pos : ∀ i ≤ n, 0 < c i) (Δ_pos : 0 < Δ)
    (balances : ∀ i ≤ n, runFlux c force p pLower pLower Δ n i =
      runFlux c force p pLower pLower Δ n (i + 1))
    (k_le : k ≤ n + 1) (pushes_back : ∑ i ∈ Finset.range (n + 1), force i < 0) :
    runFlux c force p pLower pLower Δ n k < 0 := by
  have resistance_pos : 0 < Δ * ∑ i ∈ Finset.range (n + 1), 1 / c i :=
    mul_pos Δ_pos (Finset.sum_pos
      (fun i i_in => one_div_pos.mpr (c_pos i (by have := Finset.mem_range.mp i_in; omega)))
      ⟨0, Finset.mem_range.mpr (by omega)⟩)
  have series := runFlux_mul_resistance c_pos Δ_pos balances k_le
  have drive_neg : pLower - pLower + Δ * ∑ i ∈ Finset.range (n + 1), force i < 0 := by
    have pushed := mul_neg_of_pos_of_neg Δ_pos pushes_back
    linarith
  rw [← series] at drive_neg
  refine lt_of_not_ge fun forward => ?_
  have product_nonneg := mul_nonneg forward resistance_pos.le
  linarith

/-- **With the ports at one pressure and no force in total, the run carries nothing.** -/
theorem runFlux_eq_zero (c_pos : ∀ i ≤ n, 0 < c i) (Δ_pos : 0 < Δ)
    (balances : ∀ i ≤ n, runFlux c force p pLower pLower Δ n i =
      runFlux c force p pLower pLower Δ n (i + 1))
    (k_le : k ≤ n + 1) (no_push : ∑ i ∈ Finset.range (n + 1), force i = 0) :
    runFlux c force p pLower pLower Δ n k = 0 := by
  have resistance_pos : 0 < Δ * ∑ i ∈ Finset.range (n + 1), 1 / c i :=
    mul_pos Δ_pos (Finset.sum_pos
      (fun i i_in => one_div_pos.mpr (c_pos i (by have := Finset.mem_range.mp i_in; omega)))
      ⟨0, Finset.mem_range.mpr (by omega)⟩)
  have series := runFlux_mul_resistance c_pos Δ_pos balances k_le
  rw [no_push, mul_zero, sub_self, add_zero] at series
  exact (mul_eq_zero.mp series).resolve_right resistance_pos.ne'

end Run

/-! ## The force the cells return -/

section Exchange

variable {κ σ ι : Type*} [Fintype κ] [Fintype σ] [Fintype ι] [DecidableEq ι]

/-- **The mean over the depth of a column**: the sum of a field over the fluid sites of the
column, over their number. The engine computes it in the constructor of `ShallowFlowReduction`,
in `cpp/core/flow_depth_system.hpp`, which the three backends share. -/
noncomputable def columnMean (column : σ → ι) (v : σ → ℝ) (i : ι) : ℝ :=
  (∑ x with column x = i, v x) / (Finset.univ.filter fun x => column x = i).card

variable {column : σ → ι} {v : σ → ℝ}

omit [Fintype ι] in
/-- The mean over a column times the number of its sites is the sum over them. -/
theorem columnMean_mul_card (i : ι) :
    columnMean column v i * (Finset.univ.filter fun x => column x = i).card =
      ∑ x with column x = i, v x := by
  unfold columnMean
  by_cases no_sites : (Finset.univ.filter fun x => column x = i).card = 0
  · rw [Finset.card_eq_zero.mp no_sites]
    simp
  · have count_ne_zero : ((Finset.univ.filter fun x => column x = i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr no_sites
    rw [div_mul_cancel₀ _ count_ne_zero]

/-- **The columns carry the force the cells deposit.** Cells spread their sources `a` over the
fluid sites with weights `W` that sum to one, and the source at a site is what it receives over
the viscosity and the volume `area · Δz` of a voxel. Then the force on a unit volume of each
column, `μ s` in pascals per length, times the column's gap and area, sums over the columns to
the total the cells deposited. The engine drops the source of a column that conducts nothing,
the component across the gap, and the forced flux of a closed face, none of which is stated
here. -/
theorem sum_columnForce_mul_volume {W : κ → σ → ℝ} {a : κ → ℝ} {μ Hmax Δz area : ℝ}
    (normalized : ∀ k, ∑ x, W k x = 1) (μ_ne_zero : μ ≠ 0) (Hmax_ne_zero : Hmax ≠ 0)
    (Δz_ne_zero : Δz ≠ 0) (area_ne_zero : area ≠ 0) :
    ∑ i, pressureScale μ Hmax
        * columnForce Hmax (columnMean column (fun x => spread W a x / (μ * (area * Δz))) i)
        * ((Finset.univ.filter fun x => column x = i).card * Δz) * area = ∑ k, a k := by
  have column_total : ∀ i, pressureScale μ Hmax
      * columnForce Hmax (columnMean column (fun x => spread W a x / (μ * (area * Δz))) i)
      * ((Finset.univ.filter fun x => column x = i).card * Δz) * area =
        ∑ x with column x = i, spread W a x := by
    intro i
    have mean := columnMean_mul_card (column := column)
      (v := fun x => spread W a x / (μ * (area * Δz))) i
    rw [← Finset.sum_div] at mean
    rw [pressureScale_mul_columnForce Hmax_ne_zero]
    have regrouped : μ * columnMean column (fun x => spread W a x / (μ * (area * Δz))) i
        * ((Finset.univ.filter fun x => column x = i).card * Δz) * area =
        columnMean column (fun x => spread W a x / (μ * (area * Δz))) i
          * (Finset.univ.filter fun x => column x = i).card * (μ * (area * Δz)) := by
      ring
    rw [regrouped, mean, div_mul_cancel₀]
    exact mul_ne_zero μ_ne_zero (mul_ne_zero area_ne_zero Δz_ne_zero)
  rw [Finset.sum_congr rfl fun i _ => column_total i, Finset.sum_fiberwise,
    sum_spread normalized]

end Exchange

end MicroSimulator

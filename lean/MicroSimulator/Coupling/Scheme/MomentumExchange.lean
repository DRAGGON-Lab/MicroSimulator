module

public import MicroSimulator.Flow.Model.Drag /- DragBalance, Z -/
public import MicroSimulator.Coupling.Scheme.Exchange /- read, spread -/
public import MicroSimulator.Flow.Scheme.Resolved.Stencil /- stencil, posDef_stencil -/
public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset /- Cauchy-Schwarz for sums -/
public import Mathlib.Analysis.Real.Sqrt /- √ -/

/-!
# The exchange of momentum between cells and the flow

A cell feels the drag of the fluid that passes it, and the fluid feels the opposite force. The
engine returns that force to the fluid when it solves the flow again, and this module states what
it deposits, what the *coupling residual* it reports measures, and why the exchange stays stable
however hard the cells drag.

## What a solve is given

Each cell `c` has a mean drag `ζ̄_c = (ζAlong + 2 ζAcross) / 3`, the fluid velocity `u_c` it read
before the contact step, and the force `F_c` the fluid exerted on it in that step. With `w_ci`
the weights of `Exchange`, `V` the volume of a voxel, and `μ` the viscosity, the fluid is given
the *drag density* and the *source*

  `d_i = Σ_c ζ̄_c w_ci / (V μ)`,   `s_i = Σ_c (ζ̄_c u_c - F_c) w_ci / (V μ)`.

The solve carries `d_i u_i` on its own unknown, so the force density the fluid receives at `i` is
`s_i - d_i u_i` for the velocity `u` the solve returns.

The contact step reports each cell's velocity `v_c` and the force `F_c`, not the velocity `u_c`
the cell read. The engine recovers it as `u_c = v_c + Z⁻¹ F_c`, with

  `Z⁻¹ F = F / ζAcross + (1 / ζAlong - 1 / ζAcross) ⟪p, F⟫ p`,

and `past_Z` and `v_add_past_fluidForce` prove that this is the inverse of the drag of `Drag` and
gives back the velocity the cell read.

## Newton's third law on the grid

Reading and spreading with the same weights are transposes, and the weights of a cell sum to one,
so the sums over the grid are sums over the cells (`mul_received_add_sum`):

  `V μ Σ_i (s_i - d_i u_i) + Σ_c F_c = Σ_c ζ̄_c (u_c - read(u)_c)`.

The left side is the force the fluid received plus the force it exerted. The right side is each
cell's drag times how far the velocity it read is from what it would read of the solved field.
So the fluid receives exactly the opposite of what it exerted if and only if the drag-weighted
lag `Σ_c ζ̄_c (u_c - read(u)_c)` is zero (`mul_received_eq_neg_sum_iff`). That holds at a
*consistent* state, where every cell read what the solve returned, `u_c = read(u)_c`
(`mul_received_eq_neg_sum`). The condition is on the sum and not on each cell: two cells whose
lags are opposite balance without being consistent (`exists_balanced_not_consistent`).

## The coupling residual

The engine reports the length of the left side over three components, as a share of
`Σ_c |F_c|`, and zero where the fluid exerted nothing. So the residual times `Σ_c |F_c|` is the
momentum imbalance exactly (`sqrt_imbalance_eq`), each component of the imbalance is at most that
(`abs_imbalance_le`), and the residual is zero exactly where no force was exerted or the
drag-weighted lag vanishes in every component (`flowCouplingResidual_eq_zero_iff`). It is zero at
a consistent state (`flowCouplingResidual_eq_zero_of_consistent`), and a zero does not show that
each cell is consistent.

## Why the whole drag is implicit

The drag density lands on the diagonal of the momentum operator. That operator is positive
definite for every `d ≥ 0` (`posDef_stencil_add_drag`, from `Stencil`), so the solve has one
velocity however large the drag (`StaggeredGrid.withDrag`), and the source does not hold the new
velocity.

What remains is the lag: the source is built from what the cells read of the previous velocity.
`MomentumExchange` states one exchange for cells that follow the drag balance of `Drag` with a
scalar drag, `s_c v_c + ζ_c (v_c - u_c) = F_c`, for a friction `s_c ≥ 0` and a contact force
`F_c`. The source of such a cell is its drag times its own velocity (`source_eq`), and one
exchange takes a velocity `u` to the velocity `u'` of

  `(A + diag d) u' + G p = f + source(u)`,   `D u' = 0`.

*Fixed points.* A velocity that an exchange returns unchanged is exactly a solution of the
coupled system `A u + G p = f + (source(u) - d u)` (`isStep_self_iff`), whose exchanged force
sums to the opposite of the force on the cells (`sum_exchanged`).

*Contraction.* For two exchanges of the same forcing, with `e` the difference of the velocities
before and `e'` that after, in the energy `E(x) = x · (A + diag d) x` and with
`N(x) = Σ_i d_i x_i²`,

  `E(e') ≤ θ² N(e)`,   `(1 + α) E(e') ≤ θ² E(e)`,

where `ζ_c ≤ θ (s_c + ζ_c)` for every cell and `α N(x) ≤ x · A x` (`IsStep.energy_sub_le`,
`IsStep.contracts`). The factor `θ` is the largest share `ζ_c / (s_c + ζ_c)` of a cell's
resistance that is the fluid's: a cell held hard returns nearly none of a change in the fluid's
velocity, and a cell held by nothing, `s_c = 0`, moves with the fluid and returns all of it.
`θ = 1` and `α = 0` always serve (`le_one_mul`), so an exchange never expands for any colony;
it contracts strictly where every cell is rubbed (`θ < 1`) or where the walls resist as the cells
do (`α > 0`). Repeated exchanges approach the coupled solution with the ratio `θ² / (1 + α)` in
energy (`energy_sub_coupled_le`).

The proof is three steps. The pressure does no work on `e'`, so `E(e')` is the work of the
difference of the sources. Reading and spreading are transposes, so that work is
`Σ_c ρ_c read(e)_c read(e')_c / (V μ)`, with `ρ_c = ζ_c² / (s_c + ζ_c)` the response of a cell.
And a weighted mean squared is at most the weighted mean of squares, so
`Σ_c ζ_c read(x)_c² / (V μ) ≤ N(x)`: the drag density, which gathers each cell's drag onto the
sites, dominates the drag of the cells acting on what they read. `energy_le_of_response` proves
the bound for any response with `|ρ_c| ≤ θ ζ_c`.

The whole drag is what makes this hold. With the drag left on the explicit side, a held cell
on one face gives `a u' = f - ζ u`, whose differences grow by `ζ / a` (`abs_sub_of_explicit`),
without bound in `ζ`.

## What is idealized

* One set of weights reads and spreads. The engine reads at the positions the cells hold before
  a step and spreads at the positions they hold after it.
* Every cell lies inside the grid. A cell outside it has no weights, and the engine still counts
  its force in what the fluid exerted.
* The drag is one coefficient per cell in `MomentumExchange`. The engine's rod has the pair
  along and across its axis, deposits their mean, and leaves the difference in the source. Along
  one of its principal directions the response of a rod is `ζ̄ - s ζ / (s + ζ)`, which
  `abs_meanDrag_sub_le` bounds by `ζ̄`, so `energy_le_of_response` covers a rod whose axis lies
  along the component. A rod at an angle joins the components, which this module does not state.
* One set of weights serves reading, the drag density, and the source, on the unknowns of the
  solve. The engine deposits and reads at sites and solves on faces: a face takes the mean of the
  drag and the source at its fluid sites, and a cell reads the mean of a site's opposing faces.
  The two agree on faces between fluid sites. On an open face of the boundary the drag is that
  of its one site and not half of it, and half the source of a site beside a wall falls on a face
  that carries no flow.
* The residual's sum is over sites, as the engine's is. It is not the sum over faces of what the
  momentum equation holds, which differs as the previous item says.
* A fluid with inertia, the shallow solver's mobility, the crowding law, and a solve skipped
  because the deposit has not changed are not stated.

The engine builds the deposit and the residual in `couple_flow`, in `cpp/core/model.cpp`, from
the forces the contact step stores as `hydrodynamic_forces`, and divides by the viscosity in
`make_flow_drag`, in `cpp/core/flow_grid.hpp`. It is one host function for the three backends.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

open Numerics

namespace DragBalance

variable (balance : DragBalance)

/-- **The velocity a force stands for**, `Z⁻¹ F = F / ζAcross + (1 / ζAlong - 1 / ζAcross)
⟪p, F⟫ p`: the fluid's velocity past a cell on which it exerts `F`. The engine computes it as
`past` in `couple_flow`, in `cpp/core/model.cpp`, which serves the three backends. -/
noncomputable def past (F : ℝ³) : ℝ³ :=
  (1 / balance.ζAcross) • F +
    ((1 / balance.ζAlong - 1 / balance.ζAcross) * ⟪balance.p, F⟫) • balance.p

/-- **The velocity a force stands for inverts the drag**, `Z⁻¹ (Z w) = w`. It shows that the
engine recovers a relative velocity from a force without loss. -/
theorem past_Z (w : ℝ³) : balance.past (balance.Z w) = w := by
  have along_coefficient : 1 / balance.ζAcross * balance.ζAlong +
      (1 / balance.ζAlong - 1 / balance.ζAcross) * balance.ζAlong = 1 := by
    have along_ne := balance.ζAlong_pos.ne'
    have across_ne := balance.ζAcross_pos.ne'
    field_simp
    ring
  have across_coefficient : 1 / balance.ζAcross * balance.ζAcross = 1 :=
    one_div_mul_cancel balance.ζAcross_pos.ne'
  have as_parts : balance.past (balance.Z w) =
      (1 / balance.ζAcross * balance.ζAlong +
        (1 / balance.ζAlong - 1 / balance.ζAcross) * balance.ζAlong) • balance.along w +
        (1 / balance.ζAcross * balance.ζAcross) • balance.across w := by
    unfold past
    rw [mul_smul, show ⟪balance.p, balance.Z w⟫ • balance.p = balance.along (balance.Z w) from rfl,
      balance.along_Z]
    simp only [Z]
    module
  rw [as_parts, along_coefficient, across_coefficient, one_smul, one_smul,
    balance.along_add_across]

/-- **The engine recovers the velocity the cell read**, `v + Z⁻¹ F = u` for the force
`F = Z (u - v)` the fluid exerts. It is why the source can be built from a cell's velocity and
the force on it alone. -/
theorem v_add_past_fluidForce : balance.v + balance.past balance.fluidForce = balance.u := by
  unfold fluidForce
  rw [balance.past_Z]
  abel

end DragBalance

/-- **The mean drag of a rod**, `ζ̄ = (ζAlong + 2 ζAcross) / 3`: the drag a cell deposits on the
fluid. The engine computes it as `mean` in `couple_flow`, in `cpp/core/model.cpp`, which serves
the three backends. -/
noncomputable def meanDrag (ζAlong ζAcross : ℝ) : ℝ :=
  (ζAlong + 2 * ζAcross) / 3

/-- **The force a cell feels** from fluid of velocity `u` when it moves at `v`, `ζ (u - v)`, for
a scalar drag. -/
def dragForce (ζ u v : ℝ) : ℝ :=
  ζ * (u - v)

/-- **The response of a rod along a principal direction is at most its mean drag**,
`|ζ̄ - s ζ / (s + ζ)| ≤ ζ̄` where `ζ ≤ 2 ζ̄`. It is the bound `energy_le_of_response` asks of a
cell, with `θ = 1`. -/
theorem abs_meanDrag_sub_le {mean ζ s : ℝ} (ζ_pos : 0 < ζ) (ζ_le : ζ ≤ 2 * mean)
    (s_nonneg : 0 ≤ s) : |mean - s * ζ / (s + ζ)| ≤ mean := by
  have resistance_pos : 0 < s + ζ := add_pos_of_nonneg_of_pos s_nonneg ζ_pos
  have rubbed_nonneg : 0 ≤ s * ζ / (s + ζ) := by positivity
  have rubbed_le : s * ζ / (s + ζ) ≤ ζ := by
    rw [div_le_iff₀ resistance_pos]
    nlinarith [sq_nonneg ζ]
  rw [abs_le]
  constructor <;> linarith

/-- The drag along a rod, which is the smaller, is at most twice the mean: `ζAlong ≤ 2 ζ̄`. -/
theorem ζAlong_le_two_mul_meanDrag {ζAlong ζAcross : ℝ} (ζAlong_nonneg : 0 ≤ ζAlong)
    (ζAlong_le : ζAlong ≤ ζAcross) : ζAlong ≤ 2 * meanDrag ζAlong ζAcross := by
  unfold meanDrag
  linarith

/-- The drag across a rod is at most twice the mean: `ζAcross ≤ 2 ζ̄`. -/
theorem ζAcross_le_two_mul_meanDrag {ζAlong ζAcross : ℝ} (ζAlong_nonneg : 0 ≤ ζAlong)
    (ζAcross_nonneg : 0 ≤ ζAcross) : ζAcross ≤ 2 * meanDrag ζAlong ζAcross := by
  unfold meanDrag
  linarith

/-- **An explicit drag expands.** With a held cell's drag on the previous velocity, one face
gives `a u' = f - ζ u`, and two iterations move apart by the factor `ζ / a`. It shows what the
implicit drag avoids: the factor exceeds one as soon as the cell drags harder than the grid. -/
theorem abs_sub_of_explicit {a ζ f u u' v v' : ℝ} (a_pos : 0 < a) (ζ_nonneg : 0 ≤ ζ)
    (step_u : a * u' = f - ζ * u) (step_v : a * v' = f - ζ * v) :
    |u' - v'| = ζ / a * |u - v| := by
  have difference : u' - v' = -(ζ / a) * (u - v) := by
    field_simp
    linarith
  rw [difference, abs_mul, abs_neg, abs_of_nonneg (div_nonneg ζ_nonneg a_pos.le)]

section Deposit

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (w : κ → ι → ℝ) (V μ : ℝ)

/-- **The drag density**, `d_i = Σ_c ζ̄_c w_ci / (V μ)`. The engine deposits each cell's mean drag
in `couple_flow`, in `cpp/core/model.cpp`, and divides by the viscosity in `make_flow_drag`, in
`cpp/core/flow_grid.hpp`; both serve the three backends. -/
noncomputable def dragDensity (ζ : κ → ℝ) (i : ι) : ℝ :=
  spread w ζ i / V / μ

/-- **The source**, `s_i = Σ_c (ζ̄_c u_c - F_c) w_ci / (V μ)`, one component of it, for the
velocity `u_c` each cell read and the force `F_c` the fluid exerted on it. The engine deposits it
in `couple_flow`, in `cpp/core/model.cpp`, and divides by the viscosity in `make_flow_drag`, in
`cpp/core/flow_grid.hpp`; both serve the three backends. -/
noncomputable def dragSource (ζ uRead F : κ → ℝ) (i : ι) : ℝ :=
  spread w (fun c => ζ c * uRead c - F c) i / V / μ

/-- **What the fluid received**, `Σ_i (s_i - d_i u_i)`, one component of it, per unit of volume
and viscosity, for the velocity `u` the solve returned. The engine sums it as `received` in
`couple_flow`, in `cpp/core/model.cpp`, which serves the three backends. -/
def received (d source after : ι → ℝ) : ℝ :=
  ∑ i, (source i - d i * after i)

/-- **The force exerted**, `Σ_c |F_c|`: the sum of the lengths of the forces on the cells. The
engine sums it as `exerted` in `couple_flow`, in `cpp/core/model.cpp`, which serves the three
backends. -/
noncomputable def exerted (F : Fin 3 → κ → ℝ) : ℝ :=
  ∑ c, √(∑ k, F k c ^ 2)

/-- **The coupling residual**: the length of `V μ received + total` over the force exerted, and
zero where none was exerted. The engine reports it as `flow_coupling_residual` from
`couple_flow`, in `cpp/core/model.cpp`, which serves the three backends. -/
noncomputable def couplingResidual (gained total : Fin 3 → ℝ) (force : ℝ) : ℝ :=
  if 0 < force then √(∑ k, (V * μ * gained k + total k) ^ 2) / force else 0

/-- **The coupling residual of a solve**: the residual of what the fluid received through the
deposited drag density and source, against the forces on the cells. -/
noncomputable def flowCouplingResidual (ζ : κ → ℝ) (uRead F : Fin 3 → κ → ℝ)
    (after : Fin 3 → ι → ℝ) : ℝ :=
  couplingResidual V μ
    (fun k => received (dragDensity w V μ ζ) (dragSource w V μ ζ (uRead k) (F k)) (after k))
    (fun k => ∑ c, F k c) (exerted F)

variable {w V μ} {ζ uRead F : κ → ℝ} {after : ι → ℝ}

/-- **The momentum imbalance is the drag-weighted lag**,
`V μ Σ_i (s_i - d_i u_i) + Σ_c F_c = Σ_c ζ̄_c (u_c - read(u)_c)`. It turns the sums over the grid
into sums over the cells, and every statement about the residual follows from it. -/
theorem mul_received_add_sum (V_ne_zero : V ≠ 0) (μ_ne_zero : μ ≠ 0)
    (normalized : ∀ c, ∑ i, w c i = 1) :
    V * μ * received (dragDensity w V μ ζ) (dragSource w V μ ζ uRead F) after + ∑ c, F c =
      ∑ c, ζ c * (uRead c - read w after c) := by
  have cleared : V * μ * received (dragDensity w V μ ζ) (dragSource w V μ ζ uRead F) after =
      ∑ i, spread w (fun c => ζ c * uRead c - F c) i - ∑ i, spread w ζ i * after i := by
    unfold received dragDensity dragSource
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [cleared, sum_spread normalized, ← sum_mul_read]
  simp only [Finset.sum_sub_distrib, mul_sub]
  ring

/-- **Newton's third law on the grid, exactly when the lag balances.** The fluid receives the
opposite of the force it exerted if and only if the drag-weighted lag is zero. It states what a
consistent exchange requires. -/
theorem mul_received_eq_neg_sum_iff (V_ne_zero : V ≠ 0) (μ_ne_zero : μ ≠ 0)
    (normalized : ∀ c, ∑ i, w c i = 1) :
    V * μ * received (dragDensity w V μ ζ) (dragSource w V μ ζ uRead F) after = -∑ c, F c ↔
      ∑ c, ζ c * (uRead c - read w after c) = 0 := by
  rw [← mul_received_add_sum (F := F) V_ne_zero μ_ne_zero normalized]
  constructor <;> intro balanced <;> linarith

/-- **Newton's third law on the grid, at a consistent state.** Where every cell read the velocity
the solve returned, the fluid receives the opposite of the force it exerted on the cells. It is
the conservation of momentum the exchange is built for. -/
theorem mul_received_eq_neg_sum (V_ne_zero : V ≠ 0) (μ_ne_zero : μ ≠ 0)
    (normalized : ∀ c, ∑ i, w c i = 1) (consistent : ∀ c, uRead c = read w after c) :
    V * μ * received (dragDensity w V μ ζ) (dragSource w V μ ζ uRead F) after = -∑ c, F c := by
  rw [mul_received_eq_neg_sum_iff V_ne_zero μ_ne_zero normalized]
  exact Finset.sum_eq_zero fun c _ => by rw [consistent c, sub_self, mul_zero]

/-- **A balanced exchange need not be consistent.** Two cells of equal drag whose readings lag by
opposite amounts have a drag-weighted lag of zero. It shows that the residual cannot tell such a
state from a consistent one. -/
theorem exists_balanced_not_consistent :
    ∃ (w : Bool → Unit → ℝ) (ζ uRead : Bool → ℝ) (after : Unit → ℝ),
      (∀ c, ∑ i, w c i = 1) ∧ ∑ c, ζ c * (uRead c - read w after c) = 0 ∧
        ¬ ∀ c, uRead c = read w after c := by
  refine ⟨fun _ _ => 1, fun _ => 1, fun c => if c then 1 else -1, fun _ => 0, ?_, ?_, ?_⟩
  · simp
  · simp [read]
  · intro consistent
    have lagging := consistent true
    simp [read] at lagging

variable {gained total : Fin 3 → ℝ} {force : ℝ}

/-- The force exerted is not negative. -/
theorem exerted_nonneg (F : Fin 3 → κ → ℝ) : 0 ≤ exerted F :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- **The residual is zero exactly where nothing was exerted or the momentum balances** in every
component. It reads a reported zero. -/
theorem couplingResidual_eq_zero_iff :
    couplingResidual V μ gained total force = 0 ↔
      force ≤ 0 ∨ ∀ k, V * μ * gained k + total k = 0 := by
  by_cases force_pos : 0 < force
  · have squares_nonneg : ∀ k ∈ Finset.univ, 0 ≤ (V * μ * gained k + total k) ^ 2 :=
      fun k _ => sq_nonneg _
    have value : couplingResidual V μ gained total force =
        √(∑ k, (V * μ * gained k + total k) ^ 2) / force := by
      simp only [couplingResidual, force_pos, ↓reduceIte]
    rw [value, div_eq_zero_iff,
      Real.sqrt_eq_zero (Finset.sum_nonneg squares_nonneg),
      Finset.sum_eq_zero_iff_of_nonneg squares_nonneg]
    constructor
    · rintro (balanced | no_force)
      · exact Or.inr fun k => (pow_eq_zero_iff two_ne_zero).mp (balanced k (Finset.mem_univ k))
      · exact absurd no_force force_pos.ne'
    · rintro (no_force | balanced)
      · exact absurd force_pos (not_lt.mpr no_force)
      · exact Or.inl fun k _ => by rw [balanced k, zero_pow two_ne_zero]
  · have value : couplingResidual V μ gained total force = 0 := by
      simp only [couplingResidual, force_pos, ↓reduceIte]
    exact iff_of_true value (Or.inl (not_lt.mp force_pos))

/-- **The residual times the force exerted is the momentum imbalance.** It turns a reported
residual back into a force. -/
theorem sqrt_imbalance_eq (force_pos : 0 < force) :
    √(∑ k, (V * μ * gained k + total k) ^ 2) = couplingResidual V μ gained total force * force := by
  simp only [couplingResidual, force_pos, ↓reduceIte]
  rw [div_mul_cancel₀ _ force_pos.ne']

/-- **Each component of the momentum imbalance is at most the residual times the force
exerted.** It bounds what a solve failed to return to the fluid. -/
theorem abs_imbalance_le (force_pos : 0 < force) (k : Fin 3) :
    |V * μ * gained k + total k| ≤ couplingResidual V μ gained total force * force := by
  rw [← sqrt_imbalance_eq force_pos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun k => (V * μ * gained k + total k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

variable {uRead F : Fin 3 → κ → ℝ} {after : Fin 3 → ι → ℝ}

/-- **What the residual of a solve measures.** It is zero exactly where the fluid exerted no
force or the drag-weighted lag of the cells' readings vanishes in every component. -/
theorem flowCouplingResidual_eq_zero_iff (V_ne_zero : V ≠ 0) (μ_ne_zero : μ ≠ 0)
    (normalized : ∀ c, ∑ i, w c i = 1) :
    flowCouplingResidual w V μ ζ uRead F after = 0 ↔
      exerted F = 0 ∨ ∀ k, ∑ c, ζ c * (uRead k c - read w (after k) c) = 0 := by
  have none_iff : exerted F ≤ 0 ↔ exerted F = 0 :=
    ⟨fun none => le_antisymm none (exerted_nonneg F), fun none => none.le⟩
  rw [flowCouplingResidual, couplingResidual_eq_zero_iff, none_iff]
  simp only [mul_received_add_sum V_ne_zero μ_ne_zero normalized]

/-- **The residual is zero at a consistent state**, where every cell read the velocity the solve
returned. It is why the engine's residual falls to rounding for cells at rest in a steady flow. -/
theorem flowCouplingResidual_eq_zero_of_consistent (V_ne_zero : V ≠ 0) (μ_ne_zero : μ ≠ 0)
    (normalized : ∀ c, ∑ i, w c i = 1) (consistent : ∀ k c, uRead k c = read w (after k) c) :
    flowCouplingResidual w V μ ζ uRead F after = 0 := by
  rw [flowCouplingResidual_eq_zero_iff V_ne_zero μ_ne_zero normalized]
  exact Or.inr fun k => Finset.sum_eq_zero fun c _ => by rw [consistent k c, sub_self, mul_zero]

end Deposit

namespace PressureGrid

variable {φ : Type*} [Fintype φ] [DecidableEq φ] {faces : PressureGrid φ} {e d : φ → ℝ}

/-- The drag density adds to the diagonal of the stencil. -/
theorem stencil_add : faces.stencil (e + d) = faces.stencil e + diagonal d := by
  rw [stencil, stencil, add_assoc, diagonal_add]
  rfl

/-- **The stencil with the cells' drag is positive definite for every drag density** that is not
negative. It is why the solve is the same kind of solve however hard the cells drag. -/
theorem posDef_stencil_add_drag (connected : faces.IsConnected) (e_nonneg : ∀ i, 0 ≤ e i)
    (held : ∃ i, 0 < e i) (d_nonneg : ∀ i, 0 ≤ d i) : (faces.stencil (e + d)).PosDef :=
  posDef_stencil connected (fun i => add_nonneg (e_nonneg i) (d_nonneg i))
    (held.imp fun i e_pos => add_pos_of_pos_of_nonneg e_pos (d_nonneg i))

end PressureGrid

namespace StaggeredGrid

variable {φ ι : Type*} [Fintype φ] [Fintype ι] [DecidableEq φ] (grid : StaggeredGrid φ ι)

/-- **Drag keeps the momentum operator positive definite.** Adding a drag density `d ≥ 0` to the
diagonal leaves a system of the same kind, with one velocity for every forcing. -/
def withDrag (d : φ → ℝ) (d_nonneg : ∀ i, 0 ≤ d i) : StaggeredGrid φ ι where
  A := grid.A + diagonal d
  D := grid.D
  posDef_A := grid.posDef_A.add_posSemidef (PosSemidef.diagonal d_nonneg)

end StaggeredGrid

/-- **Cells that exchange momentum with a flow.** Cells indexed by `κ` and the unknowns of the
flow by `φ`; each cell follows the drag balance with a scalar drag. -/
structure MomentumExchange (κ φ : Type*) [Fintype φ] where
  /-- `w`, the weights through which each cell reads and feeds the flow -/
  w : κ → φ → ℝ
  /-- `V`, the volume of a voxel -/
  V : ℝ
  /-- `μ`, the viscosity -/
  μ : ℝ
  /-- `ζ`, the fluid's drag on each cell -/
  ζ : κ → ℝ
  /-- `s`, the friction of the surfaces that press on each cell -/
  s : κ → ℝ
  /-- the force of each cell's contacts -/
  contact : κ → ℝ
  /-- a voxel has volume -/
  V_pos : 0 < V
  /-- the fluid is viscous -/
  μ_pos : 0 < μ
  /-- the fluid resists each cell -/
  ζ_pos : ∀ c, 0 < ζ c
  /-- friction resists motion and never drives it -/
  s_nonneg : ∀ c, 0 ≤ s c
  /-- no weight is negative -/
  w_nonneg : ∀ c i, 0 ≤ w c i
  /-- the weights of a cell sum to at most one: to one where every site it reaches carries
  flow -/
  sum_w_le_one : ∀ c, ∑ i, w c i ≤ 1

namespace MomentumExchange

variable {κ φ ι : Type*} [Fintype κ] [Fintype φ] [Fintype ι] [DecidableEq φ]
  (cells : MomentumExchange κ φ)

/-- **The drag density of the cells**, `d_i = Σ_c ζ_c w_ci / (V μ)`. -/
noncomputable def d (i : φ) : ℝ :=
  dragDensity cells.w cells.V cells.μ cells.ζ i

/-- **The velocity of each cell** in fluid of velocity `u`: the solution `v` of
`s v + ζ (v - read(u)) = F`, which is `(ζ read(u) + F) / (s + ζ)`. -/
noncomputable def velocity (u : φ → ℝ) (c : κ) : ℝ :=
  (cells.ζ c * read cells.w u c + cells.contact c) / (cells.s c + cells.ζ c)

/-- **The force the fluid exerts on each cell**, `ζ (read(u) - v)`. -/
noncomputable def fluidForce (u : φ → ℝ) (c : κ) : ℝ :=
  dragForce (cells.ζ c) (read cells.w u c) (cells.velocity u c)

/-- **The source the cells deposit** after reading the velocity `u`. -/
noncomputable def source (u : φ → ℝ) (i : φ) : ℝ :=
  dragSource cells.w cells.V cells.μ cells.ζ (read cells.w u) (cells.fluidForce u) i

/-- **The response of a cell**, `ρ = ζ² / (s + ζ)`: what its share of the source gains per unit
of the velocity it reads. -/
noncomputable def response (c : κ) : ℝ :=
  cells.ζ c ^ 2 / (cells.s c + cells.ζ c)

/-- **The force density the fluid receives** from the cells in a flow of velocity `u`,
`source(u)_i - d_i u_i`. -/
noncomputable def exchanged (u : φ → ℝ) (i : φ) : ℝ :=
  cells.source u i - cells.d i * u i

/-- **The energy of the solve**, `E(x) = x · (A + diag d) x`. -/
noncomputable def energy (grid : StaggeredGrid φ ι) (x : φ → ℝ) : ℝ :=
  x ⬝ᵥ (grid.A + diagonal cells.d) *ᵥ x

/-- **The drag's part of the energy**, `N(x) = Σ_i d_i x_i²`. -/
noncomputable def dragEnergy (x : φ → ℝ) : ℝ :=
  ∑ i, cells.d i * x i ^ 2

omit [DecidableEq φ] in
/-- The drag density is not negative. -/
theorem d_nonneg (i : φ) : 0 ≤ cells.d i :=
  div_nonneg (div_nonneg (Finset.sum_nonneg fun c _ =>
    mul_nonneg (cells.w_nonneg c i) (cells.ζ_pos c).le) cells.V_pos.le) cells.μ_pos.le

/-- **One exchange.** The flow solved with the cells' whole drag on its own velocity `uNew` and
the source the cells built from the velocity `uOld` they read. -/
def IsStep (grid : StaggeredGrid φ ι) (f uOld uNew : φ → ℝ) (p : ι → ℝ) : Prop :=
  (grid.withDrag cells.d cells.d_nonneg).IsFlow (f + cells.source uOld) uNew p

/-- **The coupled system.** A flow whose forcing holds the force the cells return in that same
flow. -/
def IsCoupled (grid : StaggeredGrid φ ι) (f u : φ → ℝ) (p : ι → ℝ) : Prop :=
  grid.IsFlow (f + cells.exchanged u) u p

variable {cells} {grid : StaggeredGrid φ ι} {f u u' uOld uOld' uNew uNew' : φ → ℝ}
  {p p' : ι → ℝ}

omit [Fintype κ] [DecidableEq φ] in
/-- **The velocity balances the forces on the cell**, `s v + ζ (v - read(u)) = F`. -/
theorem balance_velocity (u : φ → ℝ) (c : κ) :
    cells.s c * cells.velocity u c + cells.ζ c * (cells.velocity u c - read cells.w u c) =
      cells.contact c := by
  have resistance_ne : cells.s c + cells.ζ c ≠ 0 :=
    (add_pos_of_nonneg_of_pos (cells.s_nonneg c) (cells.ζ_pos c)).ne'
  unfold velocity
  field_simp
  ring

omit [Fintype κ] [DecidableEq φ] in
/-- **A cell held by nothing moves with the fluid and feels no force.** -/
theorem fluidForce_of_free (u : φ → ℝ) {c : κ} (no_friction : cells.s c = 0)
    (no_contact : cells.contact c = 0) :
    cells.velocity u c = read cells.w u c ∧ cells.fluidForce u c = 0 := by
  have moves : cells.velocity u c = read cells.w u c := by
    unfold velocity
    rw [no_friction, no_contact, add_zero, zero_add, mul_div_cancel_left₀ _ (cells.ζ_pos c).ne']
  exact ⟨moves, by rw [fluidForce, dragForce, moves, sub_self, mul_zero]⟩

omit [DecidableEq φ] in
/-- **The source is each cell's drag times its own velocity**, spread over the grid. It is the
documentation's statement that the solve is fully implicit for a sphere. -/
theorem source_eq (u : φ → ℝ) (i : φ) :
    cells.source u i =
      spread cells.w (fun c => cells.ζ c * cells.velocity u c) i / cells.V / cells.μ := by
  unfold source dragSource fluidForce dragForce
  congr 3
  funext c
  ring

/-- **The fixed points of an exchange are the solutions of the coupled system.** It identifies
what repeated exchanges converge to. -/
theorem isStep_self_iff : cells.IsStep grid f u u p ↔ cells.IsCoupled grid f u p := by
  have dragged : (grid.A + diagonal cells.d) *ᵥ u = grid.A *ᵥ u + fun i => cells.d i * u i := by
    rw [add_mulVec]
    congr 1
    funext i
    rw [mulVec_diagonal]
  constructor
  · intro step
    refine ⟨?_, step.incompressible⟩
    have momentum := step.momentum
    change (grid.A + diagonal cells.d) *ᵥ u + grid.G *ᵥ p = _ at momentum
    rw [dragged] at momentum
    funext i
    have at_i := congrFun momentum i
    simp only [Pi.add_apply, exchanged] at at_i ⊢
    linarith
  · intro coupled
    refine ⟨?_, coupled.incompressible⟩
    have momentum := coupled.momentum
    change (grid.A + diagonal cells.d) *ᵥ u + grid.G *ᵥ p = _
    rw [dragged]
    funext i
    have at_i := congrFun momentum i
    simp only [Pi.add_apply, exchanged] at at_i ⊢
    linarith

/-- **An exchange determines the next velocity.** It makes the exchange a map of velocities. -/
theorem IsStep.unique (step : cells.IsStep grid f uOld uNew p)
    (step' : cells.IsStep grid f uOld uNew' p') : uNew = uNew' :=
  StaggeredGrid.IsFlow.u_unique step step'

omit [DecidableEq φ] in
/-- **The exchanged force sums to the opposite of the force on the cells**, in any velocity the
cells read and the fluid holds alike. It is Newton's third law for the coupled system. -/
theorem sum_exchanged (normalized : ∀ c, ∑ i, cells.w c i = 1) (u : φ → ℝ) :
    cells.V * cells.μ * ∑ i, cells.exchanged u i = -∑ c, cells.fluidForce u c :=
  mul_received_eq_neg_sum cells.V_pos.ne' cells.μ_pos.ne' normalized fun _ => rfl

omit [Fintype κ] [DecidableEq φ] in
/-- A weighted mean squared is at most the weighted mean of squares. -/
private theorem sq_read_le (x : φ → ℝ) (c : κ) :
    read cells.w x c ^ 2 ≤ read cells.w (fun i => x i ^ 2) c := by
  have squares_nonneg : 0 ≤ ∑ i, cells.w c i * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (cells.w_nonneg c i) (sq_nonneg _)
  have cauchy : (∑ i, cells.w c i * x i) ^ 2 ≤ (∑ i, cells.w c i) * ∑ i, cells.w c i * x i ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => cells.w_nonneg c i)
      (fun i _ => mul_nonneg (cells.w_nonneg c i) (sq_nonneg _)) (fun i _ => by
        rw [mul_pow, sq (cells.w c i), mul_assoc])
  unfold read
  nlinarith [mul_le_mul_of_nonneg_right (cells.sum_w_le_one c) squares_nonneg]

omit [DecidableEq φ] in
/-- **The drag density dominates the drag of the cells on what they read**,
`Σ_c ζ_c read(x)_c² / (V μ) ≤ Σ_i d_i x_i²`. It is where gathering each cell's drag onto the
sites makes the exchange stable. -/
theorem sum_mul_sq_read_le (x : φ → ℝ) :
    (∑ c, cells.ζ c * read cells.w x c ^ 2) / cells.V / cells.μ ≤ cells.dragEnergy x := by
  have gathered : cells.dragEnergy x =
      (∑ c, cells.ζ c * read cells.w (fun i => x i ^ 2) c) / cells.V / cells.μ := by
    rw [sum_mul_read, Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      rw [d, dragDensity]
      ring
  rw [gathered]
  have V_pos := cells.V_pos
  have μ_pos := cells.μ_pos
  gcongr with c _
  · exact (cells.ζ_pos c).le
  · exact sq_read_le x c

/-- The energy is the viscous part and the drag's part. -/
theorem energy_eq (x : φ → ℝ) :
    cells.energy grid x = x ⬝ᵥ grid.A *ᵥ x + cells.dragEnergy x := by
  unfold energy dragEnergy
  rw [add_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **An exchange contracts by the cells' response.** Two solves with the cells' drag, whose
sources differ by the spreading of `ρ_c read(x)_c` with `|ρ_c| ≤ θ ζ_c`, differ in energy by at
most `θ² Σ_i d_i x_i²`. It is the contraction for any law by which cells answer the fluid. -/
theorem energy_le_of_response {θ : ℝ} {ρ : κ → ℝ} {source source' x : φ → ℝ}
    (flow : (grid.withDrag cells.d cells.d_nonneg).IsFlow (f + source) u p)
    (flow' : (grid.withDrag cells.d cells.d_nonneg).IsFlow (f + source') u' p')
    (bounded : ∀ c, |ρ c| ≤ θ * cells.ζ c)
    (responds : ∀ i, source i - source' i =
      spread cells.w (fun c => ρ c * read cells.w x c) i / cells.V / cells.μ) :
    cells.energy grid (u - u') ≤ θ ^ 2 * cells.dragEnergy x := by
  have difference := flow.add (flow'.smul (-1))
  have forcing_eq : f + source + (-1 : ℝ) • (f + source') = source - source' := by module
  have velocity_eq : u + (-1 : ℝ) • u' = u - u' := by module
  rw [forcing_eq, velocity_eq] at difference
  have work := difference.dotProduct_forcing difference.incompressible
  change (source - source') ⬝ᵥ (u - u') = (grid.A + diagonal cells.d) *ᵥ (u - u') ⬝ᵥ (u - u')
    at work
  rw [dotProduct_comm ((grid.A + diagonal cells.d) *ᵥ (u - u'))] at work
  change _ = cells.energy grid (u - u') at work
  have through_cells : (source - source') ⬝ᵥ (u - u') =
      (∑ c, ρ c * read cells.w x c * read cells.w (u - u') c) / cells.V / cells.μ := by
    rw [sum_mul_read, Finset.sum_div, Finset.sum_div]
    simp only [dotProduct, Pi.sub_apply, responds]
    exact Finset.sum_congr rfl fun i _ => by ring
  have termwise : ∀ c, ρ c * read cells.w x c * read cells.w (u - u') c ≤
      (θ ^ 2 * (cells.ζ c * read cells.w x c ^ 2) +
        cells.ζ c * read cells.w (u - u') c ^ 2) / 2 := by
    intro c
    set r := read cells.w x c
    set r' := read cells.w (u - u') c
    have ζ_pos := cells.ζ_pos c
    have θ_ζ_nonneg : 0 ≤ θ * cells.ζ c := (abs_nonneg _).trans (bounded c)
    have θ_nonneg : 0 ≤ θ := nonneg_of_mul_nonneg_left θ_ζ_nonneg ζ_pos
    have product_le : ρ c * r * r' ≤ θ * cells.ζ c * (|r| * |r'|) := by
      calc ρ c * r * r' ≤ |ρ c * r * r'| := le_abs_self _
        _ = |ρ c| * (|r| * |r'|) := by rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ θ * cells.ζ c * (|r| * |r'|) :=
          mul_le_mul_of_nonneg_right (bounded c) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have mean_le : 2 * (θ * |r|) * |r'| ≤ (θ * |r|) ^ 2 + |r'| ^ 2 := two_mul_le_add_sq _ _
    rw [mul_pow, sq_abs, sq_abs] at mean_le
    nlinarith [mul_le_mul_of_nonneg_left mean_le ζ_pos.le]
  have summed : (∑ c, ρ c * read cells.w x c * read cells.w (u - u') c) / cells.V / cells.μ ≤
      (θ ^ 2 * ((∑ c, cells.ζ c * read cells.w x c ^ 2) / cells.V / cells.μ) +
        (∑ c, cells.ζ c * read cells.w (u - u') c ^ 2) / cells.V / cells.μ) / 2 := by
    have sum_le := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => termwise c
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] at sum_le
    have V_pos := cells.V_pos
    have μ_pos := cells.μ_pos
    calc (∑ c, ρ c * read cells.w x c * read cells.w (u - u') c) / cells.V / cells.μ
        ≤ ((θ ^ 2 * ∑ c, cells.ζ c * read cells.w x c ^ 2 +
            ∑ c, cells.ζ c * read cells.w (u - u') c ^ 2) / 2) / cells.V / cells.μ := by
          gcongr
      _ = _ := by ring
  have old_le := sum_mul_sq_read_le (cells := cells) x
  have new_le := sum_mul_sq_read_le (cells := cells) (u - u')
  have viscous_nonneg := grid.dotProduct_A_nonneg (u - u')
  have split := energy_eq (cells := cells) (grid := grid) (u - u')
  have scaled := mul_le_mul_of_nonneg_left old_le (sq_nonneg θ)
  rw [through_cells] at work
  linarith

omit [Fintype κ] [DecidableEq φ] in
/-- What a cell deposits changes with what it reads by its response. -/
private theorem ζ_mul_velocity_sub (c : κ) :
    cells.ζ c * cells.velocity uOld c - cells.ζ c * cells.velocity uOld' c =
      cells.response c * read cells.w (uOld - uOld') c := by
  have resistance_ne : cells.s c + cells.ζ c ≠ 0 :=
    (add_pos_of_nonneg_of_pos (cells.s_nonneg c) (cells.ζ_pos c)).ne'
  have read_sub : read cells.w (uOld - uOld') c = read cells.w uOld c - read cells.w uOld' c := by
    simp only [read, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [read_sub]
  unfold velocity response
  field_simp
  ring

omit [Fintype κ] [DecidableEq φ] in
/-- **The fluid's share of a cell's resistance is at most one**, so `θ = 1` serves every
colony. -/
theorem le_one_mul (c : κ) : cells.ζ c ≤ 1 * (cells.s c + cells.ζ c) := by
  have s_nonneg := cells.s_nonneg c
  linarith

/-- **One exchange contracts by the fluid's share of the cells' resistance.** Where
`ζ_c ≤ θ (s_c + ζ_c)` for every cell, two exchanges of one forcing end within `θ² N` of each
other in energy, for the drag's part `N` of the energy of where they began. It is the
documentation's claim that the splitting is stable however hard the cells drag, for one drag
coefficient to a cell and weights that do not change and that fall on the solver's unknowns. -/
theorem IsStep.energy_sub_le {θ : ℝ} (step : cells.IsStep grid f uOld uNew p)
    (step' : cells.IsStep grid f uOld' uNew' p')
    (held : ∀ c, cells.ζ c ≤ θ * (cells.s c + cells.ζ c)) :
    cells.energy grid (uNew - uNew') ≤ θ ^ 2 * cells.dragEnergy (uOld - uOld') := by
  refine energy_le_of_response (ρ := cells.response) step step' ?_ ?_
  · intro c
    have ζ_pos := cells.ζ_pos c
    have resistance_pos : 0 < cells.s c + cells.ζ c :=
      add_pos_of_nonneg_of_pos (cells.s_nonneg c) ζ_pos
    unfold response
    rw [abs_of_nonneg (by positivity), div_le_iff₀ resistance_pos]
    nlinarith [mul_le_mul_of_nonneg_left (held c) ζ_pos.le]
  · intro i
    rw [source_eq, source_eq]
    have spread_sub : spread cells.w (fun c => cells.ζ c * cells.velocity uOld c) i -
        spread cells.w (fun c => cells.ζ c * cells.velocity uOld' c) i =
          spread cells.w (fun c => cells.response c * read cells.w (uOld - uOld') c) i := by
      simp only [spread]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [← mul_sub, ζ_mul_velocity_sub]
    rw [← spread_sub]
    ring

/-- **One exchange contracts in the energy of the solve**, `(1 + α) E(e') ≤ θ² E(e)`, where the
grid's own operator resists at least `α` times as the cells do. With `θ ≤ 1` and `α ≥ 0` the
factor `θ² / (1 + α)` is at most one, and less than one where either is strict. -/
theorem IsStep.contracts {θ α : ℝ} (step : cells.IsStep grid f uOld uNew p)
    (step' : cells.IsStep grid f uOld' uNew' p')
    (held : ∀ c, cells.ζ c ≤ θ * (cells.s c + cells.ζ c)) (α_nonneg : 0 ≤ α)
    (coercive : ∀ x, α * cells.dragEnergy x ≤ x ⬝ᵥ grid.A *ᵥ x) :
    (1 + α) * cells.energy grid (uNew - uNew') ≤ θ ^ 2 * cells.energy grid (uOld - uOld') := by
  have one_exchange := step.energy_sub_le step' held
  have split := energy_eq (cells := cells) (grid := grid) (uOld - uOld')
  have resisted := coercive (uOld - uOld')
  have widened := mul_le_mul_of_nonneg_left one_exchange (add_nonneg zero_le_one α_nonneg)
  have scaled : θ ^ 2 * ((1 + α) * cells.dragEnergy (uOld - uOld')) ≤
      θ ^ 2 * cells.energy grid (uOld - uOld') :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg θ)
  linarith

/-- **Repeated exchanges approach the coupled solution**, with the ratio `θ² / (1 + α)` in
energy at every exchange. It is the convergence of the lagged coupling for cells and a forcing
that hold still. -/
theorem energy_sub_coupled_le {θ α : ℝ} {us : ℕ → φ → ℝ} {ps : ℕ → ι → ℝ}
    (coupled : cells.IsCoupled grid f u p)
    (steps : ∀ n, cells.IsStep grid f (us n) (us (n + 1)) (ps n))
    (held : ∀ c, cells.ζ c ≤ θ * (cells.s c + cells.ζ c)) (α_nonneg : 0 ≤ α)
    (coercive : ∀ x, α * cells.dragEnergy x ≤ x ⬝ᵥ grid.A *ᵥ x) (n : ℕ) :
    cells.energy grid (us n - u) ≤ (θ ^ 2 / (1 + α)) ^ n * cells.energy grid (us 0 - u) := by
  have one_add_pos : 0 < 1 + α := add_pos_of_pos_of_nonneg one_pos α_nonneg
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n previous =>
    have one_exchange :=
      (steps n).contracts (isStep_self_iff.mpr coupled) held α_nonneg coercive
    have ratio_nonneg : 0 ≤ θ ^ 2 / (1 + α) := div_nonneg (sq_nonneg θ) one_add_pos.le
    calc cells.energy grid (us (n + 1) - u)
        ≤ θ ^ 2 / (1 + α) * cells.energy grid (us n - u) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ one_add_pos]
          linarith
      _ ≤ θ ^ 2 / (1 + α) * ((θ ^ 2 / (1 + α)) ^ n * cells.energy grid (us 0 - u)) :=
          mul_le_mul_of_nonneg_left previous ratio_nonneg
      _ = _ := by ring

end MomentumExchange

end MicroSimulator

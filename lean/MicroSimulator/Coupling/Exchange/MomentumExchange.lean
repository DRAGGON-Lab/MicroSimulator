module

public import MicroSimulator.Coupling.Exchange.Basic /- read, spread -/
public import MicroSimulator.Flow.Resolved.StaggeredGrid /- StaggeredGrid, IsFlow -/
public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset /- Cauchy-Schwarz for sums -/

/-!
# The exchange of momentum between cells and the flow

A cell feels the drag of the fluid that passes it, and the fluid feels the opposite force. The two
are computed in turn. A cell reads the velocity `u_c` of the fluid and feels the force `F_c`, and
the fluid is then solved again with what the cells leave on its sites: from the drag `ζ_c` of each
cell, its weights `w_ci`, the volume `V` of a site and the viscosity `μ`, a *drag density* and a
*source*,

  `d_i = Σ_c ζ_c w_ci / (V μ)`,   `s_i = Σ_c (ζ_c u_c - F_c) w_ci / (V μ)`.

The force density the fluid receives is `s_i - d_i u_i`, and `u` there is the new velocity. Summed
over the sites it is the opposite of the force on the cells as soon as each cell has read what the
new velocity gives it, `mul_received_eq_neg_sum`: Newton's third law holds on the grid, because a
cell reads and spreads with one set of weights.

Why the whole drag goes to the new velocity is a question of stability. A drag on the right side,
from the old velocity, would blow up once the cells resist more than the grid does. On the left it
adds to the diagonal of a positive definite operator, so every solve has one velocity however hard
the cells drag. What lags is the source alone.

For cells pressed on by a friction `s_c` and a contact force, one exchange takes a difference `e`
between two velocities to `e'`, and in the energy `E(x) = x · (A + diag d) x` of the solve

  `(1 + α) E(e') ≤ θ² E(e)`,

by `IsStep.contracts`. Here `θ ≤ 1` is the largest share of a cell's resistance that is the fluid's,
`ζ_c / (s_c + ζ_c)`, and `α ≥ 0` is how many times harder the grid resists than the cells do. So
exchanges never drift apart, and they approach the coupled flow, in which cells and fluid agree,
`energy_sub_coupled_le`. The reason is that a weighted mean squared is at most the weighted mean of
the squares: the drag density dominates the drag of the cells on what they read.

A cell here has one drag coefficient for every direction, and reads and spreads on the unknowns of
the solve.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

section Deposit

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (w : κ → ι → ℝ) (V μ : ℝ)

/-- **The drag density**, `d_i = Σ_c ζ_c w_ci / (V μ)`. -/
noncomputable def dragDensity (ζ : κ → ℝ) (i : ι) : ℝ :=
  spread w ζ i / V / μ

/-- **The source**, `s_i = Σ_c (ζ_c u_c - F_c) w_ci / (V μ)`, one component of it, for the
velocity `u_c` each cell read and the force `F_c` the fluid exerted on it. -/
noncomputable def dragSource (ζ uRead F : κ → ℝ) (i : ι) : ℝ :=
  spread w (fun c => ζ c * uRead c - F c) i / V / μ

/-- **What the fluid received**, `Σ_i (s_i - d_i u_i)`, one component of it, per unit of volume
and viscosity, for the velocity `u` the solve returned. -/
def received (d source after : ι → ℝ) : ℝ :=
  ∑ i, (source i - d i * after i)

variable {w V μ} {ζ uRead F : κ → ℝ} {after : ι → ℝ}

/-- **The momentum imbalance is the drag-weighted lag**,
`V μ Σ_i (s_i - d_i u_i) + Σ_c F_c = Σ_c ζ_c (u_c - read(u)_c)`. It turns the sums over the grid
into sums over the cells. -/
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

/-- **Newton's third law on the grid, at a consistent state.** Where every cell read the velocity
the solve returned, the fluid receives the opposite of the force it exerted on the cells. It is
the conservation of momentum the exchange is built for. -/
theorem mul_received_eq_neg_sum (V_ne_zero : V ≠ 0) (μ_ne_zero : μ ≠ 0)
    (normalized : ∀ c, ∑ i, w c i = 1) (consistent : ∀ c, uRead c = read w after c) :
    V * μ * received (dragDensity w V μ ζ) (dragSource w V μ ζ uRead F) after = -∑ c, F c := by
  have balance := mul_received_add_sum (after := after) (F := F) V_ne_zero μ_ne_zero normalized
    (ζ := ζ) (uRead := uRead)
  simp only [consistent, sub_self, mul_zero, Finset.sum_const_zero] at balance
  linarith

end Deposit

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
  cells.ζ c * (read cells.w u c - cells.velocity u c)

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

omit [DecidableEq φ] in
/-- **The source is each cell's drag times its own velocity**, spread over the grid. -/
theorem source_eq (u : φ → ℝ) (i : φ) :
    cells.source u i =
      spread cells.w (fun c => cells.ζ c * cells.velocity u c) i / cells.V / cells.μ := by
  unfold source dragSource fluidForce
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

/-- **One exchange contracts by the fluid's share of the cells' resistance.** Where
`ζ_c ≤ θ (s_c + ζ_c)` for every cell, two exchanges of one forcing end within `θ² N` of each
other in energy, for the drag's part `N` of the energy of where they began. -/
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

import MicroSimulator.Coupling.Scheme.MomentumExchange

/-!
# The exchange of momentum between cells and the flow

What the fluid receives from the cells, the coupling residual, and the contraction of an
exchange, used from outside the library.
-/

open MicroSimulator Numerics Matrix MomentumExchange

/-- The engine recovers the velocity a cell read from its velocity and the force on it. -/
example (balance : DragBalance) :
    balance.v + balance.past balance.fluidForce = balance.u :=
  balance.v_add_past_fluidForce

/-- The response of a rod along a principal direction is at most its mean drag. -/
example {mean ζ s : ℝ} (ζ_pos : 0 < ζ) (ζ_le : ζ ≤ 2 * mean) (s_nonneg : 0 ≤ s) :
    |mean - s * ζ / (s + ζ)| ≤ mean :=
  abs_meanDrag_sub_le ζ_pos ζ_le s_nonneg

/-- An explicit drag moves two iterations apart by the factor `ζ / a`. -/
example {a ζ f u u' v v' : ℝ} (a_pos : 0 < a) (ζ_nonneg : 0 ≤ ζ)
    (step_u : a * u' = f - ζ * u) (step_v : a * v' = f - ζ * v) :
    |u' - v'| = ζ / a * |u - v| :=
  abs_sub_of_explicit a_pos ζ_nonneg step_u step_v

section Deposit

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {w : κ → ι → ℝ} {V μ : ℝ}

/-- The momentum imbalance is the drag-weighted lag of the cells' readings. -/
example {ζ uRead F : κ → ℝ} {after : ι → ℝ} (V_ne_zero : V ≠ 0) (μ_ne_zero : μ ≠ 0)
    (normalized : ∀ c, ∑ i, w c i = 1) :
    V * μ * received (dragDensity w V μ ζ) (dragSource w V μ ζ uRead F) after + ∑ c, F c =
      ∑ c, ζ c * (uRead c - read w after c) :=
  mul_received_add_sum V_ne_zero μ_ne_zero normalized

/-- The fluid receives the opposite of what it exerted exactly when the lag balances. -/
example {ζ uRead F : κ → ℝ} {after : ι → ℝ} (V_ne_zero : V ≠ 0) (μ_ne_zero : μ ≠ 0)
    (normalized : ∀ c, ∑ i, w c i = 1) :
    V * μ * received (dragDensity w V μ ζ) (dragSource w V μ ζ uRead F) after = -∑ c, F c ↔
      ∑ c, ζ c * (uRead c - read w after c) = 0 :=
  mul_received_eq_neg_sum_iff V_ne_zero μ_ne_zero normalized

/-- Newton's third law on the grid, at a consistent state. -/
example {ζ uRead F : κ → ℝ} {after : ι → ℝ} (V_ne_zero : V ≠ 0) (μ_ne_zero : μ ≠ 0)
    (normalized : ∀ c, ∑ i, w c i = 1) (consistent : ∀ c, uRead c = read w after c) :
    V * μ * received (dragDensity w V μ ζ) (dragSource w V μ ζ uRead F) after = -∑ c, F c :=
  mul_received_eq_neg_sum V_ne_zero μ_ne_zero normalized consistent

/-- A balanced exchange need not be consistent. -/
example :
    ∃ (w : Bool → Unit → ℝ) (ζ uRead : Bool → ℝ) (after : Unit → ℝ),
      (∀ c, ∑ i, w c i = 1) ∧ ∑ c, ζ c * (uRead c - read w after c) = 0 ∧
        ¬ ∀ c, uRead c = read w after c :=
  exists_balanced_not_consistent

/-- The residual is zero exactly where nothing was exerted or the momentum balances. -/
example {gained total : Fin 3 → ℝ} {force : ℝ} :
    couplingResidual V μ gained total force = 0 ↔
      force ≤ 0 ∨ ∀ k, V * μ * gained k + total k = 0 :=
  couplingResidual_eq_zero_iff

/-- The residual times the force exerted is the momentum imbalance. -/
example {gained total : Fin 3 → ℝ} {force : ℝ} (force_pos : 0 < force) :
    √(∑ k, (V * μ * gained k + total k) ^ 2) = couplingResidual V μ gained total force * force :=
  sqrt_imbalance_eq force_pos

/-- Each component of the imbalance is at most the residual times the force exerted. -/
example {gained total : Fin 3 → ℝ} {force : ℝ} (force_pos : 0 < force) (k : Fin 3) :
    |V * μ * gained k + total k| ≤ couplingResidual V μ gained total force * force :=
  abs_imbalance_le force_pos k

/-- What the residual of a solve measures. -/
example {ζ : κ → ℝ} {uRead F : Fin 3 → κ → ℝ} {after : Fin 3 → ι → ℝ} (V_ne_zero : V ≠ 0)
    (μ_ne_zero : μ ≠ 0) (normalized : ∀ c, ∑ i, w c i = 1) :
    flowCouplingResidual w V μ ζ uRead F after = 0 ↔
      exerted F = 0 ∨ ∀ k, ∑ c, ζ c * (uRead k c - read w (after k) c) = 0 :=
  flowCouplingResidual_eq_zero_iff V_ne_zero μ_ne_zero normalized

/-- The residual is zero at a consistent state. -/
example {ζ : κ → ℝ} {uRead F : Fin 3 → κ → ℝ} {after : Fin 3 → ι → ℝ} (V_ne_zero : V ≠ 0)
    (μ_ne_zero : μ ≠ 0) (normalized : ∀ c, ∑ i, w c i = 1)
    (consistent : ∀ k c, uRead k c = read w (after k) c) :
    flowCouplingResidual w V μ ζ uRead F after = 0 :=
  flowCouplingResidual_eq_zero_of_consistent V_ne_zero μ_ne_zero normalized consistent

end Deposit

/-- The stencil with the cells' drag is positive definite for every drag density. -/
example {φ : Type*} [Fintype φ] [DecidableEq φ] {faces : PressureGrid φ} {e d : φ → ℝ}
    (connected : faces.IsConnected) (e_nonneg : ∀ i, 0 ≤ e i) (held : ∃ i, 0 < e i)
    (d_nonneg : ∀ i, 0 ≤ d i) : (faces.stencil (e + d)).PosDef :=
  PressureGrid.posDef_stencil_add_drag connected e_nonneg held d_nonneg

section Exchange

variable {κ φ ι : Type*} [Fintype κ] [Fintype φ] [Fintype ι] [DecidableEq φ]
  {cells : MomentumExchange κ φ} {grid : StaggeredGrid φ ι}
  {f u uOld uOld' uNew uNew' : φ → ℝ} {p p' : ι → ℝ}

/-- The source is each cell's drag times its own velocity. -/
example (u : φ → ℝ) (i : φ) :
    cells.source u i =
      spread cells.w (fun c => cells.ζ c * cells.velocity u c) i / cells.V / cells.μ :=
  source_eq u i

/-- The fixed points of an exchange are the solutions of the coupled system. -/
example : cells.IsStep grid f u u p ↔ cells.IsCoupled grid f u p :=
  isStep_self_iff

/-- An exchange determines the next velocity. -/
example (step : cells.IsStep grid f uOld uNew p) (step' : cells.IsStep grid f uOld uNew' p') :
    uNew = uNew' :=
  step.unique step'

/-- The exchanged force sums to the opposite of the force on the cells. -/
example (normalized : ∀ c, ∑ i, cells.w c i = 1) (u : φ → ℝ) :
    cells.V * cells.μ * ∑ i, cells.exchanged u i = -∑ c, cells.fluidForce u c :=
  sum_exchanged normalized u

/-- The drag density dominates the drag of the cells on what they read. -/
example (x : φ → ℝ) :
    (∑ c, cells.ζ c * read cells.w x c ^ 2) / cells.V / cells.μ ≤ cells.dragEnergy x :=
  sum_mul_sq_read_le x

/-- An exchange contracts by the cells' response, whatever law the response follows. -/
example {θ : ℝ} {ρ : κ → ℝ} {source source' x u' : φ → ℝ}
    (flow : (grid.withDrag cells.d cells.d_nonneg).IsFlow (f + source) u p)
    (flow' : (grid.withDrag cells.d cells.d_nonneg).IsFlow (f + source') u' p')
    (bounded : ∀ c, |ρ c| ≤ θ * cells.ζ c)
    (responds : ∀ i, source i - source' i =
      spread cells.w (fun c => ρ c * read cells.w x c) i / cells.V / cells.μ) :
    cells.energy grid (u - u') ≤ θ ^ 2 * cells.dragEnergy x :=
  energy_le_of_response flow flow' bounded responds

/-- One exchange contracts by the fluid's share of the cells' resistance. -/
example {θ : ℝ} (step : cells.IsStep grid f uOld uNew p)
    (step' : cells.IsStep grid f uOld' uNew' p')
    (held : ∀ c, cells.ζ c ≤ θ * (cells.s c + cells.ζ c)) :
    cells.energy grid (uNew - uNew') ≤ θ ^ 2 * cells.dragEnergy (uOld - uOld') :=
  step.energy_sub_le step' held

/-- One exchange contracts in the energy of the solve. -/
example {θ α : ℝ} (step : cells.IsStep grid f uOld uNew p)
    (step' : cells.IsStep grid f uOld' uNew' p')
    (held : ∀ c, cells.ζ c ≤ θ * (cells.s c + cells.ζ c)) (α_nonneg : 0 ≤ α)
    (coercive : ∀ x, α * cells.dragEnergy x ≤ x ⬝ᵥ grid.A *ᵥ x) :
    (1 + α) * cells.energy grid (uNew - uNew') ≤ θ ^ 2 * cells.energy grid (uOld - uOld') :=
  step.contracts step' held α_nonneg coercive

/-- Repeated exchanges approach the coupled solution. -/
example {θ α : ℝ} {us : ℕ → φ → ℝ} {ps : ℕ → ι → ℝ} (coupled : cells.IsCoupled grid f u p)
    (steps : ∀ n, cells.IsStep grid f (us n) (us (n + 1)) (ps n))
    (held : ∀ c, cells.ζ c ≤ θ * (cells.s c + cells.ζ c)) (α_nonneg : 0 ≤ α)
    (coercive : ∀ x, α * cells.dragEnergy x ≤ x ⬝ᵥ grid.A *ᵥ x) (n : ℕ) :
    cells.energy grid (us n - u) ≤ (θ ^ 2 / (1 + α)) ^ n * cells.energy grid (us 0 - u) :=
  energy_sub_coupled_le coupled steps held α_nonneg coercive n

end Exchange

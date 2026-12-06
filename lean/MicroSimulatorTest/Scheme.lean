import MicroSimulator

/-!
# Schemes

The schemes of transport and flow, used from outside the library.
-/

open MicroSimulator Matrix

/-- A backward Euler step of any length keeps a concentration from going negative. -/
example {ι : Type*} [Fintype ι] (grid : TransportGrid ι) (Δt : ℝ) (c s c' : ι → ℝ)
    (step : grid.IsBackwardEuler Δt c s c') (Δt_nonneg : 0 ≤ Δt) (c_nonneg : ∀ i, 0 ≤ c i)
    (s_nonneg : ∀ i, 0 ≤ s i) (i : ι) : 0 ≤ c' i :=
  step.nonneg Δt_nonneg c_nonneg s_nonneg i

/-- With no loss and no source, transport leaves the total unchanged. -/
example {ι : Type*} [Fintype ι] (grid : TransportGrid ι) (c : ι → ℝ)
    (no_loss : ∀ i, grid.lam i = 0) : ∑ i, grid.rate c 0 i = 0 := by
  rw [grid.sum_rate]
  simp [no_loss]

/-- What two cells deposit through normalized weights is what the grid receives. -/
example (w : Fin 2 → Fin 3 → ℝ) (normalized : ∀ k, ∑ i, w k i = 1) (a : Fin 2 → ℝ) :
    ∑ i, spread w a i = a 0 + a 1 := by
  rw [sum_spread normalized, Fin.sum_univ_two]

/-- A wall a quarter of a spacing from a face's center has the weight `9/8`. -/
example : wallWeight (1 / 4) = 9 / 8 := by
  norm_num [wallWeight]

/-- A reservoir of volume `10` at concentration `2` whose ports took the amount `5`, with no feed
and no overflow, holds `15`. -/
example : 10 * reservoirUpdate 10 2 1 0 0 5 0 = 15 := by
  rw [reservoirUpdate_recirculating (by norm_num)]
  norm_num

/-- The flow system of a staggered grid has exactly one velocity for every forcing. -/
example {φ ι : Type*} [Fintype φ] [Fintype ι] (grid : StaggeredGrid φ ι) (f : φ → ℝ) :
    ∃! u, ∃ p, grid.IsFlow f u p :=
  StaggeredGrid.existsUnique_velocity f

/-- Ports are reciprocal: the conductance from port `k` to port `j` is that from `j` to `k`. -/
example {φ ι κ : Type*} [Fintype φ] [Fintype ι] (grid : StaggeredGrid φ ι) (b us : κ → φ → ℝ)
    (ps : κ → ι → ℝ) (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (j k : κ) :
    b j ⬝ᵥ us k = b k ⬝ᵥ us j :=
  StaggeredGrid.conductance_symm flows j k

/-- Two passes of refinement at one part in a thousand leave one part in a million. -/
example : (1e-3 : ℝ) ^ 2 = 1e-6 := by
  norm_num

/-- On four sites across a unit gap, the mean velocity exceeds the exact one by an eighth. -/
example : (∑ j ∈ Finset.range 4, discretePoiseuille 1 1 (1 / 4) 4 j) / (4 : ℕ) =
    1 / 12 * (1 + 1 / 8) := by
  rw [discretePoiseuille_mean (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Two equal columns conduct as either of them. -/
example : harmonicMean 3 3 = 3 := by
  norm_num [harmonicMean]

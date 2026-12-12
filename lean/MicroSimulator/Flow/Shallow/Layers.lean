module

public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_range_succ -/
public import Mathlib.Basic.Real.Basic /- ℝ -/
public import Mathlib.Tactic.FieldSimp /- field_simp -/
public import Mathlib.Tactic.Ring /- ring -/

/-!
# From columns to layers

Transport needs a velocity on every face of the grid, and the shallow solver gives one flux for each
face between columns. Each flux is spread over the depth, and the vertical flux through each layer
of a column is rebuilt upward from the closed floor, so that every layer balances. What then leaves
through the roof is what the layers gave out in total, and the roof is closed exactly when the
column's horizontal fluxes balance.
-/

@[expose] public section

namespace MicroSimulator

/-- **The vertical flux** through the top of the first `k` layers of a column, rebuilt upward
from a closed floor: the negative of what those layers give out horizontally, `-Σ_{m<k} d_m`. -/
def verticalFlux (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  -∑ m ∈ Finset.range k, d m

variable {d : ℕ → ℝ} {N : ℕ}

/-- The floor is closed. -/
theorem verticalFlux_zero : verticalFlux d 0 = 0 := by
  simp [verticalFlux]

/-- **Every layer balances.** What layer `k` gives out horizontally and through its top, less
what enters through its bottom, is zero. -/
theorem layer_balance (k : ℕ) : d k + verticalFlux d (k + 1) - verticalFlux d k = 0 := by
  unfold verticalFlux
  rw [Finset.sum_range_succ]
  ring

/-- **The roof is closed exactly when the column balances.** -/
theorem verticalFlux_eq_zero_iff : verticalFlux d N = 0 ↔ ∑ m ∈ Finset.range N, d m = 0 := by
  unfold verticalFlux
  exact neg_eq_zero

/-- **Spreading the residual closes the roof.** Taking from each of `N` layers its share of what
the column gives out in total leaves a column that balances. -/
theorem verticalFlux_spread (N_pos : 0 < N) :
    verticalFlux (fun m => d m - (∑ n ∈ Finset.range N, d n) / N) N = 0 := by
  have N_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N_pos.ne'
  rw [verticalFlux_eq_zero_iff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp
  ring

end MicroSimulator

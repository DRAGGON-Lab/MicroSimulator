module

public import MicroSimulator.Cells.Division /- Division, B -/

/-!
# Intracellular species

A cell carries dissolved species, each with a concentration `c`. The concentration stands for an
*amount* `c B`, where `B` is the cell's biomass, and it is the amount that the accounting of a
step conserves.

*Growth dilutes.* When a cell grows from biomass `B_old` to `B_new`, every concentration is
multiplied by `B_old / B_new`. The amount is unchanged, so dilution is part of a step and is
never written into a rate.

*Division shares.* Both daughters receive the parent's concentrations. Their biomasses sum to the
parent's, so the amount of every species is conserved through a division, for every division
fraction.
-/

@[expose] public section

namespace MicroSimulator

open Numerics

/-- **Dilution by growth.** The concentration of a species after its cell grows from biomass
`B_old` to `B_new`, `c · B_old / B_new`. -/
noncomputable def dilute (c B_old B_new : ℝ) : ℝ :=
  c * B_old / B_new

variable {c B_old B_new : ℝ}

/-- **Dilution keeps the amount.** -/
theorem dilute_mul (B_new_ne_zero : B_new ≠ 0) : dilute c B_old B_new * B_new = c * B_old := by
  unfold dilute
  field_simp

/-- A cell that does not grow is not diluted. -/
theorem dilute_self (B_ne_zero : B_old ≠ 0) : dilute c B_old B_old = c := by
  unfold dilute
  field_simp

/-- **Growth lowers a concentration** that nothing replenishes. -/
theorem dilute_le (c_nonneg : 0 ≤ c) (B_old_pos : 0 < B_old) (grown : B_old ≤ B_new) :
    dilute c B_old B_new ≤ c := by
  have B_new_pos : 0 < B_new := B_old_pos.trans_le grown
  unfold dilute
  rw [div_le_iff₀ B_new_pos]
  exact mul_le_mul_of_nonneg_left grown c_nonneg

/-- **Division keeps the amount.** Daughters with the parent's concentration hold between them
the parent's amount, for every division fraction. -/
theorem Division.amount_first_add_second {parent : Rod} (division : Division parent) (c : ℝ) :
    c * division.first.B + c * division.second.B = c * parent.B := by
  rw [← mul_add, division.B_first_add_B_second]

end MicroSimulator

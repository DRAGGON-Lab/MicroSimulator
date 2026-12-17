module

public import MicroSimulator.Cells.Division /- Division, B -/
public import MicroSimulator.Example /- Example -/
public import Mathlib.Data.Fin.VecNotation /- ![a, b, c] -/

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

/-- **Dilution by growth.** The concentration of a species after its cell grows from biomass
`B_old` to `B_new`, `c · B_old / B_new`. -/
def dilute {K : Type*} [Mul K] [Div K] (c B_old B_new : K) : K :=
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

/-- **Dilution by growth at constant radius.** Biomass is in proportion to `l + 2r`, so a rod that
lengthens from `l` to `l'` dilutes its species by `(l + 2r) / (l' + 2r)`. -/
theorem dilute_B {rod grown : Rod} (same_radius : grown.r = rod.r) :
    dilute c rod.B grown.B = dilute c (rod.l + 2 * rod.r) (grown.l + 2 * rod.r) := by
  have area_ne : Real.pi * rod.r ^ 2 ≠ 0 := (mul_pos Real.pi_pos (pow_pos rod.r_pos 2)).ne'
  unfold dilute Rod.B
  rw [same_radius, mul_left_comm, mul_div_mul_left _ _ area_ne]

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

/-- **The worked example of dilution**: cells that lengthen, one that does not, and one that
shortens. -/
def dilutionExamples : List Example :=
  let cells : List (ℚ × ℚ × ℚ) :=
    [(2, 1 / 2, 1 / 2), (3 / 2, 1 / 8, 1 / 4), (5 / 4, 0, 3 / 8), (3, -1 / 4, 1 / 2)]
  let diluted := cells.map fun (l, added, r) =>
    let before : Rounded := (l : Rounded) + 2 * r
    if added = 0 then 1 else dilute 1 before (before + added)
  [{ name := "cells that lengthen and shorten", shape := ⟨1, 1, 1⟩, h := ![1, 1, 1]
     inputs := [("lengths", .list (cells.map (·.1))), ("added", .list (cells.map (·.2.1))),
      ("radii", .list (cells.map (·.2.2)))]
     answers := [("dilution", .ofList diluted)] }]

end MicroSimulator

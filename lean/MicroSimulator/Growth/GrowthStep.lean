module

public import MicroSimulator.Cells.Division /- Division, B -/
public import MicroSimulator.Example /- Example -/
public import Mathlib.Analysis.SpecialFunctions.Log.Basic /- Real.exp, Real.log -/

/-!
# The growth step

A cell makes biomass in proportion to the biomass it has, `dB/dt = g B`. Its radius stays as it is,
and `B = πr²(R + 2r)` for the length at rest `R`, so the cell lengthens at the rate

  `dR/dt = g (R + 2r)`.

The caps grow as the cylinder does. A sphere, whose centerline has no length, therefore lengthens at
the rate `2 g r`, and a coccus is a cell that divides once its centerline has the length `2r` that
the two new caps take.

Over a time `T` at a constant rate the biomass is multiplied by `exp(g T)`. It doubles in the time
`log 2 / g`, whatever the shape of the cell, and a cell that then divides evenly leaves two
daughters of the length it had itself (`Division.first_l_of_doubled`).

One explicit step advances the length at rest as

  `R ← R + g (R + 2r) Δt`,

so `n` steps multiply the full length `R + 2r`, and with it the biomass, by `(1 + g Δt)ⁿ`. For a
rate that is not negative this lies between two exponentials,

  `exp(g n Δt / (1 + g Δt)) ≤ (1 + g Δt)ⁿ ≤ exp(g n Δt)`,

so the stepped cell never exceeds the exact one, and the two bounds meet as the step shortens: the
exponent of the lower one is the exact exponent over `1 + g Δt`.

This is the growth of a cell that bears no load. `YieldingLength` states the step under one.
-/

@[expose] public section

open Real

namespace MicroSimulator

section Definitions

variable {K : Type*} [Add K] [Mul K] [OfNat K 2]

/-- **The elongation rate**, `g (R + 2r)`, of a cell of length at rest `R` and radius `r` whose
biomass grows at the rate `g`. -/
def elongationRate (g r R : K) : K :=
  g * (R + 2 * r)

/-- **The growth step**, `R + g (R + 2r) Δt`. -/
def growthStep (g Δt r R : K) : K :=
  R + elongationRate g r R * Δt

end Definitions

variable {R g r Δt x : ℝ}

/-- **The elongation rate is that of biomass growing at the rate `g`**: `πr²` times it is `g B`. -/
theorem elongationRate_eq (rod : Rod) :
    π * rod.r ^ 2 * elongationRate g rod.r rod.l = g * rod.B := by
  unfold elongationRate Rod.B
  ring

/-- The step multiplies the full length by `1 + g Δt`. -/
theorem growthStep_add : growthStep g Δt r R + 2 * r = (R + 2 * r) * (1 + g * Δt) := by
  unfold growthStep elongationRate
  ring

/-- **`n` steps multiply the full length by `(1 + g Δt)ⁿ`.** -/
theorem iterate_growthStep_add (n : ℕ) :
    (growthStep g Δt r)^[n] R + 2 * r = (R + 2 * r) * (1 + g * Δt) ^ n := by
  induction n with
  | zero => simp
  | succ n step =>
    rw [Function.iterate_succ_apply', growthStep_add, step]
    ring

/-- **A cell that grows keeps a length**: the step never shortens the centerline when `g Δt ≥ 0`. -/
theorem le_growthStep (R_nonneg : 0 ≤ R) (r_nonneg : 0 ≤ r) (growing : 0 ≤ g * Δt) :
    R ≤ growthStep g Δt r R := by
  have grown : 0 ≤ (R + 2 * r) * (g * Δt) := by positivity
  unfold growthStep elongationRate
  linarith

/-- `exp(x / (1 + x)) ≤ 1 + x` for `x ≥ 0`. -/
theorem exp_div_le_one_add (x_nonneg : 0 ≤ x) : exp (x / (1 + x)) ≤ 1 + x := by
  have positive : 0 < 1 + x := by linarith
  have tangent := add_one_le_exp (-(x / (1 + x)))
  have complement : -(x / (1 + x)) + 1 = (1 + x)⁻¹ := by
    field_simp
    ring
  rw [complement, exp_neg] at tangent
  exact (inv_le_inv₀ positive (exp_pos _)).mp tangent

/-- **The stepped cell never exceeds the exact one**,
`(R + 2r) (1 + g Δt)ⁿ ≤ (R + 2r) exp(g n Δt)`. -/
theorem iterate_growthStep_add_le (L_nonneg : 0 ≤ R + 2 * r) (bounded : -1 ≤ g * Δt) (n : ℕ) :
    (growthStep g Δt r)^[n] R + 2 * r ≤ (R + 2 * r) * exp (g * (n * Δt)) := by
  rw [iterate_growthStep_add]
  apply mul_le_mul_of_nonneg_left _ L_nonneg
  have by_step : (1 + g * Δt) ^ n ≤ exp (g * Δt) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (g * Δt)]) n
  have collected : exp (g * Δt) ^ n = exp (g * (n * Δt)) := by
    rw [← exp_nat_mul]
    ring_nf
  rwa [collected] at by_step

/-- **The stepped cell from below**, for a rate that is not negative,
`(R + 2r) exp(g n Δt / (1 + g Δt)) ≤ (R + 2r) (1 + g Δt)ⁿ`. -/
theorem le_iterate_growthStep_add (L_nonneg : 0 ≤ R + 2 * r) (growing : 0 ≤ g * Δt) (n : ℕ) :
    (R + 2 * r) * exp (g * (n * Δt) / (1 + g * Δt)) ≤ (growthStep g Δt r)^[n] R + 2 * r := by
  rw [iterate_growthStep_add]
  apply mul_le_mul_of_nonneg_left _ L_nonneg
  have by_step : exp (g * Δt / (1 + g * Δt)) ^ n ≤ (1 + g * Δt) ^ n :=
    pow_le_pow_left₀ (exp_pos _).le (exp_div_le_one_add growing) n
  have collected : exp (g * Δt / (1 + g * Δt)) ^ n = exp (g * (n * Δt) / (1 + g * Δt)) := by
    rw [← exp_nat_mul]
    ring_nf
  rwa [collected] at by_step

/-- **Biomass doubles in the time `log 2 / g`**, whatever the shape of the cell. -/
theorem exp_doubling (g_ne_zero : g ≠ 0) : exp (g * (log 2 / g)) = 2 := by
  rw [mul_div_cancel₀ _ g_ne_zero, exp_log two_pos]

/-- **Growth and even division return a cell to its length.** A parent of twice the full length of a
cell `l` leaves daughters of the length `l`. -/
theorem Division.first_l_of_doubled {parent : Rod} (division : Division parent) {l : ℝ}
    (even : division.α = 1 / 2) (doubled : parent.L = 2 * (l + 2 * parent.r)) :
    division.first.l = l ∧ division.second.l = l := by
  have length : parent.l = 2 * l + 2 * parent.r := by
    unfold Rod.L at doubled
    linarith
  constructor
  · change division.α * (parent.l - 2 * parent.r) = l
    rw [even, length]
    ring
  · change (1 - division.α) * (parent.l - 2 * parent.r) = l
    rw [even, length]
    ring

/-- **The worked example of the growth step**: cells that grow at several rates, one that does not
grow, one that shrinks, one that is compressed and starts from its length at rest, and a sphere. -/
def growthExamples : List Example :=
  let cells : List (ℚ × ℚ × ℚ × ℚ) := [(2, 0, 1 / 2, 1 / 2), (3 / 2, 1 / 8, 3 / 4, 1 / 4),
    (5 / 4, 0, 0, 1 / 2), (3, 0, -1 / 4, 3 / 8), (0, 0, 2, 1 / 2)]
  let rounded : List (Rounded × Rounded × Rounded × Rounded) :=
    cells.map fun (l, C, g, r) => (l, C, g, r)
  [{ name := "cells at several rates", shape := ⟨1, 1, 1⟩, h := ![1, 1, 1]
     inputs := [("lengths", .list (cells.map (·.1))), ("compressions", .list (cells.map (·.2.1))),
      ("growth rates", .list (cells.map (·.2.2.1))), ("radii", .list (cells.map (·.2.2.2))),
      ("step", .number (3 / 8))]
     answers := [("lengths after", .ofList (rounded.map fun (l, C, g, r) =>
      growthStep g ((3 / 8 : ℚ) : Rounded) r (l + C)))] }]

end MicroSimulator

module

public import Mathlib.Analysis.SpecialFunctions.Exp /- Real.exp, 1 + x ≤ exp x -/

/-!
# The growth step

A cell that grows at the rate `g` lengthens as `dl/dt = g l`, and over a time `T` at a constant
rate its length is multiplied by `exp(g T)`. The kernel advances the length by one explicit step,

  `l ← l + g l Δt = l (1 + g Δt)`,

so `n` steps multiply it by `(1 + g Δt)ⁿ`. For a rate that is not negative this lies between two
exponentials,

  `exp(g n Δt / (1 + g Δt)) ≤ (1 + g Δt)ⁿ ≤ exp(g n Δt)`,

so the stepped length never exceeds the exact one, and the two bounds meet as the step shortens:
the exponent of the lower one is the exact exponent over `1 + g Δt`. A cell also keeps a positive
length under any step with `g Δt > -1`.

This is the step of a model without contact mechanics. With contact mechanics the length is
advanced inside the contact step, at a rate that the load on the cell lowers, and this module
describes it only for a cell that bears no load.

The engine computes the step in `advance_growth`, in `cpp/core/world_state.cpp`,
`cpp/cuda/kernels/growth.cu`, and `cpp/metal/kernels/growth.metal`.
-/

@[expose] public section

open Real

namespace MicroSimulator

variable {l g Δt x : ℝ}

/-- **The growth step**, `l + g l Δt`. -/
def growthStep (g Δt l : ℝ) : ℝ :=
  l + g * l * Δt

/-- The step multiplies the length by `1 + g Δt`. -/
theorem growthStep_eq : growthStep g Δt l = l * (1 + g * Δt) := by
  unfold growthStep
  ring

/-- **`n` steps multiply the length by `(1 + g Δt)ⁿ`.** -/
theorem iterate_growthStep (n : ℕ) : (growthStep g Δt)^[n] l = l * (1 + g * Δt) ^ n := by
  induction n with
  | zero => simp
  | succ n step =>
    rw [Function.iterate_succ_apply', step, growthStep_eq]
    ring

/-- **A step keeps a length positive** when `g Δt > -1`. -/
theorem growthStep_pos (l_pos : 0 < l) (bounded : -1 < g * Δt) : 0 < growthStep g Δt l := by
  rw [growthStep_eq]
  exact mul_pos l_pos (by linarith)

/-- `exp(x / (1 + x)) ≤ 1 + x` for `x ≥ 0`. -/
theorem exp_div_le_one_add (x_nonneg : 0 ≤ x) : exp (x / (1 + x)) ≤ 1 + x := by
  have positive : 0 < 1 + x := by linarith
  have tangent := add_one_le_exp (-(x / (1 + x)))
  have complement : -(x / (1 + x)) + 1 = (1 + x)⁻¹ := by
    field_simp
    ring
  rw [complement, exp_neg] at tangent
  exact (inv_le_inv₀ positive (exp_pos _)).mp tangent

/-- **The stepped length never exceeds the exact one**, `l (1 + g Δt)ⁿ ≤ l exp(g n Δt)`. -/
theorem iterate_growthStep_le (l_nonneg : 0 ≤ l) (bounded : -1 ≤ g * Δt) (n : ℕ) :
    (growthStep g Δt)^[n] l ≤ l * exp (g * (n * Δt)) := by
  rw [iterate_growthStep]
  apply mul_le_mul_of_nonneg_left _ l_nonneg
  have by_step : (1 + g * Δt) ^ n ≤ exp (g * Δt) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (g * Δt)]) n
  have collected : exp (g * Δt) ^ n = exp (g * (n * Δt)) := by
    rw [← exp_nat_mul]
    ring_nf
  rwa [collected] at by_step

/-- **The stepped length from below**, for a rate that is not negative,
`l exp(g n Δt / (1 + g Δt)) ≤ l (1 + g Δt)ⁿ`. -/
theorem le_iterate_growthStep (l_nonneg : 0 ≤ l) (growing : 0 ≤ g * Δt) (n : ℕ) :
    l * exp (g * (n * Δt) / (1 + g * Δt)) ≤ (growthStep g Δt)^[n] l := by
  rw [iterate_growthStep]
  apply mul_le_mul_of_nonneg_left _ l_nonneg
  have by_step : exp (g * Δt / (1 + g * Δt)) ^ n ≤ (1 + g * Δt) ^ n :=
    pow_le_pow_left₀ (exp_pos _).le (exp_div_le_one_add growing) n
  have collected : exp (g * Δt / (1 + g * Δt)) ^ n = exp (g * (n * Δt) / (1 + g * Δt)) := by
    rw [← exp_nat_mul]
    ring_nf
  rwa [collected] at by_step

end MicroSimulator

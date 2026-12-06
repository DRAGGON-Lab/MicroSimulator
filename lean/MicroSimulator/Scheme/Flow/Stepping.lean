module

public import Mathlib.Analysis.Normed.Module.Basic /- normed spaces -/
public import Mathlib.Data.Matrix.Mul /- Matrix.mulVec -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as an ordered field -/

/-!
# Steps in time and passes of refinement

Two iterations sit above the flow system of `StaggeredGrid`, and each has one fact that the
engine's claims about it rest on.

## Differences in time

A fluid with inertia is stepped with every term of the momentum balance implicit except the flux
of momentum. The first step from a state differences time backward over one step. Each later
step of the same length `Δt` differences over two,

  `du/dt ≈ (3/2 uⁿ - 2 uⁿ⁻¹ + 1/2 uⁿ⁻²) / Δt`,

and takes the flux of momentum from the two steps before, extrapolated to the new time,

  `2 uⁿ⁻¹ - uⁿ⁻²`.

The difference is exact for a velocity that is a quadratic in time, and the extrapolation for
one that is linear, which is what "second order in the step" means. The weight the difference
gives the new velocity, `3/2`, or `1` for the first step, is what multiplies the inertia added
to the momentum operator.

## Refinement

A backend holds its vectors in binary32, which cannot reach a tight tolerance on a large system
in one solve. So the solve is *refined*: the residual `b - A x` of the solution so far is
computed in binary64, the backend solves for the correction that residual asks for, loosely, and
the correction is added in binary64.

If each correction leaves at most the fraction `ρ` of the residual it was asked to remove, then
`n` passes leave at most `ρⁿ` of the first residual. With `ρ = 10⁻³`, two passes reach `10⁻⁶`.
The bound asks nothing of how the correction is found, only how well, so the tolerance a solve
reaches does not depend on the precision of the backend's vectors.

The solves inside a refined solve are preconditioned, and loosely. A preconditioner that can be
inverted changes how much work a solve takes and not what it converges to.

The engine steps the fluid and refines its solves in `cpp/core/flow_resolved_system.hpp` and
`cpp/cpu/cpu_flow.cpp`.
-/

@[expose] public section

namespace MicroSimulator

/-- **The backward difference over two steps**, `(3/2 uⁿ - 2 uⁿ⁻¹ + 1/2 uⁿ⁻²) / Δt`, from the
values `before` at two steps back, `last` at one, and `new` at the new time. -/
noncomputable def backwardDifference (Δt before last new : ℝ) : ℝ :=
  (3 / 2 * new - 2 * last + 1 / 2 * before) / Δt

/-- **The extrapolation to the new time**, `2 uⁿ⁻¹ - uⁿ⁻²`. -/
def extrapolation (before last : ℝ) : ℝ :=
  2 * last - before

variable {Δt t a b c : ℝ}

/-- **The difference is exact on quadratics in time.** For `u(t) = a + b t + c t²` it gives
`u'(t) = b + 2 c t`. -/
theorem backwardDifference_quadratic (Δt_ne_zero : Δt ≠ 0) :
    backwardDifference Δt (a + b * (t - 2 * Δt) + c * (t - 2 * Δt) ^ 2)
      (a + b * (t - Δt) + c * (t - Δt) ^ 2) (a + b * t + c * t ^ 2) = b + 2 * c * t := by
  unfold backwardDifference
  field_simp
  ring

/-- **The extrapolation is exact on linear functions of time.** -/
theorem extrapolation_linear :
    extrapolation (a + b * (t - 2 * Δt)) (a + b * (t - Δt)) = a + b * t := by
  unfold extrapolation
  ring

/-- **Refinement contracts the residual.** If each correction `c n` leaves at most the fraction
`ρ` of the residual `b - A (x n)` it was asked to remove, then `n` passes leave at most `ρⁿ` of
the first residual. -/
theorem refinement_residual_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ[ℝ] F) (rhs : F) (x corrections : ℕ → E)
    {ρ : ℝ} (ρ_nonneg : 0 ≤ ρ) (added : ∀ n, x (n + 1) = x n + corrections n)
    (accurate : ∀ n, ‖rhs - A (x n) - A (corrections n)‖ ≤ ρ * ‖rhs - A (x n)‖) (n : ℕ) :
    ‖rhs - A (x n)‖ ≤ ρ ^ n * ‖rhs - A (x 0)‖ := by
  induction n with
  | zero => simp
  | succ n bound =>
    have residual : rhs - A (x (n + 1)) = rhs - A (x n) - A (corrections n) := by
      rw [added n, map_add]
      abel
    rw [residual, pow_succ]
    calc ‖rhs - A (x n) - A (corrections n)‖
        ≤ ρ * ‖rhs - A (x n)‖ := accurate n
      _ ≤ ρ * (ρ ^ n * ‖rhs - A (x 0)‖) := mul_le_mul_of_nonneg_left bound ρ_nonneg
      _ = ρ ^ n * ρ * ‖rhs - A (x 0)‖ := by ring

/-- **A preconditioner changes the work and not the answer.** A solution of the system
multiplied through by an invertible preconditioner solves the system. -/
theorem eq_of_preconditioned {m n : Type*} [Fintype m] [Fintype n] {P : Matrix m m ℝ}
    {K : Matrix m n ℝ} {x : n → ℝ} {rhs : m → ℝ} (invertible : Function.Injective P.mulVec)
    (solved : P.mulVec (K.mulVec x) = P.mulVec rhs) : K.mulVec x = rhs :=
  invertible solved

end MicroSimulator

module

public import MicroSimulator.Flow.Kernels.Inertial.Step.Spec /- Flow.Kernels.inertialStepLength -/
public import MicroSimulator.Flow.Scheme.Inertial.InertialAdvance /- inertialAdvanceStep -/

/-!
# The step of the specification is the step of an inertial advance

`Flow.Kernels.inertialStepLength` specifies the length of a fluid step over any arithmetic, as the
engine computes it: a loop that halves the duration, at most `halvingFuel` times.
`InertialAdvance` states the same step over `ℝ` as `inertialAdvanceStep`, with the count of
halvings the least `k` with `T / 2ᵏ ≤ limit`, and proves what the step is relied on for.

This module joins the two. Over `ℝ` the loop that starts from `T / 2ʲ`, for `j` no more than the
count, ends on `T / 2ᵏ` once it has fuel for the halvings left, because every step before the
count exceeds the limit and the step at the count does not. So wherever the halving reaches the
limit within `halvingFuel` steps, which `IsInertialStepInput` states with the positivity the
engine validates, the specification is `inertialAdvanceStep`, and the theorems of
`InertialAdvance` hold of it:

* a step chosen from the greatest speed moves fluid at that speed at most `c h`;
* no step passes the end of the duration by more than one part in `10⁵` of what remains;
* a fluid without density takes the whole duration in one step.
-/

@[expose] public section

namespace MicroSimulator

open Numerics

namespace Flow.Kernels

open Flow.Kernels

/-- **The conditions of the step**: what the engine validates of the Courant number, the
spacing, and the duration, and that the halving reaches the limit within `halvingFuel` steps. -/
structure IsInertialStepInput (courant spacing speed duration : ℝ) : Prop where
  /-- the Courant number is positive -/
  courant_pos : 0 < courant
  /-- the spacing is positive -/
  spacing_pos : 0 < spacing
  /-- the duration is positive -/
  duration_pos : 0 < duration
  /-- `halvingFuel` halvings bring the duration within the limit -/
  reached : duration / 2 ^ halvingFuel ≤ inertialLimit courant spacing speed duration

variable {courant spacing speed duration limit : ℝ}

/-- The limit of the specification is the limit of `InertialAdvance`. -/
theorem inertialStepLimit_eq (courant spacing speed duration : ℝ) :
    inertialStepLimit courant spacing speed duration
      = inertialLimit courant spacing speed duration :=
  rfl

/-- **Within its fuel the loop ends on the step of `InertialAdvance`.** Started from
`T / 2ʲ`, for `j` at most the count of halvings, and with fuel for the halvings left, the loop
returns `T / 2ᵏ`. -/
theorem halveWithin_div_pow (limit_pos : 0 < limit) (fuel j : ℕ)
    (below : j ≤ inertialHalvings duration limit)
    (enough : inertialHalvings duration limit ≤ j + fuel) :
    halveWithin limit fuel (duration / 2 ^ j) = inertialStep duration limit := by
  induction fuel generalizing j with
  | zero =>
    have at_count : j = inertialHalvings duration limit := by omega
    rw [halveWithin, at_count, inertialStep]
  | succ fuel halving =>
    rcases below.lt_or_eq with before | at_count
    · have exceeds : ¬ duration / 2 ^ j ≤ limit :=
        Nat.notMem_of_lt_sInf (s := {k : ℕ | duration / 2 ^ k ≤ limit}) before
      have halved : duration / 2 ^ j * (1 / 2) = duration / 2 ^ (j + 1) := by
        rw [pow_succ]
        field_simp
      rw [halveWithin, ite_eq_left (not_le.mp exceeds), halved]
      exact halving (j + 1) (by omega) (by omega)
    · have within : duration / 2 ^ j ≤ limit := by
        rw [at_count]
        exact inertialStep_le_limit duration limit_pos
      rw [halveWithin, ite_eq_right (not_lt.mpr within), at_count, inertialStep]

/-- **The halving of the specification is the step of `InertialAdvance`**, where `halvingFuel`
halvings bring the duration within a positive limit. -/
theorem halveWithin_eq_inertialStep (limit_pos : 0 < limit)
    (reached : duration / 2 ^ halvingFuel ≤ limit) :
    halveWithin limit halvingFuel duration = inertialStep duration limit := by
  have enough : inertialHalvings duration limit ≤ halvingFuel := Nat.sInf_le reached
  have started := halveWithin_div_pow (duration := duration) limit_pos halvingFuel 0
    (Nat.zero_le _) (by omega)
  rwa [pow_zero, div_one] at started

variable {density stated remaining : ℝ}

/-- **The specification is the step of an inertial advance.** Over `ℝ`, for inputs that meet
the conditions, the step the engine is tested against is `inertialAdvanceStep`. -/
theorem inertialStepLength_eq (valid : IsInertialStepInput courant spacing speed duration) :
    inertialStepLength density stated courant spacing speed duration remaining
      = inertialAdvanceStep density stated courant spacing speed duration remaining := by
  have limit_pos := inertialLimit_pos (speed := speed) valid.courant_pos valid.spacing_pos
    valid.duration_pos
  have halving := halveWithin_eq_inertialStep limit_pos valid.reached
  unfold inertialStepLength inertialAdvanceStep inertialUncutStep
  rw [inertialStepLimit_eq, halving]

/-- **The bound holds of the specification.** With no step stated, the step a fluid with
density takes moves fluid at the greatest speed by at most the Courant number of spacings. -/
theorem speed_mul_inertialStepLength_le
    (valid : IsInertialStepInput courant spacing speed duration) (has_density : 0 < density)
    (not_stated : stated ≤ 0) (speed_nonneg : 0 ≤ speed) (remaining_nonneg : 0 ≤ remaining) :
    speed * inertialStepLength density stated courant spacing speed duration remaining
      ≤ courant * spacing := by
  rw [inertialStepLength_eq valid]
  exact speed_mul_inertialAdvanceStep_le has_density not_stated valid.courant_pos
    valid.spacing_pos speed_nonneg remaining_nonneg

/-- **No step of the specification overshoots by more than rounding.** -/
theorem inertialStepLength_le_remaining
    (valid : IsInertialStepInput courant spacing speed duration) (has_density : 0 < density)
    (remaining_nonneg : 0 ≤ remaining) :
    inertialStepLength density stated courant spacing speed duration remaining
      ≤ remaining * (1 + 1 / 100000) := by
  rw [inertialStepLength_eq valid]
  exact inertialAdvanceStep_le_remaining has_density remaining_nonneg

/-- **A fluid without density takes the whole duration in one step**, with no condition on the
inputs. -/
theorem inertialStepLength_of_density_eq_zero
    (stated courant spacing speed duration remaining : ℝ) :
    inertialStepLength 0 stated courant spacing speed duration remaining = duration := by
  simp [inertialStepLength]

end Flow.Kernels

end MicroSimulator

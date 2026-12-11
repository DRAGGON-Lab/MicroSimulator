import MicroSimulator.Flow.Scheme.Inertial.InertialAdvance

/-!
# Use of the step of a flow with inertia

Each statement about the length of a step, the steady test, and a fluid without density.
-/

open MicroSimulator Numerics

example (duration limit : ℝ) :
    2 ^ inertialHalvings duration limit * inertialStep duration limit = duration :=
  two_pow_mul_inertialStep duration limit

example (duration limit : ℝ) :
    ∑ _i ∈ Finset.range (2 ^ inertialHalvings duration limit), inertialStep duration limit
      = duration :=
  sum_inertialStep duration limit

example (duration : ℝ) {limit : ℝ} (limit_pos : 0 < limit) :
    inertialStep duration limit ≤ limit :=
  inertialStep_le_limit duration limit_pos

example {duration limit : ℝ} (halved : 0 < inertialHalvings duration limit) :
    limit < 2 * inertialStep duration limit :=
  limit_lt_two_mul_inertialStep halved

example {courant spacing speed : ℝ} (courant_pos : 0 < courant) (spacing_pos : 0 < spacing)
    (speed_nonneg : 0 ≤ speed) (duration : ℝ) :
    speed * inertialStep duration (inertialLimit courant spacing speed duration)
      ≤ courant * spacing :=
  speed_mul_inertialStep_le courant_pos spacing_pos speed_nonneg duration

example {duration courant spacing speed : ℝ} (moving : 0 < speed)
    (halved : 0 < inertialHalvings duration (inertialLimit courant spacing speed duration)) :
    courant * spacing
      < speed * (2 * inertialStep duration (inertialLimit courant spacing speed duration)) :=
  courant_mul_spacing_lt moving halved

example (courant spacing duration : ℝ) :
    inertialHalvings duration (inertialLimit courant spacing 0 duration) = 0 :=
  inertialHalvings_at_rest courant spacing duration

example (courant spacing duration : ℝ) :
    inertialStep duration (inertialLimit courant spacing 0 duration) = duration :=
  inertialStep_at_rest courant spacing duration

example {density stated courant spacing speed duration remaining : ℝ} (has_density : 0 < density)
    (not_stated : stated ≤ 0) (courant_pos : 0 < courant) (spacing_pos : 0 < spacing)
    (speed_nonneg : 0 ≤ speed) (remaining_nonneg : 0 ≤ remaining) :
    speed * inertialAdvanceStep density stated courant spacing speed duration remaining
      ≤ courant * spacing :=
  speed_mul_inertialAdvanceStep_le has_density not_stated courant_pos spacing_pos speed_nonneg
    remaining_nonneg

example {density stated courant spacing speed duration remaining : ℝ} (has_density : 0 < density)
    (remaining_nonneg : 0 ≤ remaining) :
    inertialAdvanceStep density stated courant spacing speed duration remaining
      ≤ remaining * (1 + 1 / 100000) :=
  inertialAdvanceStep_le_remaining has_density remaining_nonneg

example {ι : Type*} [Fintype ι] {τ Δt : ℝ} {old new : ι → ℝ}
    (steady : IsInertialSteady τ Δt old new) (moving : 0 < ∑ i, new i ^ 2) :
    √(∑ i, (new i - old i) ^ 2) ≤ τ * Δt * √(∑ i, new i ^ 2) :=
  sqrt_sum_sub_sq_le_of_isInertialSteady steady moving

example {ι : Type*} [Fintype ι] {τ Δt : ℝ} (tolerance_pos : 0 < τ) (step_nonneg : 0 ≤ Δt)
    (old : ι → ℝ) : IsInertialSteady τ Δt old (fun _ => 0) :=
  isInertialSteady_zero tolerance_pos step_nonneg old

example {step change ε modelStep : ℝ} (modelStep_pos : 0 < modelStep) (step_pos : 0 < step) :
    change ≤ 100 * ε / modelStep * step ↔ change * (modelStep / step) ≤ 100 * ε :=
  le_modelTolerance_mul_iff modelStep_pos step_pos

example (stated courant spacing speed duration remaining : ℝ) :
    inertialAdvanceStep 0 stated courant spacing speed duration remaining = duration :=
  inertialAdvanceStep_of_density_eq_zero stated courant spacing speed duration remaining

example (viscosity step : ℝ) (secondOrder : Bool) :
    inertialWeight 0 viscosity step secondOrder = 0 :=
  inertialWeight_of_density_eq_zero viscosity step secondOrder

example (viscosity step : ℝ) (secondOrder : Bool) (before moving previousCarried carried : ℝ) :
    inertialInherited 0 viscosity step secondOrder before moving previousCarried carried = 0 :=
  inertialInherited_of_density_eq_zero viscosity step secondOrder before moving previousCarried
    carried

example {density viscosity step : ℝ} (has_density : 0 < density)
    (viscosity_ne_zero : viscosity ≠ 0) (step_ne_zero : step ≠ 0)
    (before moving previousCarried carried new : ℝ) :
    inertialWeight density viscosity step true * new
        - inertialInherited density viscosity step true before moving previousCarried carried
      = density / viscosity
        * (backwardDifference step before moving new + extrapolation previousCarried carried) :=
  inertialWeight_mul_sub_inherited_second has_density viscosity_ne_zero step_ne_zero before moving
    previousCarried carried new

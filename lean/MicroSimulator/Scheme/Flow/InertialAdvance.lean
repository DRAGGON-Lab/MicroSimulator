module

public import MicroSimulator.Scheme.Flow.Stepping /- backwardDifference, extrapolation -/
public import Mathlib.Algebra.BigOperators.Field /- sums over the faces and over the steps -/
public import Mathlib.Analysis.Real.Sqrt /- √ -/
public import Mathlib.Order.Lattice.Nat /- the least natural number of a set -/

/-!
# The length of a step of a flow with inertia

A fluid that has a density is advanced over a duration `T` in steps. This module states how the
advance chooses the length of each step, when it stops early, and what it does for a fluid
without density, as the engine codes them, and proves what each rule is relied on for.

## The step

Before every step the advance reads the greatest speed `s` among the face velocities it holds,
and from it a *limit* on the step,

  `limit = c h / s`,   or `T` where the fluid is at rest,

for the smallest grid spacing `h` and the Courant number `c`, a parameter whose default is one
half. It then starts from the whole duration and halves it until it is within the limit. The
count of halvings is the least `k` with `T / 2ᵏ ≤ limit`, and the step is

  `Δt = T / 2ᵏ`.

Over `ℝ` such a `k` exists whenever the limit is positive, and the count has no cap. Three facts
follow.

* `2ᵏ` steps of that length cover the duration exactly.
* A step moves fluid at the greatest speed by at most `c h`: `s Δt ≤ c h`.
* The step is the largest of its kind: where `k > 0` the step twice as long exceeds the limit,
  so `c h < s (2 Δt)`. A fluid at rest takes `k = 0` and one step of the whole duration.

The count is taken anew before each step, from the velocity of that time, so the steps of one
advance are equal only while the count stays the same. What is proved of a step holds of each
one: the bound is on the speed the step starts from, and says nothing of the speed it ends with.
The speed is that of the volume a face carries per unit area of a whole face, which beside a wall
between sites differs from the velocity at the face's center.

A caller may state the step instead, and the advance then takes the stated length with no bound
on what it moves. Either way a step that would pass the end of the duration by more than one part
in `10⁵` is cut to what remains, so no step overshoots by more than rounding, and the cut only
shortens a step, which keeps the bound. The advance ends once what remains is at most `10⁻⁶` of
the duration, and fails if it has taken its limit of steps before then.

## The steady test

After each step the advance measures the *change* of the velocity over the faces,

  `change = √(Σ (uⁿ - uⁿ⁻¹)² / Σ (uⁿ)²)`,   or zero where `uⁿ` is zero on every face,

and, given a positive tolerance `τ`, stops with the flow counted as steady once

  `change ≤ τ Δt`.

A velocity that passes and is not zero has changed by at most `τ Δt` times its own Euclidean
norm, the norm of the new velocity. A new velocity that is zero on every face passes whatever it
was before, so for it the test bounds nothing: a flow brought to rest in one step counts as
steady. A model sets `τ = 100 ε / Δt_model` for the tolerance `ε` of its solves and its own step
`Δt_model`, which makes the test `change · (Δt_model / Δt) ≤ 100 ε`: the change of a fluid step,
scaled to a whole model step, is at most a hundred times the tolerance.

## Zero density

A fluid without density takes one step of the whole duration, uncut. The inertia its step adds
to the momentum operator is zero and so is what the step inherits, so the system solved is the
Stokes system of the ports, and the advance stops after it with the flow counted as steady. This
is the discrete counterpart of `NavierStokesFlow.stokes_of_density_zero` in `Inertial`, which
says the same of the equations.

For a fluid with density the inertia is `ρ / (μ Δt)` times the weight of the time difference,
`3/2` over two steps and `1` over one, and what the step inherits is the rest of that difference
and the momentum flux. Together they are the difference and the extrapolation of `Stepping`.

Over `ℝ` the conversions between binary32 and binary64 have no counterpart: the engine rounds
the change to binary32 before it compares it.

The engine computes these in `advance_inertial_port_flow`, in
`cpp/core/flow_resolved_system.hpp`, which the three backends call from `cpp/cpu/cpu_flow.cpp`,
`cpp/cuda/cuda_flow.cu`, and `cpp/metal/metal_flow.mm`.
-/

@[expose] public section

namespace MicroSimulator

/-- **The limit on a step**: `c h / s` for the Courant number `c`, the spacing `h` and the
greatest speed `s`, or the whole duration for a fluid at rest. -/
noncomputable def inertialLimit (courant spacing speed duration : ℝ) : ℝ :=
  if 0 < speed then courant * spacing / speed else duration

/-- **The count of halvings**: the least `k` with `T / 2ᵏ ≤ limit`, which is where the loop that
halves the duration stops. -/
noncomputable def inertialHalvings (duration limit : ℝ) : ℕ :=
  sInf {k : ℕ | duration / 2 ^ k ≤ limit}

/-- **The step within a limit**, `T / 2ᵏ` for the count of halvings `k`. -/
noncomputable def inertialStep (duration limit : ℝ) : ℝ :=
  duration / 2 ^ inertialHalvings duration limit

/-- **The step before it is cut**: the stated one where one is stated, and otherwise the step
within the limit of the greatest speed. -/
noncomputable def inertialUncutStep (stated courant spacing speed duration : ℝ) : ℝ :=
  if 0 < stated then stated
  else inertialStep duration (inertialLimit courant spacing speed duration)

/-- **The step the advance takes**, computed by `advance_inertial_port_flow` in
`cpp/core/flow_resolved_system.hpp`, which `cpp/cpu/cpu_flow.cpp`, `cpp/cuda/cuda_flow.cu`, and
`cpp/metal/metal_flow.mm` call. A fluid with density takes the uncut step, or what remains of
the duration where the uncut step passes it by more than one part in `10⁵`. A fluid without
density takes the whole duration. -/
noncomputable def inertialAdvanceStep
    (density stated courant spacing speed duration remaining : ℝ) : ℝ :=
  if 0 < density then
    if remaining * (1 + 1 / 100000) < inertialUncutStep stated courant spacing speed duration then
      remaining
    else inertialUncutStep stated courant spacing speed duration
  else duration

/-- **The inertia of a step**, `ρ / (μ Δt)`. -/
noncomputable def inertialRate (density viscosity step : ℝ) : ℝ :=
  density / (viscosity * step)

/-- **The inertia a step adds to the momentum operator**, computed by
`advance_inertial_port_flow` in `cpp/core/flow_resolved_system.hpp`, which
`cpp/cpu/cpu_flow.cpp`, `cpp/cuda/cuda_flow.cu`, and `cpp/metal/metal_flow.mm` call: the
inertia of the step times the weight of its time difference, and zero without density. -/
noncomputable def inertialWeight (density viscosity step : ℝ) (secondOrder : Bool) : ℝ :=
  if 0 < density then (if secondOrder then 3 / 2 else 1) * inertialRate density viscosity step
  else 0

/-- **What a step inherits at a face**, computed by `advance_inertial_port_flow` in
`cpp/core/flow_resolved_system.hpp`, which `cpp/cpu/cpu_flow.cpp`, `cpp/cuda/cuda_flow.cu`, and
`cpp/metal/metal_flow.mm` call, from the velocity `moving` before the step and `before` a step
earlier, and the momentum flux `carried` and `previousCarried` of each. -/
noncomputable def inertialInherited (density viscosity step : ℝ) (secondOrder : Bool)
    (before moving previousCarried carried : ℝ) : ℝ :=
  if 0 < density then
    if secondOrder then
      inertialRate density viscosity step * (2 * moving - 1 / 2 * before)
        - density / viscosity * (2 * carried - previousCarried)
    else inertialRate density viscosity step * moving - density / viscosity * carried
  else 0

/-- **The change of the velocity over a step**, `√(Σ (uⁿ - uⁿ⁻¹)² / Σ (uⁿ)²)` over the faces, or
zero where the new velocity is zero on every face. It is computed by
`advance_inertial_port_flow` in `cpp/core/flow_resolved_system.hpp`, which
`cpp/cpu/cpu_flow.cpp`, `cpp/cuda/cuda_flow.cu`, and `cpp/metal/metal_flow.mm` call. -/
noncomputable def inertialChange {ι : Type*} [Fintype ι] (old new : ι → ℝ) : ℝ :=
  if 0 < ∑ i, new i ^ 2 then √((∑ i, (new i - old i) ^ 2) / ∑ i, new i ^ 2) else 0

/-- **The steady test**: a tolerance is stated, and the change over the step is at most the
tolerance times the step. -/
structure IsInertialSteady {ι : Type*} [Fintype ι] (τ Δt : ℝ) (old new : ι → ℝ) : Prop where
  /-- a tolerance is stated -/
  tolerance_pos : 0 < τ
  /-- the change is within the tolerance times the step -/
  change_le : inertialChange old new ≤ τ * Δt

variable {duration limit courant spacing speed stated density remaining viscosity step : ℝ}

private theorem exists_halving (duration : ℝ) (limit_pos : 0 < limit) :
    ∃ k : ℕ, duration / 2 ^ k ≤ limit := by
  obtain ⟨k, bound⟩ := pow_unbounded_of_one_lt (duration / limit) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ limit_pos] at bound
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The limit of a moving fluid is positive, which is what makes the halving stop. -/
theorem inertialLimit_pos (courant_pos : 0 < courant) (spacing_pos : 0 < spacing)
    (duration_pos : 0 < duration) : 0 < inertialLimit courant spacing speed duration := by
  unfold inertialLimit
  split_ifs with moving
  · positivity
  · exact duration_pos

/-- **The steps tile the duration.** `2ᵏ` times the step is the duration, with nothing left
over, so an advance at a constant count of halvings ends on the duration exactly. -/
theorem two_pow_mul_inertialStep (duration limit : ℝ) :
    2 ^ inertialHalvings duration limit * inertialStep duration limit = duration := by
  unfold inertialStep
  field_simp

/-- **The steps tile the duration**, as a sum: `2ᵏ` steps of the chosen length add up to the
duration. It holds for one choice of the count. The engine chooses the count again before every
step, and the fluid's time reaches the caller's through the cut of the last step. -/
theorem sum_inertialStep (duration limit : ℝ) :
    ∑ _i ∈ Finset.range (2 ^ inertialHalvings duration limit), inertialStep duration limit
      = duration := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact two_pow_mul_inertialStep duration limit

/-- **The step is within its limit**, for a positive limit. Every bound on what a step moves
comes from this. -/
theorem inertialStep_le_limit (duration : ℝ) (limit_pos : 0 < limit) :
    inertialStep duration limit ≤ limit :=
  Nat.sInf_mem (s := {k : ℕ | duration / 2 ^ k ≤ limit}) (exists_halving duration limit_pos)

/-- A step of a positive duration is positive, so the advance always moves forward in time. -/
theorem inertialStep_pos (duration_pos : 0 < duration) (limit : ℝ) :
    0 < inertialStep duration limit := by
  unfold inertialStep
  positivity

/-- **A duration within the limit is not halved.** It is how a slow fluid takes its whole
duration in one step. -/
theorem inertialHalvings_eq_zero (within : duration ≤ limit) :
    inertialHalvings duration limit = 0 := by
  have zero_stops : (0 : ℕ) ∈ {k : ℕ | duration / 2 ^ k ≤ limit} := by simpa using within
  exact Nat.sInf_eq_zero.mpr (Or.inl zero_stops)

/-- A duration within the limit is the step. -/
theorem inertialStep_eq_duration (within : duration ≤ limit) :
    inertialStep duration limit = duration := by
  simp [inertialStep, inertialHalvings_eq_zero within]

/-- **The step is the largest of its kind.** Where the duration is halved at all, the step twice
as long exceeds the limit, so no fewer halvings would do. -/
theorem limit_lt_two_mul_inertialStep (halved : 0 < inertialHalvings duration limit) :
    limit < 2 * inertialStep duration limit := by
  obtain ⟨m, count⟩ := Nat.exists_eq_succ_of_ne_zero halved.ne'
  have one_fewer : m ∉ {k : ℕ | duration / 2 ^ k ≤ limit} :=
    Nat.notMem_of_lt_sInf (by change m < inertialHalvings duration limit; omega)
  have twice : 2 * inertialStep duration limit = duration / 2 ^ m := by
    rw [inertialStep, count, pow_succ]
    field_simp
  rw [twice]
  exact not_le.mp one_fewer

/-- **The rule's bound holds.** A step chosen from the greatest speed moves fluid at that speed
by at most the Courant number of spacings, half a spacing at the default. It bounds how far the
momentum flux, taken explicitly, carries anything in a step. -/
theorem speed_mul_inertialStep_le (courant_pos : 0 < courant) (spacing_pos : 0 < spacing)
    (speed_nonneg : 0 ≤ speed) (duration : ℝ) :
    speed * inertialStep duration (inertialLimit courant spacing speed duration)
      ≤ courant * spacing := by
  rcases speed_nonneg.eq_or_lt with at_rest | moving
  · rw [← at_rest, zero_mul]
    positivity
  · have limit_eq : inertialLimit courant spacing speed duration = courant * spacing / speed :=
      ite_eq_left moving
    have within := inertialStep_le_limit duration (limit := courant * spacing / speed)
      (by positivity)
    rw [limit_eq]
    rw [le_div_iff₀ moving] at within
    linarith

/-- **The step twice as long breaks the bound.** Where the duration is halved at all, a step of
twice the length moves the fastest fluid further than the rule allows, so the chosen step is the
largest that divides the duration by a power of two and keeps the bound. -/
theorem courant_mul_spacing_lt (moving : 0 < speed)
    (halved : 0 < inertialHalvings duration (inertialLimit courant spacing speed duration)) :
    courant * spacing
      < speed * (2 * inertialStep duration (inertialLimit courant spacing speed duration)) := by
  have exceeds := limit_lt_two_mul_inertialStep halved
  have limit_eq : inertialLimit courant spacing speed duration = courant * spacing / speed :=
    ite_eq_left moving
  rw [limit_eq] at exceeds ⊢
  rw [div_lt_iff₀ moving] at exceeds
  linarith

/-- **A fluid at rest is not halved.** -/
theorem inertialHalvings_at_rest (courant spacing duration : ℝ) :
    inertialHalvings duration (inertialLimit courant spacing 0 duration) = 0 :=
  inertialHalvings_eq_zero (by simp [inertialLimit])

/-- **A fluid at rest takes the whole duration in one step**, so a flow that starts from rest is
not held to a step it has no speed to justify. -/
theorem inertialStep_at_rest (courant spacing duration : ℝ) :
    inertialStep duration (inertialLimit courant spacing 0 duration) = duration :=
  inertialStep_eq_duration (by simp [inertialLimit])

/-- **A fluid without density takes the whole duration in one step.** -/
theorem inertialAdvanceStep_of_density_eq_zero
    (stated courant spacing speed duration remaining : ℝ) :
    inertialAdvanceStep 0 stated courant spacing speed duration remaining = duration := by
  simp [inertialAdvanceStep]

/-- **The cut only shortens a step**, so a bound on the uncut step holds of the step taken. -/
theorem inertialAdvanceStep_le_uncut (has_density : 0 < density)
    (remaining_nonneg : 0 ≤ remaining) :
    inertialAdvanceStep density stated courant spacing speed duration remaining
      ≤ inertialUncutStep stated courant spacing speed duration := by
  rw [inertialAdvanceStep, ite_eq_left has_density]
  split_ifs with overshoots
  · linarith
  · exact le_rfl

/-- **No step overshoots by more than rounding.** A step of a fluid with density ends at most
one part in `10⁵` of what remains past the end of the duration. -/
theorem inertialAdvanceStep_le_remaining (has_density : 0 < density)
    (remaining_nonneg : 0 ≤ remaining) :
    inertialAdvanceStep density stated courant spacing speed duration remaining
      ≤ remaining * (1 + 1 / 100000) := by
  rw [inertialAdvanceStep, ite_eq_left has_density]
  split_ifs with overshoots
  · linarith
  · exact not_lt.mp overshoots

/-- **The bound holds of the step taken.** With no step stated, the step a fluid with density
takes, cut or not, moves fluid at the greatest speed by at most the Courant number of
spacings. -/
theorem speed_mul_inertialAdvanceStep_le (has_density : 0 < density) (not_stated : stated ≤ 0)
    (courant_pos : 0 < courant) (spacing_pos : 0 < spacing) (speed_nonneg : 0 ≤ speed)
    (remaining_nonneg : 0 ≤ remaining) :
    speed * inertialAdvanceStep density stated courant spacing speed duration remaining
      ≤ courant * spacing := by
  have uncut : inertialUncutStep stated courant spacing speed duration
      = inertialStep duration (inertialLimit courant spacing speed duration) :=
    ite_eq_right (not_lt.mpr not_stated)
  have shorter := inertialAdvanceStep_le_uncut (stated := stated) (courant := courant)
    (spacing := spacing) (speed := speed) (duration := duration) has_density remaining_nonneg
  rw [uncut] at shorter
  exact (mul_le_mul_of_nonneg_left shorter speed_nonneg).trans
    (speed_mul_inertialStep_le courant_pos spacing_pos speed_nonneg duration)

/-- **A fluid without density has no inertia in its step**: the momentum operator of the step is
that of Stokes flow. -/
theorem inertialWeight_of_density_eq_zero (viscosity step : ℝ) (secondOrder : Bool) :
    inertialWeight 0 viscosity step secondOrder = 0 := by
  simp [inertialWeight]

/-- **A fluid without density inherits nothing**: the right-hand side of its step is that of
Stokes flow, so the step does not depend on the velocity before it. -/
theorem inertialInherited_of_density_eq_zero (viscosity step : ℝ) (secondOrder : Bool)
    (before moving previousCarried carried : ℝ) :
    inertialInherited 0 viscosity step secondOrder before moving previousCarried carried = 0 := by
  simp [inertialInherited]

/-- **A first step differences time backward over one step.** The inertia on the new velocity
less what the step inherits is `ρ/μ` times the difference over one step plus the momentum flux
before it, which identifies the step as backward Euler with an explicit flux. -/
theorem inertialWeight_mul_sub_inherited_first (has_density : 0 < density)
    (viscosity_ne_zero : viscosity ≠ 0) (step_ne_zero : step ≠ 0)
    (before moving previousCarried carried new : ℝ) :
    inertialWeight density viscosity step false * new
        - inertialInherited density viscosity step false before moving previousCarried carried
      = density / viscosity * ((new - moving) / step + carried) := by
  simp only [inertialWeight, inertialInherited, inertialRate, ite_eq_left has_density]
  simp only [Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- **A later step differences time over two steps.** The inertia on the new velocity less what
the step inherits is `ρ/μ` times the backward difference over two steps plus the momentum flux
extrapolated to the new time, which is the second-order scheme of `Stepping`. -/
theorem inertialWeight_mul_sub_inherited_second (has_density : 0 < density)
    (viscosity_ne_zero : viscosity ≠ 0) (step_ne_zero : step ≠ 0)
    (before moving previousCarried carried new : ℝ) :
    inertialWeight density viscosity step true * new
        - inertialInherited density viscosity step true before moving previousCarried carried
      = density / viscosity
        * (backwardDifference step before moving new + extrapolation previousCarried carried) := by
  simp only [inertialWeight, inertialInherited, inertialRate, ite_eq_left has_density, ite_true,
    backwardDifference, extrapolation]
  field_simp
  ring

section Steady

variable {ι : Type*} [Fintype ι] {τ Δt : ℝ} {old new : ι → ℝ}

/-- **A velocity that passes the steady test has changed little.** Where the new velocity is not
zero, the Euclidean norm of its change over the step is at most `τ Δt` times its own norm. It
is what the flow counted as steady is known to satisfy. -/
theorem sqrt_sum_sub_sq_le_of_isInertialSteady (steady : IsInertialSteady τ Δt old new)
    (moving : 0 < ∑ i, new i ^ 2) :
    √(∑ i, (new i - old i) ^ 2) ≤ τ * Δt * √(∑ i, new i ^ 2) := by
  have change_le := steady.change_le
  have moved_nonneg : 0 ≤ ∑ i, (new i - old i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [inertialChange, ite_eq_left moving, Real.sqrt_div moved_nonneg] at change_le
  exact (div_le_iff₀ (Real.sqrt_pos.mpr moving)).mp change_le

/-- **A velocity that is zero on every face passes the steady test**, whatever it was before the
step. For it the test bounds no change, so the bound above needs its hypothesis that the new
velocity is not zero. -/
theorem isInertialSteady_zero (tolerance_pos : 0 < τ) (step_nonneg : 0 ≤ Δt) (old : ι → ℝ) :
    IsInertialSteady τ Δt old (fun _ => 0) where
  tolerance_pos := tolerance_pos
  change_le := by
    have change_zero : inertialChange old (fun _ => 0) = 0 := by simp [inertialChange]
    rw [change_zero]
    positivity

end Steady

/-- **A model's steady test, scaled to its own step.** With the tolerance `100 ε / Δt_model`
that a model states, the test on a fluid step `Δt` is that the change, scaled from the fluid
step to the model step, is at most a hundred times the tolerance `ε` of the solves. -/
theorem le_modelTolerance_mul_iff {change ε modelStep : ℝ} (modelStep_pos : 0 < modelStep)
    (step_pos : 0 < step) :
    change ≤ 100 * ε / modelStep * step ↔ change * (modelStep / step) ≤ 100 * ε := by
  have scaled : 100 * ε / modelStep * step = 100 * ε / (modelStep / step) := by
    field_simp
  rw [scaled, le_div_iff₀ (by positivity)]

end MicroSimulator

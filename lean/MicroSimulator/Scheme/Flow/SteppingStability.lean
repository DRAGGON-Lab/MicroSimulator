module

public import MicroSimulator.Scheme.Flow.Stepping /- backwardDifference, extrapolation -/
public import MicroSimulator.Scheme.Flow.WeightedContinuity /- IsWeightedFlow, withInertia -/
public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/
public import Mathlib.Analysis.Real.Sqrt /- √ -/

/-!
# Steps in time stay bounded

`Stepping` proves that the difference a fluid step takes in time is exact on quadratics. This
module proves that the velocities the steps produce stay bounded, for the part of a step that is
linear in the velocity: viscosity, drag, walls, pressure, and the constraint of no divergence,
without the flux of momentum.

## What a step solves

A fluid step of length `Δt` is one solve of the block system of `StaggeredGrid`. With
`rate = ρ / (μ Δt)`, the step adds the *inertia* `3/2 rate`, or `rate` for the first step from a
state, to every face of the momentum operator `A`, and puts what the step *inherits* on the
right-hand side. For a later step that is

  `rate (2 uⁿ - 1/2 uⁿ⁻¹) - (ρ/μ) (2 cⁿ - cⁿ⁻¹)`,

and for the first step `rate uⁿ - (ρ/μ) cⁿ`, where `c` is the divergence of the flux of momentum.
So a later step solves

  `A uⁿ⁺¹ + rate (3/2 uⁿ⁺¹ - 2 uⁿ + 1/2 uⁿ⁻¹) + G pⁿ⁺¹ = f - (ρ/μ) (2 cⁿ - cⁿ⁻¹)`,
  `D (W uⁿ⁺¹) = 0`,

which is the backward difference of `Stepping` over two steps, the extrapolation of `Stepping`
on the flux of momentum, and the continuity equation of `WeightedContinuity` with the weight `W`
of each face. The theorems below take `c = 0`.

## The energy of two steps

For any three fields, and any weight on the faces,

  `uⁿ⁺¹ · (3/2 uⁿ⁺¹ - 2 uⁿ + 1/2 uⁿ⁻¹) = (Eⁿ⁺¹ - Eⁿ) / 4 + |uⁿ⁺¹ - 2 uⁿ + uⁿ⁻¹|² / 4`,

where `Eⁿ = |uⁿ|² + |2 uⁿ - uⁿ⁻¹|²` is the *energy of two steps*. This is the identity by which
the backward difference over two steps is G-stable (Dahlquist 1975). Taking the product of a
step's momentum balance with `W uⁿ⁺¹`, the pressure does no work, because `D (W uⁿ⁺¹) = 0`, and
what is left is

  `rate (Eⁿ⁺¹ - Eⁿ) / 4 ≤ (W uⁿ⁺¹) · f - (W uⁿ⁺¹) · A uⁿ⁺¹`.

So where the momentum operator dissipates, `0 ≤ (W x) · A x`, and nothing forces the fluid, the
energy of two steps does not increase, at any step length. Every `|uⁿ|²` is at most the energy,
so every later velocity is bounded by the first two: `|uⁿ|² ≤ E¹`.

The first step, the backward Euler step, does not increase `|u|²` under the same condition, and
it leaves `E¹ ≤ |u¹|² + |u⁰|²`. A run as the engine makes it, one first step and then steps over
two, therefore has `|uⁿ|² ≤ 2 |u⁰|²` for every `n`.

With a forcing `f`, and an operator that dissipates at least `m |x|²` for an `m > 0`, each step
adds at most `|f|² / (m rate)` to the energy. The bound that follows grows with the sum of
`|f|²` over the steps. It is not uniform in time.

## The condition on the operator

With every weight one, which is a grid whose walls stand on the faces between its sites, the
condition `0 ≤ x · A x` holds for the momentum operator of every `StaggeredGrid`, and the bounds
hold with no further hypothesis. The constraint of no divergence is part of each step here: the
steps are flows of the block system with their pressures, and the operator is not restricted to
a subspace. Symmetry of `A` is not used.

For other weights the product is taken with `W uⁿ⁺¹`, the lengths are the weighted ones
`(W u) · u`, and the condition `0 ≤ (W x) · A x` is a property of the grid that this module
takes as a hypothesis and does not prove.

## The scalar test equation

For `u' = -λ u` with `λ ≥ 0`, the recurrence
`(3/2 uⁿ⁺¹ - 2 uⁿ + 1/2 uⁿ⁻¹) / Δt = -λ uⁿ⁺¹` has `|uⁿ| ≤ √10 max(|u⁰|, |u¹|)` for every `n`,
`λ` and `Δt > 0`. The constant cannot be one: with `λ = 0`, the values `-1, 1` are followed by
`5/3`.

## What is not covered

* The flux of momentum. The theorems are for `c = 0`, and say nothing of the nonlinear term or
  of its extrapolation.
* Convergence of the stepped velocities to a solution of the differential equation.
* A change of step length. The engine then takes a first step again, and the bound from a state
  starts again from the velocity at the change.
* Rounding. The engine holds its state in binary32, as the volume `W u` each face carries, and
  solves each step to a tolerance.

The engine advances the fluid in `advance_inertial_port_flow` of
`cpp/core/flow_resolved_system.hpp`, which `cpp/cpu/cpu_flow.cpp`, `cpp/cuda/cuda_flow.cu` and
`cpp/metal/metal_flow.mm` each call with their own solve and their own kernel for the flux of
momentum.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-! ## What a step adds and inherits -/

/-- **The inertia of a step**: what a step adds to every face of the momentum operator, the
weight its time difference gives the new velocity, `3/2` or `1`, times `rate = ρ / (μ Δt)`.
Computed in `advance_inertial_port_flow` of `cpp/core/flow_resolved_system.hpp`, which the
backends call from `cpp/cpu/cpu_flow.cpp`, `cpp/cuda/cuda_flow.cu` and
`cpp/metal/metal_flow.mm`. -/
noncomputable def stepInertia (secondOrder : Bool) (rate : ℝ) : ℝ :=
  (if secondOrder then 3 / 2 else 1) * rate

/-- **What a step inherits** on one face: the velocities before it, `last` and `before`, and the
divergence of the momentum flux they carry, `carried` and `carriedBefore`, with
`ratio = ρ / μ`. Computed in `advance_inertial_port_flow` of
`cpp/core/flow_resolved_system.hpp`, which the backends call from `cpp/cpu/cpu_flow.cpp`,
`cpp/cuda/cuda_flow.cu` and `cpp/metal/metal_flow.mm`. -/
noncomputable def inherited (secondOrder : Bool)
    (rate ratio last before carried carriedBefore : ℝ) : ℝ :=
  if secondOrder then
    rate * (2 * last - 1 / 2 * before) - ratio * (2 * carried - carriedBefore)
  else
    rate * last - ratio * carried

/-- **What a step inherits, on every face.** -/
noncomputable def inheritedField {φ : Type*} (secondOrder : Bool) (rate ratio : ℝ)
    (last before carried carriedBefore : φ → ℝ) : φ → ℝ :=
  fun i => inherited secondOrder rate ratio (last i) (before i) (carried i) (carriedBefore i)

section Scalar

variable {rate ratio Δt lam new last before carried carriedBefore : ℝ}

/-- The inertia of a step is not negative, so `StaggeredGrid.withInertia` takes it. -/
theorem stepInertia_nonneg (secondOrder : Bool) (rate_nonneg : 0 ≤ rate) :
    0 ≤ stepInertia secondOrder rate := by
  unfold stepInertia
  split <;> positivity

/-- **A later step differences time over two steps and extrapolates the flux.** The inertia on
the new velocity, less what the step inherits, is the backward difference of `Stepping` and the
extrapolation of the momentum flux. This ties the engine's right-hand side to the recurrence
whose stability is proved below. -/
theorem stepInertia_mul_sub_inherited_true (Δt_ne_zero : Δt ≠ 0) :
    stepInertia true rate * new - inherited true rate ratio last before carried carriedBefore
      = rate * (Δt * backwardDifference Δt before last new)
        + ratio * extrapolation carriedBefore carried := by
  simp only [stepInertia, inherited, backwardDifference, extrapolation, ite_true]
  field_simp
  ring

/-- **A first step differences time over one step.** It is the backward Euler step, with the
momentum flux of the velocity it starts from. -/
theorem stepInertia_mul_sub_inherited_false :
    stepInertia false rate * new - inherited false rate ratio last before carried carriedBefore
      = rate * (new - last) + ratio * carried := by
  simp only [stepInertia, inherited, Bool.false_eq_true, ite_false]
  ring

/-- **The scalar test equation is stable at every step length.** Every solution of
`(3/2 uⁿ⁺² - 2 uⁿ⁺¹ + 1/2 uⁿ) / Δt = -λ uⁿ⁺²` with `λ ≥ 0` stays within `√10` times the larger
of its first two values. The constant does not depend on `λ`, `Δt`, or `n`, so no decay rate,
however fast, limits the step. -/
theorem abs_le_of_backwardDifference_eq (lam_nonneg : 0 ≤ lam) (Δt_pos : 0 < Δt) (u : ℕ → ℝ)
    (steps : ∀ n, backwardDifference Δt (u n) (u (n + 1)) (u (n + 2)) = -lam * u (n + 2))
    (n : ℕ) : |u n| ≤ √10 * max |u 0| |u 1| := by
  have sqrt_sq : √10 ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
  have sqrt_nonneg : 0 ≤ √(10 : ℝ) := Real.sqrt_nonneg _
  have one_le_sqrt : 1 ≤ √(10 : ℝ) := by nlinarith
  have largest_nonneg : 0 ≤ max |u 0| |u 1| := le_max_of_le_left (abs_nonneg _)
  have first := abs_le.mp (le_max_left |u 0| |u 1|)
  have second := abs_le.mp (le_max_right |u 0| |u 1|)
  -- the energy of two steps does not increase
  have energy : ∀ k, u (k + 1) ^ 2 + (2 * u (k + 1) - u k) ^ 2
      ≤ u 1 ^ 2 + (2 * u 1 - u 0) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k previous =>
      have step := steps k
      unfold backwardDifference at step
      rw [div_eq_iff Δt_pos.ne'] at step
      have decays : 0 ≤ lam * Δt * u (k + 2) ^ 2 := by positivity
      have identity : u (k + 2) * (3 / 2 * u (k + 2) - 2 * u (k + 1) + 1 / 2 * u k)
          = 1 / 4 * ((u (k + 2) ^ 2 + (2 * u (k + 2) - u (k + 1)) ^ 2)
              - (u (k + 1) ^ 2 + (2 * u (k + 1) - u k) ^ 2))
            + 1 / 4 * (u (k + 2) - 2 * u (k + 1) + u k) ^ 2 := by ring
      have tested : u (k + 2) * (3 / 2 * u (k + 2) - 2 * u (k + 1) + 1 / 2 * u k)
          = -(lam * Δt * u (k + 2) ^ 2) := by rw [step]; ring
      nlinarith [sq_nonneg (u (k + 2) - 2 * u (k + 1) + u k)]
  -- the first energy is at most ten squares of the larger first value
  have first_energy : u 1 ^ 2 + (2 * u 1 - u 0) ^ 2 ≤ 10 * max |u 0| |u 1| ^ 2 := by
    have near : |2 * u 1 - u 0| ≤ 3 * max |u 0| |u 1| := by
      rw [abs_le]
      constructor <;> linarith [first.1, first.2, second.1, second.2]
    have near_sq := sq_le_sq' (by linarith [abs_le.mp near |>.1]) (abs_le.mp near).2
    have second_sq := sq_le_sq' second.1 second.2
    nlinarith
  have bound_nonneg : 0 ≤ √10 * max |u 0| |u 1| := mul_nonneg sqrt_nonneg largest_nonneg
  cases n with
  | zero =>
    calc |u 0| ≤ max |u 0| |u 1| := le_max_left _ _
      _ = 1 * max |u 0| |u 1| := (one_mul _).symm
      _ ≤ √10 * max |u 0| |u 1| := mul_le_mul_of_nonneg_right one_le_sqrt largest_nonneg
  | succ k =>
    apply abs_le_of_sq_le_sq _ bound_nonneg
    rw [mul_pow, sqrt_sq]
    nlinarith [energy k, sq_nonneg (2 * u (k + 1) - u k)]

/-- **The difference over two steps has no maximum principle.** With no decay, the values
`-1, 1` are followed by `5/3`, so the constant of `abs_le_of_backwardDifference_eq` cannot be
one. -/
theorem backwardDifference_overshoots (Δt_pos : 0 < Δt)
    (step : backwardDifference Δt (-1) 1 new = 0) : new = 5 / 3 := by
  unfold backwardDifference at step
  rw [div_eq_iff Δt_pos.ne'] at step
  linarith

end Scalar

/-! ## The energy of two steps -/

section Energy

variable {φ : Type*} [Fintype φ] {W new last before : φ → ℝ}

/-- **The energy of two steps**, `Eⁿ = |uⁿ|² + |2 uⁿ - uⁿ⁻¹|²`, with each face weighted by
`W`. -/
def twoStepEnergy (W before last : φ → ℝ) : ℝ :=
  (W * last) ⬝ᵥ last + (W * ((2 : ℝ) • last - before)) ⬝ᵥ ((2 : ℝ) • last - before)

/-- **The identity of G-stability** (Dahlquist 1975). The difference over two steps, taken
against the new velocity, is a quarter of the change of the energy of two steps and a quarter of
the square of the second difference. Every stability bound of this module is this identity and
a sign. -/
theorem dotProduct_twoStep_difference :
    (W * new) ⬝ᵥ ((3 / 2 : ℝ) • new - (2 : ℝ) • last + (1 / 2 : ℝ) • before)
      = 1 / 4 * (twoStepEnergy W last new - twoStepEnergy W before last)
        + 1 / 4 * ((W * (new - (2 : ℝ) • last + before)) ⬝ᵥ (new - (2 : ℝ) • last + before)) := by
  simp only [twoStepEnergy, dotProduct, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The identity of the first step.** The difference over one step, taken against the new
velocity, is half the change of the square and half the square of the difference. -/
theorem dotProduct_oneStep_difference :
    (W * new) ⬝ᵥ (new - last)
      = 1 / 2 * ((W * new) ⬝ᵥ new - (W * last) ⬝ᵥ last)
        + 1 / 2 * ((W * (new - last)) ⬝ᵥ (new - last)) := by
  simp only [dotProduct, Pi.mul_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A weighted square is not negative. -/
theorem weighted_dotProduct_self_nonneg (W_nonneg : ∀ i, 0 ≤ W i) (x : φ → ℝ) :
    0 ≤ (W * x) ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => by
    rw [Pi.mul_apply, mul_assoc]
    exact mul_nonneg (W_nonneg i) (mul_self_nonneg _)

/-- **A velocity is no larger than the energy of its two steps**, `|uⁿ|² ≤ Eⁿ`. This turns a
bound on the energy into a bound on the velocity. -/
theorem weighted_dotProduct_self_le_twoStepEnergy (W_nonneg : ∀ i, 0 ≤ W i) :
    (W * last) ⬝ᵥ last ≤ twoStepEnergy W before last :=
  le_add_of_nonneg_right (weighted_dotProduct_self_nonneg W_nonneg _)

/-- **The energy of two steps follows the tested difference.** If the difference over two steps
against the new velocity is at most `g`, the energy rises by at most `4 g`. -/
theorem twoStepEnergy_le_add {g : ℝ} (W_nonneg : ∀ i, 0 ≤ W i)
    (tested : (W * new) ⬝ᵥ ((3 / 2 : ℝ) • new - (2 : ℝ) • last + (1 / 2 : ℝ) • before) ≤ g) :
    twoStepEnergy W last new ≤ twoStepEnergy W before last + 4 * g := by
  have identity := dotProduct_twoStep_difference (W := W) (new := new) (last := last)
    (before := before)
  have second_difference :=
    weighted_dotProduct_self_nonneg W_nonneg (new - (2 : ℝ) • last + before)
  linarith

/-- **After a first step the energy of two steps is at most two squares**,
`E¹ = |u¹|² + |u⁰|² + 4 u¹ · (u¹ - u⁰)`, and a first step makes the last term at most zero. -/
theorem twoStepEnergy_eq_add :
    twoStepEnergy W last new
      = (W * new) ⬝ᵥ new + (W * last) ⬝ᵥ last + 4 * ((W * new) ⬝ᵥ (new - last)) := by
  simp only [twoStepEnergy, dotProduct, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A forcing works on a velocity no more than both are large**: for `m > 0`,
`u · f ≤ m |u|² + |f|² / (4 m)`. -/
theorem weighted_dotProduct_le_add {m : ℝ} (W_nonneg : ∀ i, 0 ≤ W i) (m_pos : 0 < m)
    (x f : φ → ℝ) :
    (W * x) ⬝ᵥ f ≤ m * ((W * x) ⬝ᵥ x) + (W * f) ⬝ᵥ f / (4 * m) := by
  simp only [dotProduct, Pi.mul_apply, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have square : 0 ≤ W i * (2 * m * x i - f i) ^ 2 / (4 * m) :=
    div_nonneg (mul_nonneg (W_nonneg i) (sq_nonneg _)) (by positivity)
  have expanded : W i * (2 * m * x i - f i) ^ 2 / (4 * m)
      = m * (W i * x i * x i) - W i * x i * f i + W i * f i * f i / (4 * m) := by
    field_simp
    ring
  linarith

end Energy

/-! ## Steps of the flow system -/

namespace StaggeredGrid

variable {φ ι : Type*} [Fintype φ] [Fintype ι] [DecidableEq φ] {grid : StaggeredGrid φ ι}
  {W f new last before : φ → ℝ} {p : ι → ℝ} {rate ratio σ m : ℝ}

/-- **The balance of a step against its own velocity.** In a solve with the inertia `σ`, the
pressure does no work on the volume the faces carry, so the operator and the inertia on the new
velocity equal the work of the right-hand side. -/
theorem IsWeightedFlow.dotProduct_balance {F : φ → ℝ} (σ_nonneg : 0 ≤ σ)
    (flow : (grid.withInertia σ σ_nonneg).IsWeightedFlow W F new p) :
    (W * new) ⬝ᵥ grid.A *ᵥ new + σ * ((W * new) ⬝ᵥ new) = (W * new) ⬝ᵥ F := by
  have momentum : (grid.A + σ • (1 : Matrix φ φ ℝ)) *ᵥ new + grid.G *ᵥ p = F := flow.momentum
  have no_work : grid.G *ᵥ p ⬝ᵥ (W * new) = 0 :=
    G_dotProduct_eq_zero (grid := grid) p flow.incompressible
  rw [dotProduct_comm] at no_work
  rw [← momentum, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_eq_mul, no_work, add_zero]

/-- **The tested difference of a later step.** The difference over two steps against the new
velocity, times `rate`, is the work of the forcing less what the operator dissipates. -/
theorem IsWeightedFlow.rate_mul_twoStep_difference (rate_nonneg : 0 ≤ rate)
    (flow : (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_nonneg)).IsWeightedFlow W
      (inheritedField true rate ratio last before 0 0 + f) new p) :
    rate * ((W * new) ⬝ᵥ ((3 / 2 : ℝ) • new - (2 : ℝ) • last + (1 / 2 : ℝ) • before))
      = (W * new) ⬝ᵥ f - (W * new) ⬝ᵥ grid.A *ᵥ new := by
  have balance := flow.dotProduct_balance
  have inherits : inheritedField true rate ratio last before 0 0
      = rate • ((2 : ℝ) • last - (1 / 2 : ℝ) • before) := by
    funext i
    simp [inheritedField, inherited]
  rw [inherits] at balance
  simp only [stepInertia, ite_true, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at balance ⊢
  linarith

/-- **The tested difference of a first step.** The difference over one step against the new
velocity, times `rate`, is the work of the forcing less what the operator dissipates. -/
theorem IsWeightedFlow.rate_mul_oneStep_difference (rate_nonneg : 0 ≤ rate)
    (flow : (grid.withInertia (stepInertia false rate)
      (stepInertia_nonneg false rate_nonneg)).IsWeightedFlow W
      (inheritedField false rate ratio last before 0 0 + f) new p) :
    rate * ((W * new) ⬝ᵥ (new - last)) = (W * new) ⬝ᵥ f - (W * new) ⬝ᵥ grid.A *ᵥ new := by
  have balance := flow.dotProduct_balance
  have inherits : inheritedField false rate ratio last before 0 0 = rate • last := by
    funext i
    simp [inheritedField, inherited]
  rw [inherits] at balance
  simp only [stepInertia, Bool.false_eq_true, ite_false, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at balance ⊢
  linarith

/-- **A step does not increase the energy of two steps.** Where the operator dissipates and
nothing forces the fluid, `Eⁿ⁺¹ ≤ Eⁿ`, at any step length. -/
theorem IsWeightedFlow.twoStepEnergy_le (W_nonneg : ∀ i, 0 ≤ W i)
    (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate)
    (flow : (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio last before 0 0) new p) :
    twoStepEnergy W last new ≤ twoStepEnergy W before last := by
  rw [← add_zero (inheritedField true rate ratio last before 0 0)] at flow
  have tested := flow.rate_mul_twoStep_difference (rate_nonneg := rate_pos.le)
  rw [dotProduct_zero, zero_sub] at tested
  have nonpos : (W * new) ⬝ᵥ ((3 / 2 : ℝ) • new - (2 : ℝ) • last + (1 / 2 : ℝ) • before) ≤ 0 := by
    by_contra positive
    have product := mul_pos rate_pos (not_le.mp positive)
    linarith [dissipates new]
  have bound := twoStepEnergy_le_add W_nonneg nonpos
  linarith

/-- **A forced step adds at most the square of its forcing to the energy.** Where the operator
dissipates at least `m |x|²`, a step with the forcing `f` has
`Eⁿ⁺¹ ≤ Eⁿ + |f|² / (m rate)`. -/
theorem IsWeightedFlow.twoStepEnergy_le_add_forcing (W_nonneg : ∀ i, 0 ≤ W i) (m_pos : 0 < m)
    (coercive : ∀ x, m * ((W * x) ⬝ᵥ x) ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate)
    (flow : (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio last before 0 0 + f) new p) :
    twoStepEnergy W last new ≤ twoStepEnergy W before last + (W * f) ⬝ᵥ f / (m * rate) := by
  have tested := flow.rate_mul_twoStep_difference (rate_nonneg := rate_pos.le)
  have worked := weighted_dotProduct_le_add W_nonneg m_pos new f
  have bounded :
      (W * new) ⬝ᵥ ((3 / 2 : ℝ) • new - (2 : ℝ) • last + (1 / 2 : ℝ) • before)
        ≤ (W * f) ⬝ᵥ f / (4 * m) / rate := by
    rw [le_div_iff₀ rate_pos, mul_comm]
    linarith [coercive new]
  have bound := twoStepEnergy_le_add W_nonneg bounded
  have same : 4 * ((W * f) ⬝ᵥ f / (4 * m) / rate) = (W * f) ⬝ᵥ f / (m * rate) := by
    field_simp
  linarith

/-- **A first step does not gain against the velocity it starts from**,
`u¹ · (u¹ - u⁰) ≤ 0`, where the operator dissipates and nothing forces the fluid. -/
theorem IsWeightedFlow.oneStep_difference_nonpos (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x)
    (rate_pos : 0 < rate)
    (flow : (grid.withInertia (stepInertia false rate)
      (stepInertia_nonneg false rate_pos.le)).IsWeightedFlow W
      (inheritedField false rate ratio last before 0 0) new p) :
    (W * new) ⬝ᵥ (new - last) ≤ 0 := by
  rw [← add_zero (inheritedField false rate ratio last before 0 0)] at flow
  have tested := flow.rate_mul_oneStep_difference (rate_nonneg := rate_pos.le)
  rw [dotProduct_zero, zero_sub] at tested
  by_contra positive
  have product := mul_pos rate_pos (not_le.mp positive)
  linarith [dissipates new]

/-- **A first step does not increase the square of the velocity**, `|u¹|² ≤ |u⁰|²`: the
backward Euler step is stable at any step length. -/
theorem IsWeightedFlow.dotProduct_self_le (W_nonneg : ∀ i, 0 ≤ W i)
    (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate)
    (flow : (grid.withInertia (stepInertia false rate)
      (stepInertia_nonneg false rate_pos.le)).IsWeightedFlow W
      (inheritedField false rate ratio last before 0 0) new p) :
    (W * new) ⬝ᵥ new ≤ (W * last) ⬝ᵥ last := by
  have nonpos := flow.oneStep_difference_nonpos dissipates rate_pos
  have identity := dotProduct_oneStep_difference (W := W) (new := new) (last := last)
  have difference := weighted_dotProduct_self_nonneg W_nonneg (new - last)
  linarith

/-! ## Runs of steps -/

variable {u f' : ℕ → φ → ℝ} {q : ℕ → ι → ℝ}

/-- **The energy of two steps never exceeds its first value**, `Eⁿ⁺¹ ≤ E¹`, over any number of
steps of one length. -/
theorem twoStepEnergy_le_first (W_nonneg : ∀ i, 0 ≤ W i)
    (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    twoStepEnergy W (u n) (u (n + 1)) ≤ twoStepEnergy W (u 0) (u 1) := by
  induction n with
  | zero => exact le_rfl
  | succ n previous =>
    exact ((steps n).twoStepEnergy_le W_nonneg dissipates rate_pos).trans previous

/-- **The stepped velocities stay bounded by the first two**, `|uⁿ⁺¹|² ≤ E¹`. No later
velocity exceeds a fixed multiple of the two the steps start from, at any step length. -/
theorem dotProduct_self_le_first_energy (W_nonneg : ∀ i, 0 ≤ W i)
    (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    (W * u (n + 1)) ⬝ᵥ u (n + 1) ≤ twoStepEnergy W (u 0) (u 1) :=
  (weighted_dotProduct_self_le_twoStepEnergy W_nonneg).trans
    (twoStepEnergy_le_first W_nonneg dissipates rate_pos steps n)

/-- **A run from a state stays within twice its first square**, `|uⁿ|² ≤ 2 |u⁰|²`, for a first
step from the state and then steps over two of the same length, with no forcing from ports or
cells. The engine's run is this one only while its step length does not change. -/
theorem dotProduct_self_le_two_mul_initial (W_nonneg : ∀ i, 0 ≤ W i)
    (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate) {p₁ : ι → ℝ}
    {before₀ : φ → ℝ}
    (first : (grid.withInertia (stepInertia false rate)
      (stepInertia_nonneg false rate_pos.le)).IsWeightedFlow W
      (inheritedField false rate ratio (u 0) before₀ 0 0) (u 1) p₁)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    (W * u n) ⬝ᵥ u n ≤ 2 * ((W * u 0) ⬝ᵥ u 0) := by
  have initial_nonneg := weighted_dotProduct_self_nonneg W_nonneg (u 0)
  have first_le := first.dotProduct_self_le W_nonneg dissipates rate_pos
  have first_tested := first.oneStep_difference_nonpos dissipates rate_pos
  have first_energy := twoStepEnergy_eq_add (W := W) (new := u 1) (last := u 0)
  cases n with
  | zero => linarith
  | succ n =>
    have bound := dotProduct_self_le_first_energy W_nonneg dissipates rate_pos steps n
    linarith

/-- **Forced steps add at most the squares of their forcings**,
`Eⁿ⁺¹ ≤ E¹ + Σ |f|² / (m rate)`, where the operator dissipates at least `m |x|²`. The bound
grows with the sum of the forcing over the steps taken and is not uniform in time. -/
theorem twoStepEnergy_le_first_add_sum (W_nonneg : ∀ i, 0 ≤ W i) (m_pos : 0 < m)
    (coercive : ∀ x, m * ((W * x) ⬝ᵥ x) ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0 + f' n) (u (n + 2)) (q n)) (n : ℕ) :
    twoStepEnergy W (u n) (u (n + 1))
      ≤ twoStepEnergy W (u 0) (u 1)
        + (∑ k ∈ Finset.range n, (W * f' k) ⬝ᵥ f' k) / (m * rate) := by
  induction n with
  | zero => simp
  | succ n previous =>
    have step := (steps n).twoStepEnergy_le_add_forcing W_nonneg m_pos coercive rate_pos
    rw [Finset.sum_range_succ, add_div]
    linarith

/-! ## Walls on the faces between sites -/

/-- **On a grid with every weight one, a run from a state stays within twice its first square**,
`|uⁿ|² ≤ 2 |u⁰|²`, with no condition beyond the flow system itself: its momentum operator always
dissipates. -/
theorem dotProduct_self_le_two_mul_initial_of_isFlow (rate_pos : 0 < rate) {p₁ : ι → ℝ}
    {before₀ : φ → ℝ}
    (first : (grid.withInertia (stepInertia false rate)
      (stepInertia_nonneg false rate_pos.le)).IsFlow
      (inheritedField false rate ratio (u 0) before₀ 0 0) (u 1) p₁)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsFlow
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    u n ⬝ᵥ u n ≤ 2 * (u 0 ⬝ᵥ u 0) := by
  have bound := dotProduct_self_le_two_mul_initial (W := 1) (fun _ => zero_le_one)
    (fun x => by rw [one_mul]; exact grid.dotProduct_A_nonneg x) rate_pos
    (isWeightedFlow_one_iff.mpr first) (fun k => isWeightedFlow_one_iff.mpr (steps k)) n
  simpa only [one_mul] using bound

/-- **On a grid with every weight one, the energy of two steps never exceeds its first value**,
with no condition beyond the flow system itself. -/
theorem twoStepEnergy_le_first_of_isFlow (rate_pos : 0 < rate)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsFlow
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    twoStepEnergy 1 (u n) (u (n + 1)) ≤ twoStepEnergy 1 (u 0) (u 1) :=
  twoStepEnergy_le_first (W := 1) (fun _ => zero_le_one)
    (fun x => by rw [one_mul]; exact grid.dotProduct_A_nonneg x) rate_pos
    (fun k => isWeightedFlow_one_iff.mpr (steps k)) n

end StaggeredGrid

end MicroSimulator

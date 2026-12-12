module

public import MicroSimulator.Flow.Inertial.TwoStep /- stepInertia, inherited -/
public import MicroSimulator.Flow.Resolved.WeightedContinuity /- IsWeightedFlow -/

/-!
# Steps in time stay bounded

A step of `TwoStep` may be long, because viscosity is taken at the new time. This module proves that
the velocities stay bounded however long it is, for the part of a step that is linear in the
velocity: viscosity, drag, walls, pressure and the conservation of volume, without the flux of
momentum and without forcing.

With `rate = ρ / (μ Δt)` a later step then solves

  `A uⁿ⁺¹ + rate (3/2 uⁿ⁺¹ - 2 uⁿ + 1/2 uⁿ⁻¹) + G pⁿ⁺¹ = 0`,   `D (W uⁿ⁺¹) = 0`.

For any three fields, weighted by the share `W` of each face,

  `uⁿ⁺¹ · (3/2 uⁿ⁺¹ - 2 uⁿ + 1/2 uⁿ⁻¹) = (Eⁿ⁺¹ - Eⁿ) / 4 + |uⁿ⁺¹ - 2 uⁿ + uⁿ⁻¹|² / 4`,

where `Eⁿ = |uⁿ|² + |2 uⁿ - uⁿ⁻¹|²` is the *energy of two steps* (Dahlquist 1975). Multiply a step
by `W uⁿ⁺¹`. The pressure does no work, because the step conserves volume, and the operator only
takes energy away, so `Eⁿ⁺¹ ≤ Eⁿ`. The first step leaves `E¹` at most `2 |u⁰|²`, and so every
velocity of a run has `|uⁿ|² ≤ 2 |u⁰|²`, at any step length.

Where every share is one the operator always takes energy away. For other shares that is a
hypothesis here, `0 ≤ (W x) · A x`. A change of the step length starts a new run.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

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

/-- **After a first step the energy of two steps is at most two squares**,
`E¹ = |u¹|² + |u⁰|² + 4 u¹ · (u¹ - u⁰)`, and a first step makes the last term at most zero. -/
theorem twoStepEnergy_eq_add :
    twoStepEnergy W last new
      = (W * new) ⬝ᵥ new + (W * last) ⬝ᵥ last + 4 * ((W * new) ⬝ᵥ (new - last)) := by
  simp only [twoStepEnergy, dotProduct, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Energy

namespace StaggeredGrid

variable {φ ι : Type*} [Fintype φ] [Fintype ι] [DecidableEq φ] {grid : StaggeredGrid φ ι}
  {W new last before : φ → ℝ} {p : ι → ℝ} {rate : ℝ}

/-- The inertia of a step is not negative. -/
theorem stepInertia_nonneg (later : Bool) (rate_nonneg : 0 ≤ rate) :
    0 ≤ stepInertia later rate := by
  unfold stepInertia
  split <;> positivity

/-- **A step in time** without a momentum flux: the flow with the inertia of the step, driven by
what it inherits. -/
def IsStep (grid : StaggeredGrid φ ι) (W : φ → ℝ) (rate : ℝ) (rate_pos : 0 < rate) (later : Bool)
    (before last new : φ → ℝ) (p : ι → ℝ) : Prop :=
  (grid.withInertia (stepInertia later rate) (stepInertia_nonneg later rate_pos.le)).IsWeightedFlow
    W (fun x => inherited later rate 0 (last x) (before x) 0 0) new p

/-- **A step against its own velocity.** The pressure does no work, so the operator and the inertia
take what the step inherits. -/
theorem IsStep.dotProduct_balance {rate_pos : 0 < rate} {later : Bool}
    (step : grid.IsStep W rate rate_pos later before last new p) :
    (W * new) ⬝ᵥ grid.A *ᵥ new + stepInertia later rate * ((W * new) ⬝ᵥ new) =
      (W * new) ⬝ᵥ fun x => inherited later rate 0 (last x) (before x) 0 0 := by
  have momentum : (grid.A + stepInertia later rate • (1 : Matrix φ φ ℝ)) *ᵥ new + grid.G *ᵥ p =
      _ := step.momentum
  have no_work := G_dotProduct_eq_zero (grid := grid) p step.incompressible
  rw [dotProduct_comm] at no_work
  rw [← momentum, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_eq_mul, no_work, add_zero]

/-- **A later step does not raise the energy of two steps.** -/
theorem IsStep.twoStepEnergy_le (W_nonneg : ∀ i, 0 ≤ W i)
    (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) {rate_pos : 0 < rate}
    (step : grid.IsStep W rate rate_pos true before last new p) :
    twoStepEnergy W last new ≤ twoStepEnergy W before last := by
  have balance := step.dotProduct_balance
  have inherits : (fun x => inherited true rate 0 (last x) (before x) 0 0) =
      rate • ((2 : ℝ) • last - (1 / 2 : ℝ) • before) := by
    funext x
    simp [inherited]
  rw [inherits] at balance
  simp only [stepInertia, ↓reduceIte, dotProduct_sub, dotProduct_smul, smul_eq_mul] at balance
  have identity := dotProduct_twoStep_difference (W := W) (new := new) (last := last)
    (before := before)
  have second_difference := weighted_dotProduct_self_nonneg W_nonneg (new - (2 : ℝ) • last + before)
  have loses : (W * new) ⬝ᵥ ((3 / 2 : ℝ) • new - (2 : ℝ) • last + (1 / 2 : ℝ) • before) ≤ 0 := by
    refine nonpos_of_mul_nonpos_right ?_ rate_pos
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith [dissipates new]
  linarith

/-- **A first step gains nothing on the velocity it starts from**, `u¹ · (u¹ - u⁰) ≤ 0`. -/
theorem IsStep.dotProduct_sub_nonpos (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x)
    {rate_pos : 0 < rate} (step : grid.IsStep W rate rate_pos false before last new p) :
    (W * new) ⬝ᵥ (new - last) ≤ 0 := by
  have balance := step.dotProduct_balance
  have inherits : (fun x => inherited false rate 0 (last x) (before x) 0 0) = rate • last := by
    funext x
    simp [inherited]
  rw [inherits] at balance
  simp only [stepInertia, Bool.false_eq_true, ↓reduceIte, dotProduct_smul, smul_eq_mul] at balance
  refine nonpos_of_mul_nonpos_right ?_ rate_pos
  rw [dotProduct_sub]
  linarith [dissipates new]

variable {u : ℕ → φ → ℝ} {q : ℕ → ι → ℝ}

/-- **A run of steps stays within twice the square it starts from**, `|uⁿ|² ≤ 2 |u⁰|²`, at any step
length. -/
theorem dotProduct_self_le_two_mul_initial (W_nonneg : ∀ i, 0 ≤ W i)
    (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate)
    (first : grid.IsStep W rate rate_pos false (u 0) (u 0) (u 1) p)
    (later : ∀ n, grid.IsStep W rate rate_pos true (u n) (u (n + 1)) (u (n + 2)) (q n)) (n : ℕ) :
    (W * u n) ⬝ᵥ u n ≤ 2 * ((W * u 0) ⬝ᵥ u 0) := by
  have initial_nonneg := weighted_dotProduct_self_nonneg W_nonneg (u 0)
  have gains := first.dotProduct_sub_nonpos dissipates
  have first_energy := twoStepEnergy_eq_add (W := W) (new := u 1) (last := u 0)
  have first_square := dotProduct_oneStep_difference (W := W) (new := u 1) (last := u 0)
  have difference := weighted_dotProduct_self_nonneg W_nonneg (u 1 - u 0)
  have falls : ∀ k, twoStepEnergy W (u k) (u (k + 1)) ≤ twoStepEnergy W (u 0) (u 1) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k previous => exact ((later k).twoStepEnergy_le W_nonneg dissipates).trans previous
  cases n with
  | zero => linarith
  | succ n =>
    have within := weighted_dotProduct_self_le_twoStepEnergy (before := u n) (last := u (n + 1))
      W_nonneg
    linarith [falls n]

/-- **Where every share is one, the bound needs no hypothesis on the operator.** -/
theorem dotProduct_self_le_two_mul_initial_of_one (rate_pos : 0 < rate)
    (first : grid.IsStep 1 rate rate_pos false (u 0) (u 0) (u 1) p)
    (later : ∀ n, grid.IsStep 1 rate rate_pos true (u n) (u (n + 1)) (u (n + 2)) (q n)) (n : ℕ) :
    u n ⬝ᵥ u n ≤ 2 * (u 0 ⬝ᵥ u 0) := by
  simpa only [one_mul] using dotProduct_self_le_two_mul_initial (W := 1) (fun _ => zero_le_one)
    (fun x => by rw [one_mul]; exact grid.dotProduct_A_nonneg x) rate_pos first later n

end StaggeredGrid

end MicroSimulator

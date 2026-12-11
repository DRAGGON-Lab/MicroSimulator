import MicroSimulator.Flow.Scheme.Inertial.SteppingStability

/-!
# Steps in time stay bounded

The stability of the fluid's steps in time, used from outside the library.
-/

open MicroSimulator Numerics Matrix StaggeredGrid

/-- A later step is the backward difference over two steps and the extrapolated flux. -/
example {rate ratio Δt new last before carried carriedBefore : ℝ} (Δt_ne_zero : Δt ≠ 0) :
    stepInertia true rate * new - inherited true rate ratio last before carried carriedBefore
      = rate * (Δt * backwardDifference Δt before last new)
        + ratio * extrapolation carriedBefore carried :=
  stepInertia_mul_sub_inherited_true Δt_ne_zero

/-- A first step is the backward Euler step. -/
example {rate ratio new last before carried carriedBefore : ℝ} :
    stepInertia false rate * new - inherited false rate ratio last before carried carriedBefore
      = rate * (new - last) + ratio * carried :=
  stepInertia_mul_sub_inherited_false

/-- The scalar test equation is stable at every step length, with the constant `√10`. -/
example {lam Δt : ℝ} (lam_nonneg : 0 ≤ lam) (Δt_pos : 0 < Δt) (u : ℕ → ℝ)
    (steps : ∀ n, backwardDifference Δt (u n) (u (n + 1)) (u (n + 2)) = -lam * u (n + 2))
    (n : ℕ) : |u n| ≤ √10 * max |u 0| |u 1| :=
  abs_le_of_backwardDifference_eq lam_nonneg Δt_pos u steps n

/-- The difference over two steps has no maximum principle. -/
example {Δt new : ℝ} (Δt_pos : 0 < Δt) (step : backwardDifference Δt (-1) 1 new = 0) :
    new = 5 / 3 :=
  backwardDifference_overshoots Δt_pos step

/-- The identity of G-stability. -/
example {φ : Type*} [Fintype φ] {W new last before : φ → ℝ} :
    (W * new) ⬝ᵥ ((3 / 2 : ℝ) • new - (2 : ℝ) • last + (1 / 2 : ℝ) • before)
      = 1 / 4 * (twoStepEnergy W last new - twoStepEnergy W before last)
        + 1 / 4 * ((W * (new - (2 : ℝ) • last + before)) ⬝ᵥ (new - (2 : ℝ) • last + before)) :=
  dotProduct_twoStep_difference

/-- The identity of the first step. -/
example {φ : Type*} [Fintype φ] {W new last : φ → ℝ} :
    (W * new) ⬝ᵥ (new - last)
      = 1 / 2 * ((W * new) ⬝ᵥ new - (W * last) ⬝ᵥ last)
        + 1 / 2 * ((W * (new - last)) ⬝ᵥ (new - last)) :=
  dotProduct_oneStep_difference

section Steps

variable {φ ι : Type*} [Fintype φ] [Fintype ι] [DecidableEq φ] {grid : StaggeredGrid φ ι}
  {W f new last before : φ → ℝ} {p : ι → ℝ} {rate ratio m : ℝ} {u f' : ℕ → φ → ℝ}
  {q : ℕ → ι → ℝ}

/-- A step does not increase the energy of two steps. -/
example (W_nonneg : ∀ i, 0 ≤ W i) (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x)
    (rate_pos : 0 < rate)
    (flow : (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio last before 0 0) new p) :
    twoStepEnergy W last new ≤ twoStepEnergy W before last :=
  flow.twoStepEnergy_le W_nonneg dissipates rate_pos

/-- A forced step adds at most the square of its forcing to the energy. -/
example (W_nonneg : ∀ i, 0 ≤ W i) (m_pos : 0 < m)
    (coercive : ∀ x, m * ((W * x) ⬝ᵥ x) ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate)
    (flow : (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio last before 0 0 + f) new p) :
    twoStepEnergy W last new ≤ twoStepEnergy W before last + (W * f) ⬝ᵥ f / (m * rate) :=
  flow.twoStepEnergy_le_add_forcing W_nonneg m_pos coercive rate_pos

/-- A first step does not increase the square of the velocity. -/
example (W_nonneg : ∀ i, 0 ≤ W i) (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x)
    (rate_pos : 0 < rate)
    (flow : (grid.withInertia (stepInertia false rate)
      (stepInertia_nonneg false rate_pos.le)).IsWeightedFlow W
      (inheritedField false rate ratio last before 0 0) new p) :
    (W * new) ⬝ᵥ new ≤ (W * last) ⬝ᵥ last :=
  flow.dotProduct_self_le W_nonneg dissipates rate_pos

/-- The energy of two steps never exceeds its first value. -/
example (W_nonneg : ∀ i, 0 ≤ W i) (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x)
    (rate_pos : 0 < rate)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    twoStepEnergy W (u n) (u (n + 1)) ≤ twoStepEnergy W (u 0) (u 1) :=
  twoStepEnergy_le_first W_nonneg dissipates rate_pos steps n

/-- The stepped velocities stay bounded by the first two. -/
example (W_nonneg : ∀ i, 0 ≤ W i) (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x)
    (rate_pos : 0 < rate)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    (W * u (n + 1)) ⬝ᵥ u (n + 1) ≤ twoStepEnergy W (u 0) (u 1) :=
  dotProduct_self_le_first_energy W_nonneg dissipates rate_pos steps n

/-- A run from a state stays within twice its first square. -/
example (W_nonneg : ∀ i, 0 ≤ W i) (dissipates : ∀ x, 0 ≤ (W * x) ⬝ᵥ grid.A *ᵥ x)
    (rate_pos : 0 < rate) {p₁ : ι → ℝ} {before₀ : φ → ℝ}
    (first : (grid.withInertia (stepInertia false rate)
      (stepInertia_nonneg false rate_pos.le)).IsWeightedFlow W
      (inheritedField false rate ratio (u 0) before₀ 0 0) (u 1) p₁)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    (W * u n) ⬝ᵥ u n ≤ 2 * ((W * u 0) ⬝ᵥ u 0) :=
  dotProduct_self_le_two_mul_initial W_nonneg dissipates rate_pos first steps n

/-- Forced steps add at most the squares of their forcings. -/
example (W_nonneg : ∀ i, 0 ≤ W i) (m_pos : 0 < m)
    (coercive : ∀ x, m * ((W * x) ⬝ᵥ x) ≤ (W * x) ⬝ᵥ grid.A *ᵥ x) (rate_pos : 0 < rate)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsWeightedFlow W
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0 + f' n) (u (n + 2)) (q n)) (n : ℕ) :
    twoStepEnergy W (u n) (u (n + 1))
      ≤ twoStepEnergy W (u 0) (u 1)
        + (∑ k ∈ Finset.range n, (W * f' k) ⬝ᵥ f' k) / (m * rate) :=
  twoStepEnergy_le_first_add_sum W_nonneg m_pos coercive rate_pos steps n

/-- With every weight one, a run from a state stays within twice its first square. -/
example (rate_pos : 0 < rate) {p₁ : ι → ℝ} {before₀ : φ → ℝ}
    (first : (grid.withInertia (stepInertia false rate)
      (stepInertia_nonneg false rate_pos.le)).IsFlow
      (inheritedField false rate ratio (u 0) before₀ 0 0) (u 1) p₁)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsFlow
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    u n ⬝ᵥ u n ≤ 2 * (u 0 ⬝ᵥ u 0) :=
  dotProduct_self_le_two_mul_initial_of_isFlow rate_pos first steps n

/-- With every weight one, the energy of two steps never exceeds its first value. -/
example (rate_pos : 0 < rate)
    (steps : ∀ n, (grid.withInertia (stepInertia true rate)
      (stepInertia_nonneg true rate_pos.le)).IsFlow
      (inheritedField true rate ratio (u (n + 1)) (u n) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    twoStepEnergy 1 (u n) (u (n + 1)) ≤ twoStepEnergy 1 (u 0) (u 1) :=
  twoStepEnergy_le_first_of_isFlow rate_pos steps n

end Steps

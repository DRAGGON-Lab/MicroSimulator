module

public import MicroSimulator.Flow.Kernels.Inertial.TwoStep.Spec /- Flow.Kernels.twoStepInherited -/
public import MicroSimulator.Flow.Scheme.Inertial.InertialAdvance /- inertialWeight -/
public import MicroSimulator.Flow.Scheme.Inertial.SteppingStability /- stepInertia -/

/-!
# The time difference of the specification is the scheme's

`Flow.Kernels` specifies the time difference of a fluid step over any arithmetic, as the engine
computes it: whether the step differences over two steps, its rate, the inertia it adds to the
momentum operator, and what it inherits at every face. Two `Scheme` modules state the same
quantities over `ℝ`. `InertialAdvance` states them from the density, viscosity, and step as
`inertialWeight` and `inertialInherited`, and proves that the inertia on the new velocity less
what the step inherits is `ρ/μ` times the backward difference of `Stepping` plus the
extrapolated momentum flux. `SteppingStability` states them from the rate and the ratio `ρ/μ` as
`stepInertia` and `inherited`, and proves the steps stable: the energy of two steps,
`|uⁿ|² + |2 uⁿ - uⁿ⁻¹|²`, does not increase.

This module joins them. Over `ℝ`, with no condition on the inputs, the inherited value of the
specification is `inherited` of `SteppingStability`, and for a fluid that has density its
inertia is `stepInertia`. For a density that is not negative they are `inertialWeight` and
`inertialInherited`. A step differences over two steps only where the fluid has density and the
two steps' lengths agree to one part in `10⁴`. So:

* the step the engine is tested against is the backward difference over two steps, or backward
  Euler, with the momentum flux extrapolated, as `Stepping` states them;
* a run of steps of one length with the specification's inertia and right-hand side, and no
  flux of momentum, keeps the energy of two steps at or below its first value.
-/

@[expose] public section

namespace MicroSimulator

open Numerics

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

variable {density viscosity step previousStep : ℝ} {hasPrevious secondOrder : Bool}

/-- The rate of the specification is the rate of `InertialAdvance`. -/
theorem twoStepRate_eq (density viscosity step : ℝ) :
    twoStepRate density viscosity step = inertialRate density viscosity step :=
  rfl

/-- **A step differences over two steps exactly when** the fluid has density, a step comes
before it, and the two steps' lengths agree to one part in `10⁴`. -/
theorem twoStepSecondOrder_eq_true_iff :
    twoStepSecondOrder density step hasPrevious previousStep = true ↔
      0 < density ∧ hasPrevious = true ∧ |previousStep - step| ≤ step / 10000 := by
  have tolerance : (1 / 10000 : ℝ) * step = step / 10000 := by ring
  simp only [twoStepSecondOrder, Engine.magnitude, Bool.and_eq_true, decide_eq_true_eq,
    ← abs_eq_max_neg, tolerance, and_assoc]

/-- **The inertia of the specification is `inertialWeight`**, the inertia `InertialAdvance`
states. -/
theorem twoStepInertia_eq (density viscosity step : ℝ) (secondOrder : Bool) :
    twoStepInertia density (twoStepRate density viscosity step) secondOrder
      = inertialWeight density viscosity step secondOrder := by
  unfold twoStepInertia inertialWeight
  norm_num [twoStepRate_eq]

/-- **The inertia of a fluid with density is `stepInertia`**, the inertia whose steps
`SteppingStability` proves stable. -/
theorem twoStepInertia_eq_stepInertia (has_density : 0 < density) (rate : ℝ)
    (secondOrder : Bool) :
    twoStepInertia density rate secondOrder = stepInertia secondOrder rate := by
  unfold twoStepInertia stepInertia
  norm_num [has_density]

/-- **The inertia of the specification is not negative** for a rate that is not negative. -/
theorem twoStepInertia_nonneg (density : ℝ) {rate : ℝ} (rate_nonneg : 0 ≤ rate)
    (secondOrder : Bool) : 0 ≤ twoStepInertia density rate secondOrder := by
  unfold twoStepInertia
  split_ifs <;> positivity

/-- **What the specification inherits is `inherited`**, the right-hand side of
`SteppingStability`, with the ratio `ρ/μ`, for any inputs. -/
theorem twoStepInherited_eq_inherited (density viscosity rate : ℝ) (secondOrder : Bool)
    (before moving previousCarried carried : ℝ) :
    twoStepInherited density viscosity rate secondOrder before moving previousCarried carried
      = inherited secondOrder rate (density / viscosity) moving before carried
        previousCarried := by
  unfold twoStepInherited inherited
  norm_num

/-- **What the specification inherits is `inertialInherited`**, the right-hand side of
`InertialAdvance`, for a density that is not negative. A fluid without density has a rate of
zero and inherits zero, as the scheme states. -/
theorem twoStepInherited_eq_inertialInherited (density_nonneg : 0 ≤ density) (viscosity step : ℝ)
    (secondOrder : Bool) (before moving previousCarried carried : ℝ) :
    twoStepInherited density viscosity (twoStepRate density viscosity step) secondOrder before
        moving previousCarried carried
      = inertialInherited density viscosity step secondOrder before moving previousCarried
        carried := by
  unfold twoStepInherited inertialInherited twoStepRate inertialRate
  rcases density_nonneg.eq_or_lt with no_density | has_density
  · subst no_density
    cases secondOrder <;> simp
  · rw [ite_eq_left has_density]

/-- **The step of the specification differences time over two steps.** Where it differences
over two steps, the inertia on the new velocity less what the step inherits is `ρ/μ` times the
backward difference of `Stepping` plus the momentum flux extrapolated to the new time. -/
theorem twoStepInertia_mul_sub_inherited
    (second : twoStepSecondOrder density step hasPrevious previousStep = true)
    (viscosity_ne_zero : viscosity ≠ 0) (step_ne_zero : step ≠ 0)
    (before moving previousCarried carried new : ℝ) :
    twoStepInertia density (twoStepRate density viscosity step)
          (twoStepSecondOrder density step hasPrevious previousStep) * new
        - twoStepInherited density viscosity (twoStepRate density viscosity step)
          (twoStepSecondOrder density step hasPrevious previousStep) before moving
          previousCarried carried
      = density / viscosity
        * (backwardDifference step before moving new + extrapolation previousCarried carried) := by
  have has_density := (twoStepSecondOrder_eq_true_iff.mp second).1
  rw [second, twoStepInertia_eq,
    twoStepInherited_eq_inertialInherited has_density.le]
  exact inertialWeight_mul_sub_inherited_second has_density viscosity_ne_zero step_ne_zero
    before moving previousCarried carried new

/-- **The step of the specification over one step is backward Euler.** Where it differences
over one step, the inertia on the new velocity less what the step inherits is `ρ/μ` times the
difference over one step plus the momentum flux before it. -/
theorem twoStepInertia_mul_sub_inherited_first (has_density : 0 < density)
    (viscosity_ne_zero : viscosity ≠ 0) (step_ne_zero : step ≠ 0)
    (before moving previousCarried carried new : ℝ) :
    twoStepInertia density (twoStepRate density viscosity step) false * new
        - twoStepInherited density viscosity (twoStepRate density viscosity step) false before
          moving previousCarried carried
      = density / viscosity * ((new - moving) / step + carried) := by
  rw [twoStepInertia_eq, twoStepInherited_eq_inertialInherited has_density.le]
  exact inertialWeight_mul_sub_inherited_first has_density viscosity_ne_zero step_ne_zero
    before moving previousCarried carried new

/-- **What the specification inherits on every face** is `inheritedField` of
`SteppingStability`. -/
theorem twoStepInherited_field_eq {φ : Type*} (density viscosity rate : ℝ) (secondOrder : Bool)
    (before moving previousCarried carried : φ → ℝ) :
    (fun i => twoStepInherited density viscosity rate secondOrder (before i) (moving i)
        (previousCarried i) (carried i))
      = inheritedField secondOrder rate (density / viscosity) moving before carried
        previousCarried := by
  funext i
  exact twoStepInherited_eq_inherited density viscosity rate secondOrder _ _ _ _

namespace StaggeredGrid

variable {φ ι : Type*} [Fintype φ] [Fintype ι] [DecidableEq φ] {grid : StaggeredGrid φ ι}
  {u : ℕ → φ → ℝ} {q : ℕ → ι → ℝ}

/-- **Steps of the specification keep the energy of two steps.** On a grid with every weight
one, a run of steps over two of one length, each a flow of the block system with the
specification's inertia and what the specification inherits with no flux of momentum, has
`Eⁿ ≤ E¹` for every `n`, at any step length. -/
theorem twoStepEnergy_le_first_of_twoStep (has_density : 0 < density)
    (rate_pos : 0 < twoStepRate density viscosity step)
    (steps : ∀ n, (grid.withInertia
      (twoStepInertia density (twoStepRate density viscosity step) true)
      (twoStepInertia_nonneg density rate_pos.le true)).IsFlow
      (fun i => twoStepInherited density viscosity (twoStepRate density viscosity step) true
        (u n i) (u (n + 1) i) 0 0) (u (n + 2)) (q n)) (n : ℕ) :
    twoStepEnergy 1 (u n) (u (n + 1)) ≤ twoStepEnergy 1 (u 0) (u 1) := by
  have inertia := twoStepInertia_eq_stepInertia has_density
    (twoStepRate density viscosity step) true
  have inherits : ∀ k, (fun i => twoStepInherited density viscosity
      (twoStepRate density viscosity step) true (u k i) (u (k + 1) i) 0 0)
        = inheritedField true (twoStepRate density viscosity step) (density / viscosity)
          (u (k + 1)) (u k) 0 0 :=
    fun k => twoStepInherited_field_eq density viscosity _ true (u k) (u (k + 1)) 0 0
  exact StaggeredGrid.twoStepEnergy_le_first_of_isFlow rate_pos
    (fun k => by simpa only [inertia, inherits k] using steps k) n

end StaggeredGrid

end Flow.Kernels

end MicroSimulator

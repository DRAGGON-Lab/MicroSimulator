# The projected step contracts

**Kind:** proof. **Size:** medium.

## Claim

The contact solve repeats one step: move every multiplier against its gap by a length `a`, and hold it to its bounds. `ProjectedStep` proves that the points this step leaves where they are, are exactly the solutions of the contact problem, and `Complementarity` proves that a solution exists and is unique. Neither says that repeating the step gets there.

This package proves that it does, at a stated rate, for a problem whose bounds are finite. Let the gap be a field `F` on the multipliers that is strongly monotone with constant `m` and Lipschitz with constant `L`: for a contact problem with springs these are the least compliance and the size of the operator. Then the step multiplies the squared distance between any two points by at most

  `1 - 2 a m + a² L²`,

because holding to a box brings no two points farther apart, and the step before the holding is the damped step of `Descent`. The factor is below one for `a L² < 2 m`. So the iterates approach the solution geometrically, and there is at most one.

A row whose bound is infinite is a row that bound never holds, and the same argument covers it; this package states the finite case, and the extension to `EReal` bounds is left.

## Engine source

The projected step of the contact solve, with the row residual that stops it: `contact_projected` in

* `cpp/cuda/kernels/contact_solve.cuh`
* `cpp/metal/kernels/contact_solve.metal`

and its CPU counterpart in `cpp/core/contact_solver.hpp`, whose name is to be found with `grep -n "projected" cpp/core/contact_solver.hpp` and given in the module docstring. The engine's solve chooses the length of each step by the Barzilai-Borwein rule, from the last change in the multipliers and the gaps; this package is about a step of fixed length, and its docstring says so.

## Statement

The module `MicroSimulator/Scheme/Solve/ProjectedDescent.lean`. Every `sorry` is to be replaced by a proof, the title docstring is to be written out as STYLE.md asks, and nothing else in a signature changes.

```lean
module

public import MicroSimulator.Scheme.Solve.Descent /- the damped step -/

/-! # The projected step contracts -/

@[expose] public section

open Matrix

namespace MicroSimulator

variable {ι : Type*} [Fintype ι] {lower upper : ι → ℝ} {F : (ι → ℝ) → ι → ℝ} {a m L : ℝ}

/-- **The projection onto a box**: each coordinate held to `[lower i, upper i]`. -/
noncomputable def boxProjection (lower upper : ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => max (lower i) (min (upper i) (x i))

/-- **The projected step** of length `a` against the field `F`, `P (g - a F g)`. -/
noncomputable def boxStep (lower upper : ι → ℝ) (F : (ι → ℝ) → ι → ℝ) (a : ℝ) (g : ι → ℝ) :
    ι → ℝ :=
  boxProjection lower upper (g - a • F g)

omit [Fintype ι] in
/-- Holding a coordinate to an interval brings two values no farther apart. -/
theorem sq_boxProjection_sub_le (x y : ι → ℝ) (i : ι) :
    (boxProjection lower upper x i - boxProjection lower upper y i) ^ 2 ≤ (x i - y i) ^ 2 := by
  sorry

/-- **The projection onto a box brings two points no farther apart.** -/
theorem boxProjection_nonexpansive (x y : ι → ℝ) :
    (boxProjection lower upper x - boxProjection lower upper y) ⬝ᵥ
        (boxProjection lower upper x - boxProjection lower upper y) ≤
      (x - y) ⬝ᵥ (x - y) := by
  sorry

/-- **The projected step contracts.** For a field that is strongly monotone with constant `m`
and Lipschitz with constant `L`, the step of length `a ≥ 0` multiplies the squared distance
between two points by at most `1 - 2 a m + a² L²`. -/
theorem boxStep_contracts (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (g g' : ι → ℝ) :
    (boxStep lower upper F a g - boxStep lower upper F a g') ⬝ᵥ
        (boxStep lower upper F a g - boxStep lower upper F a g') ≤
      (1 - 2 * a * m + a ^ 2 * L ^ 2) * ((g - g') ⬝ᵥ (g - g')) := by
  sorry

/-- **The iterates approach a point the step leaves where it is**, by the factor
`1 - 2 a m + a² L²` at every step. -/
theorem iterate_boxStep_le (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (factor_nonneg : 0 ≤ 1 - 2 * a * m + a ^ 2 * L ^ 2) {rest : ι → ℝ}
    (fixed : boxStep lower upper F a rest = rest) (g : ι → ℝ) (n : ℕ) :
    ((boxStep lower upper F a)^[n] g - rest) ⬝ᵥ ((boxStep lower upper F a)^[n] g - rest) ≤
      (1 - 2 * a * m + a ^ 2 * L ^ 2) ^ n * ((g - rest) ⬝ᵥ (g - rest)) := by
  sorry

/-- **A short enough step has a factor below one**: `a L² < 2 m` suffices. -/
theorem boxStep_factor_lt_one (a_pos : 0 < a) (short : a * L ^ 2 < 2 * m) :
    1 - 2 * a * m + a ^ 2 * L ^ 2 < 1 := by
  sorry

/-- **The step leaves at most one point where it is**, when its factor is below one. -/
theorem boxStep_fixed_unique (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (factor_lt_one : 1 - 2 * a * m + a ^ 2 * L ^ 2 < 1) {rest rest' : ι → ℝ}
    (fixed : boxStep lower upper F a rest = rest)
    (fixed' : boxStep lower upper F a rest' = rest') : rest = rest' := by
  sorry

end MicroSimulator
```

## Acceptance

The file `MicroSimulatorTest/ProjectedDescent.lean`, verbatim:

```lean
import MicroSimulator.Scheme.Solve.ProjectedDescent

/-!
# Use of the projected step

Each statement about the projected step, at the type the roadmap gave it.
-/

open MicroSimulator Matrix

variable {ι : Type*} [Fintype ι] {lower upper : ι → ℝ} {F : (ι → ℝ) → ι → ℝ} {a m L : ℝ}

example (x y : ι → ℝ) (i : ι) :
    (boxProjection lower upper x i - boxProjection lower upper y i) ^ 2 ≤ (x i - y i) ^ 2 :=
  sq_boxProjection_sub_le x y i

example (x y : ι → ℝ) :
    (boxProjection lower upper x - boxProjection lower upper y) ⬝ᵥ
        (boxProjection lower upper x - boxProjection lower upper y) ≤
      (x - y) ⬝ᵥ (x - y) :=
  boxProjection_nonexpansive x y

example (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (g g' : ι → ℝ) :
    (boxStep lower upper F a g - boxStep lower upper F a g') ⬝ᵥ
        (boxStep lower upper F a g - boxStep lower upper F a g') ≤
      (1 - 2 * a * m + a ^ 2 * L ^ 2) * ((g - g') ⬝ᵥ (g - g')) :=
  boxStep_contracts a_nonneg monotone lipschitz g g'

example (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (factor_nonneg : 0 ≤ 1 - 2 * a * m + a ^ 2 * L ^ 2) {rest : ι → ℝ}
    (fixed : boxStep lower upper F a rest = rest) (g : ι → ℝ) (n : ℕ) :
    ((boxStep lower upper F a)^[n] g - rest) ⬝ᵥ ((boxStep lower upper F a)^[n] g - rest) ≤
      (1 - 2 * a * m + a ^ 2 * L ^ 2) ^ n * ((g - rest) ⬝ᵥ (g - rest)) :=
  iterate_boxStep_le a_nonneg monotone lipschitz factor_nonneg fixed g n

example (a_pos : 0 < a) (short : a * L ^ 2 < 2 * m) : 1 - 2 * a * m + a ^ 2 * L ^ 2 < 1 :=
  boxStep_factor_lt_one a_pos short

example (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (factor_lt_one : 1 - 2 * a * m + a ^ 2 * L ^ 2 < 1) {rest rest' : ι → ℝ}
    (fixed : boxStep lower upper F a rest = rest)
    (fixed' : boxStep lower upper F a rest' = rest') : rest = rest' :=
  boxStep_fixed_unique a_nonneg monotone lipschitz factor_lt_one fixed fixed'
```

## Builds on

* `Scheme/Solve/Descent`: `damped_step_contracts` is the same expansion for a linear field, and its proof is the model for the step before the holding.
* `Scheme/Contact/SurfaceDistance`: `sq_sub_held_le` is a neighbour of the one-coordinate lemma needed here.
* `Scheme/Contact/ProjectedStep`: `contactBounded` and `contactProjected` are the engine's step with `EReal` bounds; nothing here depends on them.

## Approach

* `sq_boxProjection_sub_le`: cases on where each of the two values lies relative to the two bounds; `max` and `min` unfold with `le_total`, and each case is `nlinarith`. It holds whether or not `lower i ≤ upper i`.
* `boxProjection_nonexpansive`: sum the coordinate lemma; a dot product of a vector with itself is the sum of squares.
* `boxStep_contracts`: nonexpansiveness, then expand `((g - g') - a • (F g - F g'))` dotted with itself as `|d|² - 2a d·ΔF + a² |ΔF|²` and use the two hypotheses, each multiplied by a factor that is not negative.
* `iterate_boxStep_le`: induction with `Function.iterate_succ_apply'`, rewriting `rest` as the step of `rest`.
* `boxStep_fixed_unique`: the distance `X` between the two satisfies `X ≤ ρ X` with `ρ < 1` and `X ≥ 0`, so `X = 0`, and a vector whose dot product with itself is zero is zero (`dotProduct_self_eq_zero`).

## Owns

* `MicroSimulator/Scheme/Solve/ProjectedDescent.lean`
* `MicroSimulatorTest/ProjectedDescent.lean`

## Risk

Low for the proofs. Report how the solve chooses and safeguards its step length, since the rate proved here is that of a fixed length.

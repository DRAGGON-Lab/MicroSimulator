module

public import MicroSimulator.Scheme.Solve.Descent /- the damped step -/
public import Mathlib.Algebra.Order.Group.MinMax /- |max a c - max b c| ≤ |a - b| -/
public import Mathlib.LinearAlgebra.Matrix.DotProduct /- dotProduct_self_eq_zero -/
public import Mathlib.Logic.Function.Iterate /- Function.iterate_succ_apply' -/

/-!
# The projected step contracts

The contact solve repeats one step: every multiplier is moved against its gap by a length `a`
and then held to its bounds. `ProjectedStep` shows that the points this step leaves where they
are, are the solutions of the contact problem, and `Complementarity` that a solution exists and
is unique. This module says that repeating the step reaches it, and how fast, for a step of
fixed length and bounds that are finite.

Write `P` for the *projection onto the box* of the bounds, which holds each coordinate to
`[lower i, upper i]`, and `F` for the field that gives every row its gap. The *projected step*
is

    `g ↦ P (g - a F g)`.

Two facts make it a contraction.

* *Holding to a box brings no two points farther apart.* In one coordinate,
  `|max l (min u x) - max l (min u y)| ≤ |x - y|`, since neither a `min` nor a `max` with a
  fixed value separates two numbers. Summing the squares over the coordinates gives
  `|P x - P y|² ≤ |x - y|²`. Nothing is asked of the bounds: the inequality holds for a row
  whose lower bound exceeds its upper one.

* *The step before the holding contracts.* Let `F` be *strongly monotone* with constant `m` and
  *Lipschitz* with constant `L`,

    `m |x - y|² ≤ (x - y) · (F x - F y)` and `|F x - F y|² ≤ L² |x - y|²`.

  With `d = g - g'` and `ΔF = F g - F g'`,

    `|d - a ΔF|² = |d|² - 2 a (d · ΔF) + a² |ΔF|² ≤ (1 - 2 a m + a² L²) |d|²`

  for `a ≥ 0`. This is the expansion of `damped_step_contracts` in `Descent`, for a field that
  need not be linear.

So the step multiplies the squared distance between any two points by at most
`1 - 2 a m + a² L²`, which is below one for `0 < a` and `a L² < 2 m`. The iterates therefore
approach a point the step leaves where it is by that factor at every step, and there is at
most one such point. This is the classical rate of the projection method for a strongly
monotone variational inequality (Facchinei and Pang 2003). For a contact problem with springs
the gap is affine in the multipliers, `m` is the least compliance, and `L` is the size of the
operator.

A row whose bound is infinite is a row that bound never holds, and the same argument covers it.
The bounds here are real numbers, where `ProjectedStep` states the engine's step with `EReal`
bounds; the step is `P (g - a F g)` with `P` written as `max` and `min`, which agrees with the
engine's comparisons whenever `lower i ≤ upper i`.

The engine takes this step for one row as `contact_projected`, in
`cpp/cpu/kernels/contact_solve.hpp`, `cpp/cuda/kernels/contact_solve.cuh`, and
`cpp/metal/kernels/contact_solve.metal`. It does not keep one length: `contact_record_step`, in
the same files, sets the length of the next step from the sums of the last. The first length is
the reciprocal of a bound on the diagonal of the system. The two lengths of Barzilai and Borwein
(1988) then alternate, and a step whose sums give no positive finite length keeps the length it
had. A solve that is still running after `contact_accelerate_after` iterations takes the
reciprocal of the largest curvature it has measured, with the extrapolation of Nesterov (1983)
between steps, restarted when a step and the change before it disagree. The rate proved here
is that of a fixed length, and says nothing of a length that changes from step to step.
-/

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
  have held_below : |max (lower i) (min (upper i) (x i)) - max (lower i) (min (upper i) (y i))| ≤
      |min (upper i) (x i) - min (upper i) (y i)| := by
    rw [max_comm (lower i), max_comm (lower i)]
    exact abs_max_sub_max_le_abs _ _ _
  have held_above : |min (upper i) (x i) - min (upper i) (y i)| ≤ |x i - y i| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x i - y i))]
      using abs_min_sub_min_le_max (upper i) (x i) (upper i) (y i)
  exact sq_le_sq.mpr (held_below.trans held_above)

/-- **The projection onto a box brings two points no farther apart.** -/
theorem boxProjection_nonexpansive (x y : ι → ℝ) :
    (boxProjection lower upper x - boxProjection lower upper y) ⬝ᵥ
        (boxProjection lower upper x - boxProjection lower upper y) ≤
      (x - y) ⬝ᵥ (x - y) := by
  unfold dotProduct
  refine Finset.sum_le_sum fun i _ => ?_
  have coordinate := sq_boxProjection_sub_le (lower := lower) (upper := upper) x y i
  simpa only [Pi.sub_apply, sq] using coordinate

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
  have held := boxProjection_nonexpansive (lower := lower) (upper := upper)
    (g - a • F g) (g' - a • F g')
  have regrouped : g - a • F g - (g' - a • F g') = (g - g') - a • (F g - F g') := by
    rw [smul_sub]
    abel
  have expanded : ((g - g') - a • (F g - F g')) ⬝ᵥ ((g - g') - a • (F g - F g')) =
      (g - g') ⬝ᵥ (g - g') - 2 * a * ((g - g') ⬝ᵥ (F g - F g')) +
        a ^ 2 * ((F g - F g') ⬝ᵥ (F g - F g')) := by
    simp only [sub_dotProduct (g - g'), dotProduct_sub _ (g - g'), smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (F g - F g') (g - g')]
    ring
  have below := mul_le_mul_of_nonneg_left (monotone g g') a_nonneg
  have above := mul_le_mul_of_nonneg_left (lipschitz g g') (sq_nonneg a)
  rw [regrouped, expanded] at held
  unfold boxStep
  nlinarith

/-- **The iterates approach a point the step leaves where it is**, by the factor
`1 - 2 a m + a² L²` at every step. -/
theorem iterate_boxStep_le (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (factor_nonneg : 0 ≤ 1 - 2 * a * m + a ^ 2 * L ^ 2) {rest : ι → ℝ}
    (fixed : boxStep lower upper F a rest = rest) (g : ι → ℝ) (n : ℕ) :
    ((boxStep lower upper F a)^[n] g - rest) ⬝ᵥ ((boxStep lower upper F a)^[n] g - rest) ≤
      (1 - 2 * a * m + a ^ 2 * L ^ 2) ^ n * ((g - rest) ⬝ᵥ (g - rest)) := by
  induction n with
  | zero => simp
  | succ n so_far =>
    have stepped := boxStep_contracts (lower := lower) (upper := upper) a_nonneg monotone
      lipschitz ((boxStep lower upper F a)^[n] g) rest
    rw [fixed] at stepped
    have carried := mul_le_mul_of_nonneg_left so_far factor_nonneg
    rw [Function.iterate_succ_apply', pow_succ']
    linarith [mul_assoc (1 - 2 * a * m + a ^ 2 * L ^ 2) ((1 - 2 * a * m + a ^ 2 * L ^ 2) ^ n)
      ((g - rest) ⬝ᵥ (g - rest))]

/-- **A short enough step has a factor below one**: `a L² < 2 m` suffices. -/
theorem boxStep_factor_lt_one (a_pos : 0 < a) (short : a * L ^ 2 < 2 * m) :
    1 - 2 * a * m + a ^ 2 * L ^ 2 < 1 := by
  have scaled := mul_lt_mul_of_pos_left short a_pos
  nlinarith

/-- **The step leaves at most one point where it is**, when its factor is below one. -/
theorem boxStep_fixed_unique (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (factor_lt_one : 1 - 2 * a * m + a ^ 2 * L ^ 2 < 1) {rest rest' : ι → ℝ}
    (fixed : boxStep lower upper F a rest = rest)
    (fixed' : boxStep lower upper F a rest' = rest') : rest = rest' := by
  have stepped := boxStep_contracts (lower := lower) (upper := upper) a_nonneg monotone
    lipschitz rest rest'
  rw [fixed, fixed'] at stepped
  have apart_nonneg : 0 ≤ (rest - rest') ⬝ᵥ (rest - rest') :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have together : (rest - rest') ⬝ᵥ (rest - rest') = 0 := by nlinarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp together)

end MicroSimulator

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval /- unitInterval -/
public import Mathlib.Probability.CDF /- cdf -/
public import Mathlib.Probability.Distributions.Gaussian.Real /- gaussianReal -/

/-!
# Distributions

A model states a random quantity as a *distribution*: a constant, an even spread between two
numbers, or a normal one about a mean. Each may state bounds, and a draw outside them takes the
bound.

A draw is made from a number `u` that is spread evenly between zero and one. The normal distribution
is reached through its *quantile*, the least `x` that a normal quantity stays below with the
probability `u`.
-/

@[expose] public section

open ProbabilityTheory

namespace MicroSimulator

/-- **How a random quantity is spread.** -/
inductive Spread where
  /-- always the same value -/
  | constant (value : ℚ)
  /-- evenly between two values -/
  | uniform (lower upper : ℚ)
  /-- normally about a mean -/
  | normal (mean : ℚ) (deviation : ℚ≥0)

/-- **Distributions**, with the bounds that a draw is held to. -/
structure Distribution where
  /-- how the quantity is spread -/
  spread : Spread
  /-- what a draw is never below -/
  minimum : Option ℚ := none
  /-- what a draw is never above -/
  maximum : Option ℚ := none

/-- **The normal quantile**: the least number that a normal quantity of mean zero and deviation one
stays below with the probability `u`. -/
noncomputable def normalQuantile (u : unitInterval) : ℝ :=
  sInf {x | (u : ℝ) ≤ cdf (gaussianReal 0 1) x}

/-- The value of a spread for the number `u`. -/
noncomputable def Spread.sample (u : unitInterval) : Spread → ℝ
  | constant value => value
  | uniform lower upper => lower + (upper - lower) * u
  | normal mean deviation => mean + (deviation : ℚ) * normalQuantile u

namespace Distribution

/-- **A draw** from a distribution, for the number `u`. -/
noncomputable def sample (distribution : Distribution) (u : unitInterval) : ℝ :=
  let raised := distribution.minimum.elim (distribution.spread.sample u) fun low =>
    max (distribution.spread.sample u) low
  distribution.maximum.elim raised fun high => min raised high

/-- What no value of a spread is below, if there is such a number. -/
def _root_.MicroSimulator.Spread.least : Spread → Option ℚ
  | .constant value => some value
  | .uniform lower upper => some (min lower upper)
  | .normal mean deviation => if deviation = 0 then some mean else none

/-- What no value of a spread is above, if there is such a number. -/
def _root_.MicroSimulator.Spread.greatest : Spread → Option ℚ
  | .constant value => some value
  | .uniform lower upper => some (max lower upper)
  | .normal mean deviation => if deviation = 0 then some mean else none

/-- **What no draw is below**, if there is such a number. -/
def least (distribution : Distribution) : Option ℚ :=
  let raised := match distribution.spread.least, distribution.minimum with
    | some a, some b => some (max a b)
    | some a, none => some a
    | none, b => b
  match raised, distribution.maximum with
    | some a, some b => some (min a b)
    | a, _ => a

/-- **What no draw is above**, if there is such a number. -/
def greatest (distribution : Distribution) : Option ℚ :=
  let raised := match distribution.spread.greatest, distribution.minimum with
    | some a, some b => some (max a b)
    | _, _ => distribution.spread.greatest
  match raised, distribution.maximum with
    | some a, some b => some (min a b)
    | none, b => b
    | a, none => a

/-- No value of a spread is below its least. -/
theorem _root_.MicroSimulator.Spread.least_le_sample {spread : Spread} {low : ℚ}
    (least : spread.least = some low) (u : unitInterval) : (low : ℝ) ≤ spread.sample u := by
  cases spread with
  | constant value =>
    obtain rfl := Option.some.inj least
    exact le_rfl
  | uniform lower upper =>
    obtain rfl := Option.some.inj least
    have u_nonneg := u.2.1
    have u_le_one := u.2.2
    simp only [Spread.sample, Rat.cast_min]
    rcases le_total (lower : ℝ) upper with ordered | ordered
    · rw [min_eq_left ordered]
      nlinarith
    · rw [min_eq_right ordered]
      nlinarith
  | normal mean deviation =>
    simp only [Spread.least] at least
    split_ifs at least with still
    obtain rfl := Option.some.inj least
    simp [Spread.sample, still]

/-- **No draw is below the least** of its distribution. -/
theorem least_le_sample {distribution : Distribution} {low : ℚ}
    (least : distribution.least = some low) (u : unitInterval) :
    (low : ℝ) ≤ distribution.sample u := by
  obtain ⟨spread, minimum, maximum⟩ := distribution
  have bound := fun low (h : spread.least = some low) => Spread.least_le_sample h u
  rcases h : spread.least with _ | a <;> rcases minimum with _ | b <;>
    rcases maximum with _ | c <;>
    simp only [Distribution.least, h, Option.some.injEq, reduceCtorEq] at least <;> subst least <;>
    simp only [sample, Option.elim, Rat.cast_min, Rat.cast_max]
  · exact le_max_right _ _
  · exact min_le_min (le_max_right _ _) le_rfl
  · exact bound a h
  · exact min_le_min (bound a h) le_rfl
  · exact max_le_max (bound a h) le_rfl
  · exact min_le_min (max_le_max (bound a h) le_rfl) le_rfl

/-- No value of a spread is above its greatest. -/
theorem _root_.MicroSimulator.Spread.sample_le_greatest {spread : Spread} {high : ℚ}
    (greatest : spread.greatest = some high) (u : unitInterval) : spread.sample u ≤ high := by
  cases spread with
  | constant value =>
    obtain rfl := Option.some.inj greatest
    exact le_rfl
  | uniform lower upper =>
    obtain rfl := Option.some.inj greatest
    have u_nonneg := u.2.1
    have u_le_one := u.2.2
    simp only [Spread.sample, Rat.cast_max]
    rcases le_total (lower : ℝ) upper with ordered | ordered
    · rw [max_eq_right ordered]
      nlinarith
    · rw [max_eq_left ordered]
      nlinarith
  | normal mean deviation =>
    simp only [Spread.greatest] at greatest
    split_ifs at greatest with still
    obtain rfl := Option.some.inj greatest
    simp [Spread.sample, still]

/-- **No draw is above the greatest** of its distribution. -/
theorem sample_le_greatest {distribution : Distribution} {high : ℚ}
    (greatest : distribution.greatest = some high) (u : unitInterval) :
    distribution.sample u ≤ high := by
  obtain ⟨spread, minimum, maximum⟩ := distribution
  have bound := fun high (h : spread.greatest = some high) => Spread.sample_le_greatest h u
  rcases h : spread.greatest with _ | a <;> rcases minimum with _ | b <;>
    rcases maximum with _ | c <;>
    simp only [Distribution.greatest, h, Option.some.injEq, reduceCtorEq] at greatest <;>
    subst greatest <;>
    simp only [sample, Option.elim, Rat.cast_min, Rat.cast_max]
  · exact min_le_right _ _
  · exact min_le_right _ _
  · exact bound a h
  · exact min_le_min (bound a h) le_rfl
  · exact max_le_max (bound a h) le_rfl
  · exact min_le_min (max_le_max (bound a h) le_rfl) le_rfl

end Distribution

end MicroSimulator

module

public import MicroSimulator.Model.Contact.Complementarity /- ContactProblem, IsSolution, gap -/

/-!
# The projected step and the residual of a row

The contact solve of the engine minimizes the energy of `Complementarity` by projected gradient
descent. Two functions of one row carry the whole method, and this module states them as the
engine computes them, with a bound that may be infinite.

A multiplier is *held to its bounds* by

  `bounded(v) = v` if `lower < v < upper`,  `upper` if `v ≥ upper`,  `lower` if `v ≤ lower`.

The *projected step* of length `a` moves a multiplier `g_j` against its gap and holds the result
to the bounds,

  `projected(g_j) = bounded(g_j - a · gap_j)`.

The *residual* of a row measures how far it is from the conditions of a solution:

* `|gap_j|` for a multiplier strictly between its bounds, which needs a zero gap;
* `max(gap_j, 0)` for a multiplier at its upper bound, which needs a gap that is not positive;
* `max(-gap_j, 0)` for a multiplier at its lower bound, which needs a gap that is not negative;
* `0` for a row whose bounds coincide, which has no condition to meet.

Two theorems say that these compute what `Complementarity` defines. Within the bounds, a
multiplier solves the problem exactly when every row's residual is zero, so the largest residual
is a sound test for stopping. And a multiplier solves the problem exactly when the projected
step, of any positive length, leaves every row where it is: the iteration rests at solutions and
nowhere else.
-/

@[expose] public section

namespace MicroSimulator

/-- **A multiplier held to its row's bounds.** The engine computes it as `contact_bounded`, in
`cpp/cpu/kernels/contact_solve.hpp`, `cpp/cuda/kernels/contact_solve.cuh`, and
`cpp/metal/kernels/contact_solve.metal`. -/
noncomputable def contactBounded (value : ℝ) (lower upper : EReal) : EReal :=
  if lower < value then (if value < upper then value else upper) else lower

/-- **The projected step** of a row: its multiplier moved against its gap by `length` and held
to its bounds. The engine computes it as `contact_projected`, in the files of
`contactBounded`. -/
noncomputable def contactProjected (multiplier gap length : ℝ) (lower upper : EReal) : EReal :=
  contactBounded (-length * gap + multiplier) lower upper

/-- **The residual of a row**: how far it is from the conditions of a solution. The engine
computes it as `contact_row_residual`, in the files of `contactBounded`, where a multiplier or
gap that is not finite gives an infinite residual. -/
noncomputable def contactRowResidual (multiplier gap : ℝ) (lower upper : EReal) : ℝ :=
  if lower < multiplier then (if multiplier < upper then |gap| else max gap 0)
  else if lower < upper then max (-gap) 0
  else 0

variable {multiplier gap length : ℝ} {lower upper : EReal}

/-- A residual is not negative. -/
theorem contactRowResidual_nonneg : 0 ≤ contactRowResidual multiplier gap lower upper := by
  unfold contactRowResidual
  split_ifs
  · exact abs_nonneg gap
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_rfl

/-- **A residual of zero is the conditions of a solution.** For a multiplier at or above its
lower bound, the residual vanishes exactly when the gap is at least zero unless the row is at its
upper bound, and at most zero unless it is at its lower bound. -/
theorem contactRowResidual_eq_zero_iff (lower_le : lower ≤ multiplier) :
    contactRowResidual multiplier gap lower upper = 0 ↔
      (multiplier < upper → 0 ≤ gap) ∧ (lower < multiplier → gap ≤ 0) := by
  unfold contactRowResidual
  split_ifs with above_lower below_upper bounds_apart
  · rw [abs_eq_zero]
    constructor
    · intro gap_zero
      exact ⟨fun _ => gap_zero.ge, fun _ => gap_zero.le⟩
    · rintro ⟨gap_nonneg, gap_nonpos⟩
      exact le_antisymm (gap_nonpos above_lower) (gap_nonneg below_upper)
  · rw [max_eq_right_iff]
    constructor
    · intro gap_nonpos
      exact ⟨fun below => absurd below below_upper, fun _ => gap_nonpos⟩
    · rintro ⟨-, gap_nonpos⟩
      exact gap_nonpos above_lower
  · have at_lower : (multiplier : EReal) = lower :=
      le_antisymm (not_lt.mp above_lower) lower_le
    rw [max_eq_right_iff, neg_nonpos]
    constructor
    · intro gap_nonneg
      exact ⟨fun _ => gap_nonneg, fun above => absurd above above_lower⟩
    · rintro ⟨gap_nonneg, -⟩
      exact gap_nonneg (at_lower ▸ bounds_apart)
  · have at_lower : (multiplier : EReal) = lower :=
      le_antisymm (not_lt.mp above_lower) lower_le
    constructor
    · intro _
      refine ⟨fun below => ?_, fun above => absurd above above_lower⟩
      exact absurd (at_lower ▸ below) bounds_apart
    · intro _
      rfl

/-- **A row rests under the projected step exactly at the conditions of a solution.** For a step
of positive length and bounds in order, the step leaves a multiplier where it is exactly when the
multiplier is within its bounds and its gap meets the two conditions. -/
theorem contactProjected_eq_self_iff (length_pos : 0 < length) (bounds : lower ≤ upper) :
    contactProjected multiplier gap length lower upper = multiplier ↔
      (lower ≤ multiplier ∧ multiplier ≤ upper) ∧
        (multiplier < upper → 0 ≤ gap) ∧ (lower < multiplier → gap ≤ 0) := by
  unfold contactProjected contactBounded
  set value := -length * gap + multiplier with value_def
  constructor
  · intro rests
    split_ifs at rests with above_lower below_upper
    · have same : value = multiplier := EReal.coe_eq_coe_iff.mp rests
      have gap_zero : gap = 0 := by
        have product_zero : length * gap = 0 := by linarith
        exact (mul_eq_zero.mp product_zero).resolve_left length_pos.ne'
      rw [same] at above_lower below_upper
      exact ⟨⟨above_lower.le, below_upper.le⟩, fun _ => gap_zero.ge, fun _ => gap_zero.le⟩
    · have value_ge : (multiplier : EReal) ≤ value := rests ▸ not_lt.mp below_upper
      have gap_nonpos : gap ≤ 0 := by
        have moved : multiplier ≤ value := EReal.coe_le_coe_iff.mp value_ge
        nlinarith
      refine ⟨⟨rests ▸ bounds, rests.ge⟩, fun below => ?_, fun _ => gap_nonpos⟩
      exact absurd below (not_lt.mpr rests.le)
    · have value_le : (value : EReal) ≤ multiplier := rests ▸ not_lt.mp above_lower
      have gap_nonneg : 0 ≤ gap := by
        have moved : value ≤ multiplier := EReal.coe_le_coe_iff.mp value_le
        nlinarith
      refine ⟨⟨rests.le, rests ▸ bounds⟩, fun _ => gap_nonneg, fun above => ?_⟩
      exact absurd above (not_lt.mpr rests.ge)
  · rintro ⟨⟨lower_le, le_upper⟩, gap_nonneg, gap_nonpos⟩
    rcases lt_trichotomy gap 0 with gap_neg | gap_zero | gap_pos
    · have at_upper : upper = multiplier := by
        by_contra not_at_upper
        have below : (multiplier : EReal) < upper := lt_of_le_of_ne le_upper (Ne.symm not_at_upper)
        linarith [gap_nonneg below]
      have value_gt : multiplier < value := by nlinarith
      have above_lower : lower < value :=
        lower_le.trans_lt (EReal.coe_lt_coe_iff.mpr value_gt)
      have not_below : ¬ (value : EReal) < upper := by
        rw [at_upper]
        exact not_lt.mpr (EReal.coe_le_coe_iff.mpr value_gt.le)
      simp only [above_lower, not_below, ↓reduceIte]
      exact at_upper
    · have same : value = multiplier := by
        rw [value_def, gap_zero]
        ring
      rw [same]
      split_ifs with above_lower below_upper
      · rfl
      · exact le_antisymm (not_lt.mp below_upper) le_upper
      · exact le_antisymm lower_le (not_lt.mp above_lower)
    · have at_lower : lower = multiplier := by
        by_contra not_at_lower
        have above : lower < (multiplier : EReal) := lt_of_le_of_ne lower_le not_at_lower
        linarith [gap_nonpos above]
      have value_lt : value < multiplier := by nlinarith
      have not_above : ¬ lower < (value : EReal) := by
        rw [at_lower]
        exact not_lt.mpr (EReal.coe_le_coe_iff.mpr value_lt.le)
      simp only [not_above, ↓reduceIte]
      exact at_lower

namespace ContactProblem

variable {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ] [DecidableEq ν]
  {problem : ContactProblem ι ν κ} {g : ι → ℝ}

/-- The bounds of every row are in order. -/
theorem lower_le_upper (j : ι) : problem.lower j ≤ problem.upper j := by
  obtain ⟨g₀, within₀⟩ := problem.within_bounds
  exact (within₀ j).1.trans (within₀ j).2

/-- **Zero residuals are a solution.** Within the bounds, a multiplier solves the problem exactly
when the residual of every row is zero. -/
theorem isSolution_iff_residual_eq_zero (within : g ∈ problem.feasible) :
    problem.IsSolution g ↔
      ∀ j, contactRowResidual (g j) (problem.gap g j) (problem.lower j) (problem.upper j) = 0 := by
  constructor
  · intro solution j
    exact (contactRowResidual_eq_zero_iff (within j).1).mpr
      ⟨solution.gap_nonneg j, solution.gap_nonpos j⟩
  · intro residuals
    have rows := fun j =>
      (contactRowResidual_eq_zero_iff (within j).1).mp (residuals j)
    exact { within := within, gap_nonneg := fun j => (rows j).1, gap_nonpos := fun j => (rows j).2 }

/-- **The projected step rests exactly at solutions.** A multiplier solves the problem exactly
when the projected step, of any positive length, leaves every row where it is. -/
theorem isSolution_iff_fixedPoint {length : ℝ} (length_pos : 0 < length) :
    problem.IsSolution g ↔
      ∀ j, contactProjected (g j) (problem.gap g j) length (problem.lower j) (problem.upper j) =
        g j := by
  constructor
  · intro solution j
    exact (contactProjected_eq_self_iff length_pos (lower_le_upper j)).mpr
      ⟨solution.within j, solution.gap_nonneg j, solution.gap_nonpos j⟩
  · intro rests
    have rows := fun j =>
      (contactProjected_eq_self_iff length_pos (lower_le_upper j)).mp (rests j)
    exact { within := fun j => (rows j).1, gap_nonneg := fun j => (rows j).2.1,
            gap_nonpos := fun j => (rows j).2.2 }

end ContactProblem

end MicroSimulator

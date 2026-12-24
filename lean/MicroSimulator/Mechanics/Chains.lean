module

public import MicroSimulator.Cells.Division /- Division -/
public import MicroSimulator.Mechanics.Contact.Problem.Rows /- jointRow -/

/-!
# Chains

Many bacteria stay joined after they divide, and grow into chains and filaments. The two daughters
of a division touch at one point, the upper tip of the first and the lower tip of the second
(`Division.upperTip_first_eq_lowerTip_second`), and a *joint* goes on holding these tips together.
It starts closed (`Division.jointGap_eq_zero`), so a division puts no force in a chain.

## The order of a chain

A joint runs from the upper tip of one cell to the lower tip of the next. When a cell of a chain
divides, its lower tip is that of its first daughter and its upper tip that of the second
(`Division.lowerTip_first`, `Division.upperTip_second`). So the first daughter takes the joint to
the cell before, the second takes the joint to the cell after, neither joint opens, and the new
joint between the two keeps the chain in order.

## Bending

A joint holds points and carries no torque, but a chain does not fold freely at it. Let the tips of
two cells of radius `r` and axes `p` and `p'` meet. The ends of their centerlines lie `r` behind and
`r` ahead of that point, so the distance `d` between them satisfies

  `d² = 2r² (1 + ⟪p, p'⟫)`.

It is `2r` where the axes agree, when the caps just touch, and less wherever the chain bends, when
they overlap (`Chain.capDistance_lt`). The contact of the two caps therefore pushes against a bend,
the harder the sharper it is, and a chain has a stiffness that no constant of its own states.

## Strength

A joint is a spring along each axis of the contact problem (`jointRow`), and it holds through a
substep whatever force it carries. One that carried more than its strength lets go of the two cells
at the end of the step. In the coupled model it lets go at the instant at which its pull reaches the
strength, so no joint ever pulls harder than that (`JointLaw`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **What parts the tips of a joint**, from the upper tip of a cell to the lower tip of the
next. -/
noncomputable def jointGap (cell next : Rod) : ℝ³ := next.lowerTip - cell.upperTip

namespace Division

variable {parent : Rod} (division : Division parent)

/-- **The joint of a division starts closed.** -/
theorem jointGap_eq_zero : jointGap division.first division.second = 0 := by
  rw [jointGap, division.upperTip_first_eq_lowerTip_second, sub_self]

/-- **A division leaves the joint to the cell before as it was**, held by the first daughter. -/
theorem jointGap_first (before : Rod) :
    jointGap before division.first = jointGap before parent := by
  rw [jointGap, jointGap, division.lowerTip_first]

/-- **A division leaves the joint to the cell after as it was**, held by the second daughter. -/
theorem jointGap_second (after : Rod) : jointGap division.second after = jointGap parent after := by
  rw [jointGap, jointGap, division.upperTip_second]

end Division

namespace Chain

variable {cell next : Rod}

/-- **The vector between the caps of a closed joint**, from the upper end of the centerline of a
cell to the lower end of the next, is `r p + r' p'`. -/
theorem caps_eq (closed : jointGap cell next = 0) :
    (next.x - (next.l / 2) • next.p) - (cell.x + (cell.l / 2) • cell.p) =
      cell.r • cell.p + next.r • next.p := by
  have meet : next.x - ((next.l + 2 * next.r) / 2) • next.p =
      cell.x + ((cell.l + 2 * cell.r) / 2) • cell.p := sub_eq_zero.mp closed
  have place : next.x = cell.x + ((cell.l + 2 * cell.r) / 2) • cell.p
      + ((next.l + 2 * next.r) / 2) • next.p := sub_eq_iff_eq_add.mp meet
  rw [place]
  module

/-- **The distance between the caps of a closed joint**, `d² = 2r² (1 + ⟪p, p'⟫)`. -/
theorem capDistance_sq (closed : jointGap cell next = 0) (same : next.r = cell.r) :
    ‖(next.x - (next.l / 2) • next.p) - (cell.x + (cell.l / 2) • cell.p)‖ ^ 2 =
      2 * cell.r ^ 2 * (1 + ⟪cell.p, next.p⟫) := by
  rw [caps_eq closed, same, ← smul_add, norm_smul, mul_pow, norm_add_sq_real, cell.unit_p,
    next.unit_p, Real.norm_eq_abs, sq_abs]
  ring

/-- **A bend presses the caps into each other**: they are nearer than `2r` wherever the axes of the
two cells differ. -/
theorem capDistance_lt (closed : jointGap cell next = 0) (same : next.r = cell.r)
    (bends : cell.p ≠ next.p) :
    ‖(next.x - (next.l / 2) • next.p) - (cell.x + (cell.l / 2) • cell.p)‖ < 2 * cell.r := by
  have turned : ⟪cell.p, next.p⟫ < 1 := by
    have bound : 0 < ‖cell.p - next.p‖ ^ 2 := by
      have := norm_pos_iff.mpr (sub_ne_zero.mpr bends)
      positivity
    rw [norm_sub_sq_real, cell.unit_p, next.unit_p] at bound
    linarith
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith [cell.r_pos]) ?_
  rw [capDistance_sq closed same]
  nlinarith [sq_pos_of_pos cell.r_pos]

end Chain

end MicroSimulator

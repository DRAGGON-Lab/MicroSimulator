module

public import Mathlib.Algebra.BigOperators.Fin /- Fin.sum_univ_three -/
public import Mathlib.Algebra.Order.Star.Real /- the order of ℝ -/
public import Mathlib.LinearAlgebra.CrossProduct /- a ⨯₃ b -/
public import Mathlib.Tactic.FinCases /- fin_cases -/
public import Mathlib.Tactic.Linarith /- nlinarith -/

/-!
# The normal of a contact that has none

The normal of a contact is the unit vector from the point on one rod to the point on the other.
When the two points coincide there is no such vector, and the kernel falls back in turn on the
normal of the plane of the two axes, on the direction between the centers across the first
axis, and last, when the rods are collinear and concentric, on

  `a ⨯ e`,

for the first rod's unit axis `a` and the coordinate axis `e` least aligned with it. Each
fallback is normalized, which divides by its length, so the last one must never vanish.

It does not. The least of the three `|a_i|` of a unit vector has `a_i² ≤ 1/3`, and
`|a ⨯ e_i|² = 1 - a_i²`, so the vector that is normalized has length at least `√(2/3)`.

The engine computes this in `capsule_contact_normal`, in `cpp/cpu/kernels/cell_contacts.hpp`,
`cpp/cuda/kernels/cell_contacts.cuh`, and `cpp/metal/kernels/cell_contacts.metal`.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

variable {a : Fin 3 → ℝ} {i : Fin 3}

/-- **The least coordinate of a unit vector** has square at most a third. -/
theorem least_coordinate_sq_le (unit_a : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (least : ∀ j, |a i| ≤ |a j|) : a i ^ 2 ≤ 1 / 3 := by
  have first := sq_le_sq.mpr (least 0)
  have second := sq_le_sq.mpr (least 1)
  have third := sq_le_sq.mpr (least 2)
  linarith

/-- **The cross product with a coordinate axis** has squared length `1 - a_i²`. -/
theorem cross_single_sq (unit_a : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (i : Fin 3) :
    (a ⨯₃ Pi.single i 1) ⬝ᵥ (a ⨯₃ Pi.single i 1) = 1 - a i ^ 2 := by
  fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three] <;>
    linarith

/-- **The last fallback never vanishes.** The cross product of a unit axis with the coordinate
axis least aligned with it has squared length at least two thirds. -/
theorem two_thirds_le_cross_least (unit_a : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (least : ∀ j, |a i| ≤ |a j|) :
    2 / 3 ≤ (a ⨯₃ Pi.single i 1) ⬝ᵥ (a ⨯₃ Pi.single i 1) := by
  rw [cross_single_sq unit_a]
  have bound := least_coordinate_sq_le unit_a least
  linarith

end MicroSimulator

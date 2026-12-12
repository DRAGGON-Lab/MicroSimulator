import MicroSimulator

/-!
# The hypotheses can be met

A theorem whose hypotheses no case satisfies is true and says nothing. Each example here builds a
case that satisfies those of a main theorem.
-/

open MicroSimulator Matrix

/-! ## Cells -/

/-- A rod along the first axis, four radii long. -/
noncomputable def rod : Rod where
  x := 0
  p := EuclideanSpace.single 0 1
  l := 4
  r := 1
  unit_p := by simp
  l_nonneg := by norm_num
  r_pos := one_pos

/-- It has room to divide in the middle. -/
noncomputable example : Division rod where
  α := 1 / 2
  α_pos := by norm_num
  α_lt_one := by norm_num
  long_enough := by norm_num [rod]

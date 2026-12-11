import Numerics
import MicroSimulator

/-!
# Cells

The definitions of rods and division, used from outside the library the way a downstream file
would use them.
-/

open MicroSimulator Numerics

/-- A rod has a full length, a biomass, and two tips. -/
noncomputable example (rod : Rod) : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (rod.L, rod.B, rod.lowerTip, rod.upperTip)

/-- An equal division conserves biomass, as every division does. -/
example (parent : Rod) (long_enough : 2 * parent.r ≤ parent.l) :
    let division : Division parent :=
      { α := 1 / 2, α_pos := by norm_num, α_lt_one := by norm_num, long_enough := long_enough }
    division.first.B + division.second.B = parent.B :=
  Division.B_first_add_B_second _

/-- The daughters of a division are rods with their parent's radius. -/
example (parent : Rod) (division : Division parent) : division.first.r = parent.r :=
  rfl

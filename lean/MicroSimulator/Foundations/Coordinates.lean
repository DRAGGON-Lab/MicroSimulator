module

public import MicroSimulator.Foundations.Calculus /- ℝ³ -/
public import Mathlib.LinearAlgebra.CrossProduct /- a ⨯₃ b -/

/-!
# Vectors in coordinates

The vectors of `ℝ³` as three numbers of any field, so that what the theorems say of `ℝ³` can be
evaluated at particular numbers: the inner product, the cross product, and the unit vector along a
vector, which takes the square root as an argument because a field need not have one.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

section Definitions

variable {K : Type*} [Zero K] [Add K] [Sub K] [Mul K] [Div K]

/-- **The sum over the three axes** of the products of two vectors. -/
def dotThree (a b : Fin 3 → K) : K := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- **The cross product.** -/
def crossThree (a b : Fin 3 → K) : Fin 3 → K
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

/-- **The unit vector along a vector**, or zero where it has no direction. -/
def unitVector [LT K] [DecidableLT K] (root : K → K) (v : Fin 3 → K) : Fin 3 → K :=
  let length := root (dotThree v v)
  fun i => if 0 < length then v i / length else 0

end Definitions

/-- The inner product in coordinates. -/
theorem inner_toLp (a b : Fin 3 → ℝ) : ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫ = dotThree a b := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, dotThree]
  ring

/-- **A vector with a direction gives a unit vector.** -/
theorem dotThree_unitVector {v : Fin 3 → ℝ} (directed : 0 < dotThree v v) :
    dotThree (unitVector Real.sqrt v) (unitVector Real.sqrt v) = 1 := by
  have length_pos := Real.sqrt_pos.mpr directed
  have square := Real.mul_self_sqrt directed.le
  have scaled : dotThree (unitVector Real.sqrt v) (unitVector Real.sqrt v) =
      dotThree v v / (√(dotThree v v) * √(dotThree v v)) := by
    simp only [unitVector, length_pos, ↓reduceIte]
    generalize √(dotThree v v) = length at length_pos
    simp only [dotThree]
    field_simp
  rw [scaled, square, div_self directed.ne']

/-- **The cross product is Mathlib's.** -/
theorem crossThree_eq (a b : Fin 3 → ℝ) : crossThree a b = a ⨯₃ b := by
  ext i
  fin_cases i <;> simp [crossThree, cross_apply]

end MicroSimulator

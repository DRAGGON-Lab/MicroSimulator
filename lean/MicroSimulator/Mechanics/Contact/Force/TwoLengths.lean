module

public import MicroSimulator.Growth.YieldingLength /- lengthUnderLoad -/
public import MicroSimulator.Mechanics.Contact.Force.PairForce /- PairLaw -/

/-!
# A length that follows its load at once

Under a steady load a cell comes to the length `L = R / (1 + F / K)`. Its length moves its ends,
which changes the contacts that make the load. If a cell had that length at every instant, each
would have to fix the other for the cell to have one length.

It does where a longer cell is pressed harder. The push of a contact fades as centerlines meet,
though, so a cell that points at the side of a neighbour and reaches far into it is pressed less the
longer it is. `exists_two_lengths` gives a cell whose center is held, of length at rest `27/7`, in
front of a neighbour at the distance `27/14`. It has its length at rest when its end lies on the
neighbour's centerline, where nothing pushes, and it has the length `3` as well, under the load that
its overlap makes there.

Here the axial stiffness is as large as the stiffness of a contact for a unit of length. A stiffer
cell needs more neighbours that press on it at once to have two lengths, and a document does not
bound how many there are. So the length of a cell cannot be a function of the places of the cells.
It is part of the state instead, and follows the load with the delay of `YieldingLength`.
-/

@[expose] public section

namespace MicroSimulator

/-- **One cell rests at two lengths** that agree with the load they give: a cell of length at rest
`R`, held at its center, that points at a neighbour whose centerline is at the distance `reach`.
Its end is at the place `L / 2`, and the contact there has the lever one half. -/
theorem exists_two_lengths : ∃ (law : PairLaw) (q : RodPlace ℝ × RodPlace ℝ)
    (K R reach L L' : ℝ),
    0 < K ∧ 0 < L ∧ 0 < L' ∧ L ≠ L' ∧
      L = lengthUnderLoad R (law.push q (reach - L / 2) / 2) K ∧
      L' = lengthUnderLoad R (law.push q (reach - L' / 2) / 2) K := by
  refine ⟨⟨1, 1 / 10, 0, 1, zero_le_one, le_rfl, by norm_num, by norm_num⟩,
    ((0, 1, 1, 1 / 2), (0, 1, 1, 1 / 2)), 1, 27 / 7, 27 / 14, 27 / 7, 3,
    one_pos, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [PairLaw.push, PairLaw.width, PairLaw.fade, lengthUnderLoad]
  · have apart : (27 / 14 - 3 / 2 : ℝ) = 3 / 7 := by norm_num
    have size : ‖(3 / 7 : ℝ)‖ = 3 / 7 := Real.norm_of_nonneg (by norm_num)
    rw [apart, PairLaw.push, size]
    norm_num [PairLaw.width, PairLaw.fade, lengthUnderLoad]

end MicroSimulator

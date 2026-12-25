module

public import MicroSimulator.Coupling.Exchange.CrowdAround /- crowdAround -/
public import MicroSimulator.Document.Meaning.Ports /- Model.device -/

/-!
# How the cells of a document crowd each other

A document may say that its flow is solved again as the cells move. Then the cells hold the fluid
back, and they crowd each other: the drag on each rises with the volume of the cells around it.
Both take a chamber with a lattice, on which the flow is solved, and `Model.answers` says that the
document has one. In every other document each cell is dragged as if it were alone.

The volume of a cell is spread over `averagingRadius`, as its force on the fluid is. How crowded a
cell is has no jump as the cells move (`Model.isSteady_crowding`).
-/

@[expose] public section

namespace MicroSimulator.Model

open Document

variable (model : Model)

/-- The radius over which a cell acts on the fluid. -/
noncomputable def averagingRadius : ℝ :=
  (model.flowFeedback.averagingRadius : ℚ)

/-- It is positive. -/
theorem averagingRadius_pos : 0 < model.averagingRadius :=
  Rat.cast_pos.mpr model.flowFeedback.averagingRadius.2

/-- **How crowded each cell of a colony is**, from the places of all. -/
noncomputable def crowding {ι : Type} [Fintype ι] (x : ι → RodPlace ℝ³) (i : ι) : ℝ :=
  if model.answers then
    crowdAround model.device model.environment.device.region.seat model.averagingRadius
      (model.flowFeedback.hindrance : ℚ) (model.flowFeedback.maxVolumeFraction : ℚ) x i
  else 0

/-- No cell is crowded by more than some bound, however many there are, as only so much of the space
around it counts as full. -/
theorem exists_crowding_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] (x : ι → RodPlace ℝ³) (i : ι), model.crowding x i ≤ C := by
  have cap := model.flowFeedback.maxVolumeFraction.2
  have k_nonneg : (0 : ℝ) ≤ (model.flowFeedback.hindrance : ℚ) := by
    exact_mod_cast model.flowFeedback.hindrance.2
  have cap_pos : (0 : ℝ) < (model.flowFeedback.maxVolumeFraction : ℚ) := Rat.cast_pos.mpr cap.1
  have cap_lt : ((model.flowFeedback.maxVolumeFraction : ℚ) : ℝ) < 1 := by exact_mod_cast cap.2
  have most := MicroSimulator.crowding_nonneg k_nonneg cap_pos.le cap_lt
  refine ⟨_, most, fun x i => ?_⟩
  unfold crowding
  split_ifs
  · exact crowdAround_le k_nonneg cap_pos cap_lt x i
  · exact most

/-- No cell is crowded by less than nothing. -/
theorem crowding_nonneg {ι : Type} [Fintype ι] (x : ι → RodPlace ℝ³) (i : ι) :
    0 ≤ model.crowding x i := by
  have cap := model.flowFeedback.maxVolumeFraction.2
  unfold crowding
  split_ifs
  · exact crowdAround_nonneg (by exact_mod_cast model.flowFeedback.hindrance.2)
      (Rat.cast_pos.mpr cap.1) (by exact_mod_cast cap.2) x i
  · exact le_rfl

/-- A device whose flow answers the cells is bounded. -/
theorem isBounded_of_answers (answers : model.answers) :
    Bornology.IsBounded model.device.Ω := by
  unfold Model.answers at answers
  change Bornology.IsBounded model.environment.device.region.device.Ω
  split at answers
  · rename_i lattice _ _ shape
    rw [shape]
    exact (isBounded_boxRegion lattice.low lattice.high).subset (Wall.cutAll_subset _)
  · exact absurd answers (by simp)

/-- **The seat of a cell** moves no farther than the cell. -/
theorem lipschitzWith_seat : LipschitzWith 1 model.environment.device.region.seat := by
  cases model.environment.device with
  | chamber _ lattice =>
    cases lattice with
    | none => exact .id
    | some => exact lipschitzWith_nearestInBox _ _
  | substrate => exact lipschitzWith_nearestOverFloor
  | dish radius => exact lipschitzWith_nearestInDish (Rat.cast_pos.mpr radius.2).le
  | _ => exact .id

/-- **How crowded a cell is has no jump** as the cells move and grow. -/
theorem isSteady_crowding {ι : Type} [Fintype ι] {thin thick : ℝ} (thin_pos : 0 < thin) (R : ℝ)
    (i : ι) : IsSteady (coloniesWithin ι thin thick R) fun x => model.crowding x i := by
  unfold crowding
  split_ifs with answers
  · exact isSteady_crowdAround (model.isBounded_of_answers answers) model.lipschitzWith_seat
      model.averagingRadius_pos (by exact_mod_cast model.flowFeedback.maxVolumeFraction.2.2)
        thin_pos i
  · exact .const 0

end MicroSimulator.Model

module

public import MicroSimulator.Document.Format.Model /- Trigger, Transition -/
public import MicroSimulator.Mechanics.Contact.Geometry.Nearness /- nearness -/

/-!
# Changes of strain on contact

A cell may take a plasmid from a neighbor, or a wound from one that attacks it. A document states
this as a change of strain with a list of strains, a rate `k`, and a reach `ρ`. Each other cell of
the listed strains that lies near a cell brings the change to it at the rate

  `k · nearness`,

where the nearness is one for cells that touch and falls evenly to zero as the gap between their
surfaces widens to `ρ`. The rates of all neighbors add up, `Trigger.rate`, and so do those of all
changes to the same strain, `Strain.meeting`.

The change is a random event. A cell that has just come near another has not changed yet, and how
soon it does is drawn. So two strains that change each other on contact do not change each other
forever at one instant, as two conditions could, and a document may state such a loop.

The rate of a cell depends on the places of the others, and it has no jump as they move,
`locallyLipschitz_meeting`. It is at most the sum of the stated rates for every cell of the colony,
`meeting_le`.
-/

@[expose] public section

namespace MicroSimulator

open Document

variable {names : Vocabulary} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The rate at which its neighbors bring a change to the cell `i`**, for cells of the strains `s`
at the places `x`. A change on a condition is not brought by neighbors. -/
noncomputable def Document.Trigger.rate (trigger : Trigger names) (x : ι → RodPlace ℝ³)
    (s : ι → Fin names.strains) (i : ι) : ℝ :=
  match trigger with
  | .condition _ => 0
  | .neighbors strains rate reach =>
    (rate : ℚ) * ∑ j, if j ≠ i ∧ s j ∈ strains then nearness (reach : ℚ) (x i) (x j) else 0

/-- **The rate at which a cell of the strain becomes one of the strain `target` on contact.** -/
noncomputable def Document.Strain.meeting (strain : Strain names) (target : Fin names.strains)
    (x : ι → RodPlace ℝ³) (s : ι → Fin names.strains) (i : ι) : ℝ :=
  (strain.transitions.map fun change =>
    if change.target = target then change.trigger.rate x s i else 0).sum

/-- **A cell of the strain may become one of the strain `target` on contact.** -/
def Document.Strain.mayMeet (strain : Strain names) (target : Fin names.strains) : Bool :=
  strain.transitions.any fun change =>
    (change.trigger matches .neighbors ..) && change.target = target

/-- The rate that a trigger states for each neighbor, zero for a condition. -/
def Document.Trigger.each : Trigger names → ℚ≥0
  | .condition _ => 0
  | .neighbors _ rate _ => rate

/-- The sum of all rates that a strain states for a neighbor. -/
def Document.Strain.each (strain : Strain names) : ℚ≥0 :=
  (strain.transitions.map (·.trigger.each)).sum

variable (trigger : Trigger names) (strain : Strain names) (target : Fin names.strains)
  (x : ι → RodPlace ℝ³) (s : ι → Fin names.strains) (i : ι)

/-- A rate is not negative. -/
theorem Document.Trigger.rate_nonneg : 0 ≤ trigger.rate x s i := by
  cases trigger with
  | condition => exact le_rfl
  | neighbors strains rate reach =>
    refine mul_nonneg (Rat.cast_nonneg.mpr rate.2) (Finset.sum_nonneg fun j _ => ?_)
    split_ifs
    exacts [nearness_nonneg, le_rfl]

/-- No neighbor brings a change faster than the document states. -/
theorem Document.Trigger.rate_le :
    trigger.rate x s i ≤ ((trigger.each : ℚ) : ℝ) * Fintype.card ι := by
  cases trigger with
  | condition => simp [rate, each]
  | neighbors strains rate reach =>
    refine mul_le_mul_of_nonneg_left ?_ (Rat.cast_nonneg.mpr rate.2)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans_eq (by simp)
    split_ifs
    exacts [nearness_le_one, zero_le_one]

/-- A rate is not negative. -/
theorem Document.Strain.meeting_nonneg : 0 ≤ strain.meeting target x s i := by
  refine List.sum_nonneg fun a a_mem => ?_
  obtain ⟨change, _, rfl⟩ := List.mem_map.mp a_mem
  split_ifs
  exacts [change.trigger.rate_nonneg x s i, le_rfl]

/-- **Neighbors change a cell no faster** than all of the colony would, at the rates that are
stated. -/
theorem Document.Strain.meeting_le :
    strain.meeting target x s i ≤ ((strain.each : ℚ) : ℝ) * Fintype.card ι := by
  unfold meeting each
  induction strain.transitions with
  | nil => simp
  | cons change rest le =>
    simp only [List.map_cons, List.sum_cons]
    push_cast at le ⊢
    rw [add_mul]
    refine add_le_add ?_ le
    split_ifs
    · exact change.trigger.rate_le x s i
    · exact mul_nonneg (Rat.cast_nonneg.mpr change.trigger.each.2) (Nat.cast_nonneg _)

variable {i} in
/-- **The rate has no jump** as the cells move. -/
theorem Document.Trigger.locallyLipschitz_rate {X : Type*} [PseudoEMetricSpace X]
    {x : X → ι → RodPlace ℝ³} (places : LocallyLipschitz x) :
    LocallyLipschitz fun p => trigger.rate (x p) s i := by
  cases trigger with
  | condition => exact .const 0
  | neighbors strains rate reach =>
    have place (j : ι) : LocallyLipschitz fun p => x p j :=
      (LipschitzWith.eval j).locallyLipschitz.comp places
    have each (j : ι) : LocallyLipschitz fun p =>
        if j ≠ i ∧ s j ∈ strains then nearness (reach : ℚ) (x p i) (x p j) else 0 := by
      split_ifs
      · exact (locallyLipschitz_nearness (E := ℝ³) ((reach : ℚ) : ℝ)).comp
          (g := fun p => (x p i, x p j)) ((place i).prodMk (place j))
      · exact .const 0
    have sum : LocallyLipschitz fun p => ∑ j,
        if j ≠ i ∧ s j ∈ strains then nearness (reach : ℚ) (x p i) (x p j) else 0 := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => exact .const 0
      | insert j rest new rests =>
        simp only [Finset.sum_insert new]
        exact (each j).add rests
    exact (lipschitzWith_smul (β := ℝ) ((rate : ℚ) : ℝ)).locallyLipschitz.comp sum

variable {i} in
/-- **The rate at which neighbors change a cell has no jump** as the cells move. -/
theorem Document.Strain.locallyLipschitz_meeting {X : Type*} [PseudoEMetricSpace X]
    {x : X → ι → RodPlace ℝ³} (places : LocallyLipschitz x) :
    LocallyLipschitz fun p => strain.meeting target (x p) s i := by
  unfold meeting
  induction strain.transitions with
  | nil => exact .const 0
  | cons change rest rests =>
    simp only [List.map_cons, List.sum_cons]
    refine LocallyLipschitz.add ?_ rests
    split_ifs
    · exact change.trigger.locallyLipschitz_rate s places
    · exact .const 0

end MicroSimulator

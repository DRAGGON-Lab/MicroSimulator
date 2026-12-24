module

public import MicroSimulator.Cells.Division /- Division -/
public import MicroSimulator.Coupling.State /- State, IsAfterEvent -/

/-!
# The division of a cell in a colony

In a colony, a division takes one cell away and puts two in its place. They are the daughters of
`Division`, and each is named for its parent and the number of the event that made it. A daughter
starts with no events and none of its wait over.

What divides is the rod as it is under its load, so the daughters lie where the parent lay. The two
share the compression of the parent in proportion to their lengths, and each is longer at rest by
its share.

The biomass of the colony is that of its cells together, and no division changes it. A division
needs a cell with room for two new caps, whose biomass is more than that of two spheres of its
radius, so a colony whose biomass is bounded cannot divide without end.
-/

@[expose] public section

namespace MicroSimulator

namespace State

variable {σ : Type*} {device : Device σ} {κ ξ M : Type*} (state : State device κ ξ M)

/-- **Division.** The state in which two daughters stand in the place of cell `i`, with the species
`q` and marks `mark` that they inherit. The axis of each is the parent's, turned by `turn`. -/
noncomputable def divide (i : state.alive) (division : Division (state.cell i).pressed)
    (turn : Bool → ℝ³) (q : Bool → ξ → ℝ) (mark : Bool → M) : State device κ ξ M where
  t := state.t
  alive := insert (Name.daughter i (state.cell i).events false)
    (insert (Name.daughter i (state.cell i).events true) (state.alive.erase i))
  cell j :=
    if j = Name.daughter i (state.cell i).events false then
      ⟨(division.first.towards ((state.cell i).rest.p + turn false)).lengthened
          (division.α * (state.cell i).C),
        division.α * (state.cell i).C, q false, mark false, 0, 0⟩
    else if j = Name.daughter i (state.cell i).events true then
      ⟨(division.second.towards ((state.cell i).rest.p + turn true)).lengthened
          ((1 - division.α) * (state.cell i).C),
        (1 - division.α) * (state.cell i).C, q true, mark true, 0, 0⟩
    else if alive : ↑j ∈ state.alive then state.cell ⟨j, alive⟩
    else state.cell i
  c := state.c

/-- **A division is an event of the parent**, where the names of the daughters are new. -/
theorem isAfterEvent_divide (i : state.alive) (division : Division (state.cell i).pressed)
    (turn : Bool → ℝ³) (q : Bool → ξ → ℝ) (mark : Bool → M) (fresh : state.IsFresh i) :
    (state.divide i division turn q mark).IsAfterEvent state i := by
  have name_ne : ∀ second, (i : Name) ≠ Name.daughter i (state.cell i).events second :=
    fun second same => fresh second (by rw [← same]; exact i.2)
  have acting_gone : ∀ j : (state.divide i division turn q mark).alive, (j : Name) ≠ i := by
    intro j same
    have j_mem := j.2
    simp only [divide, Finset.mem_insert, Finset.mem_erase] at j_mem
    rcases j_mem with first | second | old
    · exact name_ne false (same.symm.trans first)
    · exact name_ne true (same.symm.trans second)
    · exact old.1 same
  have other : ∀ (j : (state.divide i division turn q mark).alive) (before : ↑j ∈ state.alive),
      (state.divide i division turn q mark).cell j = state.cell ⟨j, before⟩ := by
    intro j before
    have not_first : (j : Name) ≠ Name.daughter i (state.cell i).events false :=
      fun same => fresh false (same ▸ before)
    have not_second : (j : Name) ≠ Name.daughter i (state.cell i).events true :=
      fun same => fresh true (same ▸ before)
    simp only [divide, ite_eq_right not_first, ite_eq_right not_second, dite_eq_left before]
  have born : ∀ j : (state.divide i division turn q mark).alive, ↑j ∉ state.alive →
      ∃ second, (j : Name) = Name.daughter i (state.cell i).events second := by
    intro j new
    have j_mem := j.2
    simp only [divide, Finset.mem_insert, Finset.mem_erase] at j_mem
    rcases j_mem with first | second | old
    · exact ⟨false, first⟩
    · exact ⟨true, second⟩
    · exact absurd old.2 new
  have clocks : ∀ j : (state.divide i division turn q mark).alive, ↑j ∉ state.alive →
      ((state.divide i division turn q mark).cell j).events = 0 ∧
        ((state.divide i division turn q mark).cell j).waited = 0 := by
    intro j new
    obtain ⟨second, name⟩ := born j new
    simp only [divide]
    cases second
    · rw [ite_eq_left name]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right fun first => Name.daughter_ne _ _ (name.symm.trans first), ite_eq_left name]
      exact ⟨rfl, rfl⟩
  exact
    { t_eq := rfl
      events_acting := fun j same => absurd same (acting_gone j)
      waited_acting := fun j same => absurd same (acting_gone j)
      events_other := fun j before _ => by rw [other j before]
      waited_other := fun j before _ => by rw [other j before]
      name_born := born
      events_born := fun j new => (clocks j new).1
      waited_born := fun j new => (clocks j new).2 }

/-- **The biomass of a colony.** -/
noncomputable def biomass : ℝ :=
  ∑ i, (state.cell i).rest.B

/-- A rod gains the biomass of what it is longer by. -/
theorem _root_.MicroSimulator.Rod.B_lengthened (rod : Rod) {d : ℝ} (d_nonneg : 0 ≤ d) :
    (rod.lengthened d).B = rod.B + Real.pi * rod.r ^ 2 * d := by
  change Real.pi * rod.r ^ 2 * (max (rod.l + d) 0 + 2 * rod.r) = _
  rw [max_eq_left (add_nonneg rod.l_nonneg d_nonneg)]
  unfold Rod.B
  ring

/-- The two daughters of a cell have its biomass. -/
theorem _root_.MicroSimulator.Division.B_add_B {cell : Cell ξ M} (division : Division cell.pressed)
    (pressed : cell.IsPressed) (d d' : ℝ³) :
    ((division.first.towards d).lengthened (division.α * cell.C)).B +
      ((division.second.towards d').lengthened ((1 - division.α) * cell.C)).B = cell.rest.B := by
  have both := division.B_first_add_B_second
  rw [Rod.B_lengthened _ (mul_nonneg division.α_pos.le pressed.1),
    Rod.B_lengthened _ (mul_nonneg (sub_nonneg.mpr division.α_lt_one.le) pressed.1),
    Rod.B_towards, Rod.B_towards]
  have whole : cell.pressed.B + Real.pi * cell.rest.r ^ 2 * cell.C = cell.rest.B := by
    change Real.pi * cell.rest.r ^ 2 * (cell.pressed.l + 2 * cell.rest.r) + _ = _
    rw [pressed.l_eq]
    unfold Rod.B
    ring
  change division.first.B + Real.pi * cell.rest.r ^ 2 * (division.α * cell.C) +
    (division.second.B + Real.pi * cell.rest.r ^ 2 * ((1 - division.α) * cell.C)) = _
  linarith

variable {state} in
/-- **Division conserves the biomass of a colony**, where the names of the daughters are new. -/
theorem biomass_divide {i : state.alive} (division : Division (state.cell i).pressed)
    (turn : Bool → ℝ³) (q : Bool → ξ → ℝ) (mark : Bool → M)
    (pressed : (state.cell i).IsPressed)
    (new : ∀ second, Name.daughter i (state.cell i).events second ∉ state.alive) :
    (state.divide i division turn q mark).biomass = state.biomass := by
  classical
  set B₁ := ((division.first.towards ((state.cell i).rest.p + turn false)).lengthened
    (division.α * (state.cell i).C)).B with B₁_eq
  set B₂ := ((division.second.towards ((state.cell i).rest.p + turn true)).lengthened
    ((1 - division.α) * (state.cell i).C)).B with B₂_eq
  set first := Name.daughter i (state.cell i).events false with first_eq
  set second := Name.daughter i (state.cell i).events true with second_eq
  have apart : first ≠ second := (Name.daughter_ne _ _).symm
  let before : Name → ℝ := fun j => if alive : j ∈ state.alive then (state.cell ⟨j, alive⟩).rest.B
    else 0
  let after : Name → ℝ := fun j => if j = first then B₁ else if j = second then B₂ else before j
  have total : state.biomass = ∑ j ∈ state.alive, before j := by
    refine Eq.trans ?_ (Finset.sum_coe_sort state.alive before)
    exact Finset.sum_congr rfl fun j _ => by simp [before]
  have total' : (state.divide i division turn q mark).biomass =
      ∑ j ∈ insert first (insert second (state.alive.erase i)), after j := by
    refine Eq.trans ?_
      (Finset.sum_coe_sort (insert first (insert second (state.alive.erase i))) after)
    refine Finset.sum_congr rfl fun j _ => ?_
    have j_mem := j.2
    change ↑j ∈ insert first (insert second (state.alive.erase i)) at j_mem
    simp only [divide, after, before, ← first_eq, ← second_eq]
    split_ifs with h₁ h₂ h₃
    · rfl
    · rfl
    · rfl
    · simp_all
  have old : ∀ j ∈ state.alive.erase i, after j = before j := by
    intro j j_mem
    have alive := Finset.mem_of_mem_erase j_mem
    have j_ne_first : j ≠ first := fun same => new false (by rwa [same] at alive)
    have j_ne_second : j ≠ second := fun same => new true (by rwa [same] at alive)
    simp [after, j_ne_first, j_ne_second]
  have first_new : first ∉ insert second (state.alive.erase i) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨apart, fun _ => new false⟩
  have second_new : second ∉ state.alive.erase i := fun mem =>
    new true (Finset.mem_of_mem_erase mem)
  rw [total', total, Finset.sum_insert first_new, Finset.sum_insert second_new,
    Finset.sum_congr rfl old, ← Finset.add_sum_erase _ _ i.2, ← add_assoc]
  congr 1
  simpa [after, before, apart.symm] using division.B_add_B pressed _ _

end State

end MicroSimulator

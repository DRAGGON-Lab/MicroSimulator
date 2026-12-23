module

public import MicroSimulator.Cells.Division /- Division -/
public import MicroSimulator.Coupling.State /- State -/

/-!
# The division of a cell in a colony

In a colony, a division takes one cell away and puts two in its place. They are the daughters of
`Division`, and each is named for its parent and the number of the event that made it, so that the
two names of one birth differ from each other and from those of every other birth. A daughter starts
with no events and none of its wait over.

The biomass of the colony is that of its cells together, and no division changes it. A division
needs a cell with room for two new caps, whose biomass is more than that of two spheres of its
radius, so a colony whose biomass is bounded cannot divide without end.
-/

@[expose] public section

namespace MicroSimulator

/-- **The name of a daughter**, the first or the second of the event `k` of its parent. -/
def Name.daughter (parent : Name) (k : ℕ) (second : Bool) : Name :=
  parent ++ [2 * k + second.toNat]

/-- The two daughters of a division have different names. -/
theorem Name.daughter_ne (parent : Name) (k : ℕ) :
    parent.daughter k true ≠ parent.daughter k false := by
  simp [daughter]

namespace State

variable {σ : Type*} {device : Device σ} {κ ξ M : Type*} (state : State device κ ξ M)

/-- **Division.** The state in which two daughters stand in the place of cell `i`, with the species
`q` and marks `mark` that they inherit. -/
noncomputable def divide (i : state.alive) (division : Division (state.cell i).rest)
    (q : Bool → ξ → ℝ) (mark : Bool → M) : State device κ ξ M where
  t := state.t
  alive := insert (Name.daughter i (state.cell i).events false)
    (insert (Name.daughter i (state.cell i).events true) (state.alive.erase i))
  cell j :=
    if j = Name.daughter i (state.cell i).events false then
      ⟨division.first, q false, mark false, 0, 0⟩
    else if j = Name.daughter i (state.cell i).events true then
      ⟨division.second, q true, mark true, 0, 0⟩
    else if alive : ↑j ∈ state.alive then state.cell ⟨j, alive⟩
    else state.cell i
  c := state.c

/-- **The biomass of a colony.** -/
noncomputable def biomass : ℝ :=
  ∑ i, (state.cell i).rest.B

variable {state} in
/-- **Division conserves the biomass of a colony**, where the names of the daughters are new. -/
theorem biomass_divide {i : state.alive} (division : Division (state.cell i).rest)
    (q : Bool → ξ → ℝ) (mark : Bool → M)
    (new : ∀ second, Name.daughter i (state.cell i).events second ∉ state.alive) :
    (state.divide i division q mark).biomass = state.biomass := by
  classical
  set first := Name.daughter i (state.cell i).events false with first_eq
  set second := Name.daughter i (state.cell i).events true with second_eq
  have apart : first ≠ second := (Name.daughter_ne _ _).symm
  let before : Name → ℝ := fun j => if alive : j ∈ state.alive then (state.cell ⟨j, alive⟩).rest.B
    else 0
  let after : Name → ℝ := fun j => if j = first then division.first.B
    else if j = second then division.second.B else before j
  have total : state.biomass = ∑ j ∈ state.alive, before j := by
    refine Eq.trans ?_ (Finset.sum_coe_sort state.alive before)
    exact Finset.sum_congr rfl fun j _ => by simp [before]
  have total' : (state.divide i division q mark).biomass =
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
  simpa [after, before, apart.symm] using division.B_first_add_B_second

end State

end MicroSimulator

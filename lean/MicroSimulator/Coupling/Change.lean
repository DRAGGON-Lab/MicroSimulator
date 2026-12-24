module

public import MicroSimulator.Coupling.State /- State, IsAfterEvent -/

/-!
# Events that change one cell

Three events leave every other cell as it is. A cell may *change*, as when it becomes one of
another strain, it may *leave* the colony, as when it dies, and it may *tumble*, which gives it
another axis. The first two happen on a condition and the third by chance.
-/

@[expose] public section

namespace MicroSimulator

/-- **A cell after a tumble** has the axis `p`, and waits for its next random event from the
start. -/
def Cell.tumbled {ξ M : Type*} (cell : Cell ξ M) (p : ℝ³) (unit_p : ‖p‖ = 1) : Cell ξ M where
  rest := { cell.rest with p := p, unit_p := unit_p }
  C := cell.C
  q := cell.q
  mark := cell.mark
  events := cell.events
  chances := cell.chances + 1
  waited := 0

namespace State

variable {σ : Type*} {device : Device σ} {κ ξ M : Type*} (state : State device κ ξ M)
  (i : state.alive)

/-- **A change of one cell.** Cell `i` takes the mark `mark`. -/
def change (mark : M) : State device κ ξ M where
  t := state.t
  alive := state.alive
  cell j := if j = i then { state.cell i with mark := mark, events := (state.cell i).events + 1 }
    else state.cell j
  c := state.c

/-- **A cell leaves the colony.** -/
def remove : State device κ ξ M where
  t := state.t
  alive := state.alive.erase i
  cell j := state.cell ⟨j, Finset.mem_of_mem_erase j.2⟩
  c := state.c

/-- What a change makes of its cell. -/
theorem cell_change_self (mark : M) : (state.change i mark).cell i =
    { state.cell i with mark := mark, events := (state.cell i).events + 1 } :=
  ite_eq_left rfl

/-- A change leaves the other cells as they are. -/
theorem cell_change_of_ne (mark : M) {j : state.alive} (other : j ≠ i) :
    (state.change i mark).cell j = state.cell j :=
  ite_eq_right other

/-- A change is an event of its cell. -/
theorem isAfterEvent_change (mark : M) : (state.change i mark).IsAfterEvent state i where
  t_eq := rfl
  events_acting j same :=
    (congrArg (fun k => ((state.change i mark).cell k).events) (Subtype.ext same : j = i)).trans
      (by rw [cell_change_self])
  chances_acting j same :=
    (congrArg (fun k => ((state.change i mark).cell k).chances) (Subtype.ext same : j = i)).trans
      (by rw [cell_change_self])
  waited_acting j same :=
    (congrArg (fun k => ((state.change i mark).cell k).waited) (Subtype.ext same : j = i)).trans
      (by rw [cell_change_self])
  events_other j _ other := congrArg Cell.events
    (state.cell_change_of_ne i mark (j := j) fun same => other (congrArg _ same))
  chances_other j _ other := congrArg Cell.chances
    (state.cell_change_of_ne i mark (j := j) fun same => other (congrArg _ same))
  waited_other j _ other := congrArg Cell.waited
    (state.cell_change_of_ne i mark (j := j) fun same => other (congrArg _ same))
  name_born j new := absurd j.2 new
  events_born j new := absurd j.2 new
  chances_born j new := absurd j.2 new
  waited_born j new := absurd j.2 new

/-- That a cell leaves is an event of it. -/
theorem isAfterEvent_remove : (state.remove i).IsAfterEvent state i where
  t_eq := rfl
  events_acting j same := absurd same (Finset.ne_of_mem_erase j.2)
  chances_acting j same := absurd same (Finset.ne_of_mem_erase j.2)
  waited_acting j same := absurd same (Finset.ne_of_mem_erase j.2)
  events_other _ _ _ := rfl
  chances_other _ _ _ := rfl
  waited_other _ _ _ := rfl
  name_born j new := absurd (Finset.mem_of_mem_erase j.2) new
  events_born j new := absurd (Finset.mem_of_mem_erase j.2) new
  chances_born j new := absurd (Finset.mem_of_mem_erase j.2) new
  waited_born j new := absurd (Finset.mem_of_mem_erase j.2) new

/-- **What is summed over the cells** loses what the cell that leaves adds. -/
theorem sum_remove {A : Type*} [AddCommMonoid A] (f : Name → Cell ξ M → A) :
    f i (state.cell i) + ∑ j : (state.remove i).alive, f j ((state.remove i).cell j) =
      ∑ j : state.alive, f j (state.cell j) := by
  classical
  let each : Name → A := fun j => if alive : j ∈ state.alive then f j (state.cell ⟨j, alive⟩)
    else 0
  have before : ∑ j : state.alive, f j (state.cell j) = ∑ j ∈ state.alive, each j :=
    (Finset.sum_congr rfl fun j _ => by simp [each]).trans (Finset.sum_coe_sort state.alive each)
  have after : ∑ j : (state.remove i).alive, f j ((state.remove i).cell j) =
      ∑ j ∈ state.alive.erase i, each j := by
    refine Eq.trans ?_ (Finset.sum_coe_sort (state.alive.erase i) each)
    exact Finset.sum_congr rfl fun j _ => by
      simp only [each, remove, dite_eq_left (Finset.mem_of_mem_erase j.2)]
  rw [before, after, ← Finset.add_sum_erase _ _ i.2]
  simp [each]

/-! ### Tumbles -/

/-- **A tumble.** Cell `i` takes the axis `p`, about its center, and waits for its next random event
from the start. -/
def tumble (p : ℝ³) (unit_p : ‖p‖ = 1) : State device κ ξ M where
  t := state.t
  alive := state.alive
  cell j := if j = i then (state.cell i).tumbled p unit_p else state.cell j
  c := state.c

variable {p : ℝ³} (unit_p : ‖p‖ = 1)

/-- What a tumble makes of its cell. -/
theorem cell_tumble_self :
    (state.tumble i p unit_p).cell i = (state.cell i).tumbled p unit_p :=
  ite_eq_left rfl

/-- A tumble leaves the other cells as they are. -/
theorem cell_tumble_of_ne {j : state.alive} (other : j ≠ i) :
    (state.tumble i p unit_p).cell j = state.cell j :=
  ite_eq_right other

/-- **A tumble is a random event of its cell.** -/
theorem isAfterChance_tumble : (state.tumble i p unit_p).IsAfterChance state i where
  t_eq := rfl
  alive_subset := subset_rfl
  chances_acting j same :=
    (congrArg (fun k => ((state.tumble i p unit_p).cell k).chances)
      (Subtype.ext same : j = i)).trans (by rw [cell_tumble_self]; rfl)
  waited_acting j same :=
    (congrArg (fun k => ((state.tumble i p unit_p).cell k).waited)
      (Subtype.ext same : j = i)).trans (by rw [cell_tumble_self]; rfl)
  events_eq j := by
    by_cases same : j = i
    · exact (congrArg (fun k => ((state.tumble i p unit_p).cell k).events) same).trans
        ((congrArg Cell.events (state.cell_tumble_self i unit_p)).trans
          (congrArg (fun k => (state.cell k).events) same.symm))
    · exact congrArg Cell.events (state.cell_tumble_of_ne i unit_p (j := j) same)
  chances_other j other := congrArg Cell.chances
    (state.cell_tumble_of_ne i unit_p (j := j) fun same => other (congrArg _ same))
  waited_other j other := congrArg Cell.waited
    (state.cell_tumble_of_ne i unit_p (j := j) fun same => other (congrArg _ same))

end State

end MicroSimulator

module

public import MicroSimulator.Coupling.State /- State, IsAfterEvent -/

/-!
# Events that change one cell

Two events leave every other cell as it is. A cell may *change*, as when it becomes one of another
strain, and it may *leave* the colony, as when it dies. Each is one event of its cell.
-/

@[expose] public section

namespace MicroSimulator.State

variable {σ : Type*} {device : Device σ} {κ ξ M : Type*} (state : State device κ ξ M)
  (i : state.alive)

/-- **A change of one cell.** Cell `i` takes the mark `mark` and waits for its next event from the
start. -/
def change (mark : M) : State device κ ξ M where
  t := state.t
  alive := state.alive
  cell j := if j = i then
      { state.cell i with mark := mark, events := (state.cell i).events + 1, waited := 0 }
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
    { state.cell i with mark := mark, events := (state.cell i).events + 1, waited := 0 } :=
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
  waited_acting j same :=
    (congrArg (fun k => ((state.change i mark).cell k).waited) (Subtype.ext same : j = i)).trans
      (by rw [cell_change_self])
  events_other j _ other := congrArg Cell.events
    (state.cell_change_of_ne i mark (j := j) fun same => other (congrArg _ same))
  waited_other j _ other := congrArg Cell.waited
    (state.cell_change_of_ne i mark (j := j) fun same => other (congrArg _ same))
  name_born j new := absurd j.2 new
  events_born j new := absurd j.2 new
  waited_born j new := absurd j.2 new

/-- That a cell leaves is an event of it. -/
theorem isAfterEvent_remove : (state.remove i).IsAfterEvent state i where
  t_eq := rfl
  events_acting j same := absurd same (Finset.ne_of_mem_erase j.2)
  waited_acting j same := absurd same (Finset.ne_of_mem_erase j.2)
  events_other _ _ _ := rfl
  waited_other _ _ _ := rfl
  name_born j new := absurd (Finset.mem_of_mem_erase j.2) new
  events_born j new := absurd (Finset.mem_of_mem_erase j.2) new
  waited_born j new := absurd (Finset.mem_of_mem_erase j.2) new

end MicroSimulator.State

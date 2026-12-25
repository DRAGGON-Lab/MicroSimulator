module

public import MicroSimulator.Coupling.Model.State /- State, IsAfterEvent -/

/-!
# Events that leave the other cells as they are

Four events leave every other cell as it is. A cell may *change*, as when it becomes one of another
strain, it may *leave* the colony, as when it dies, and it may be *struck* by a random event, such
as a tumble, which gives it another axis. A cell may also *shed* another, which is born beside it.
The first two happen on a condition and the others by chance.
-/

@[expose] public section

namespace MicroSimulator

/-- **A cell after a random event of the sort `sort`** has had one more, and waits for the next one
from the start. -/
def Cell.struck {ξ η M : Type*} [DecidableEq η] (cell : Cell ξ η M) (sort : η) : Cell ξ η M :=
  { cell with
    chances := Function.update cell.chances sort (cell.chances sort + 1)
    waited := Function.update cell.waited sort 0 }

/-- **What a random event of the sort `sort` leaves of a cell as it was**: its place, its shape, and
its species. It has had one more event of the sort, and waits for the next one from the start. Only
its axis and its mark may change. -/
structure Cell.IsStruck {ξ η M : Type*} [DecidableEq η] (after before : Cell ξ η M) (sort : η) :
    Prop where
  /-- it stays where it is -/
  x_eq : after.rest.x = before.rest.x
  /-- it is as long as before -/
  l_eq : after.rest.l = before.rest.l
  /-- it is as thick -/
  r_eq : after.rest.r = before.rest.r
  /-- it is as compressed -/
  C_eq : after.C = before.C
  /-- it holds as much of each species -/
  q_eq : after.q = before.q
  /-- it has had one more random event of the sort -/
  chances_eq : after.chances = (before.struck sort).chances
  /-- it waits for the next one from the start -/
  waited_eq : after.waited = (before.struck sort).waited

/-- **A cell after a tumble**, an event of the sort `sort`, has the axis `p`. -/
def Cell.tumbled {ξ η M : Type*} [DecidableEq η] (cell : Cell ξ η M) (sort : η) (p : ℝ³)
    (unit_p : ‖p‖ = 1) : Cell ξ η M :=
  { cell.struck sort with rest := { cell.rest with p := p, unit_p := unit_p } }

/-- A tumble leaves all but the axis. -/
theorem Cell.isStruck_tumbled {ξ η M : Type*} [DecidableEq η] (cell : Cell ξ η M) (sort : η)
    {p : ℝ³} (unit_p : ‖p‖ = 1) : (cell.tumbled sort p unit_p).IsStruck cell sort :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace State

variable {σ : Type*} {device : Device σ} {κ ξ η M : Type*} (state : State device κ ξ η M)
  (i : state.alive)

/-- **A change of one cell.** Cell `i` takes the mark `mark`. -/
def change (mark : M) : State device κ ξ η M where
  t := state.t
  alive := state.alive
  cell j := if j = i then { state.cell i with mark := mark } else state.cell j
  c := state.c

/-- **A cell leaves the colony.** -/
def remove : State device κ ξ η M where
  t := state.t
  alive := state.alive.erase i
  cell j := state.cell ⟨j, Finset.mem_of_mem_erase j.2⟩
  c := state.c

/-- What a change makes of its cell. -/
theorem cell_change_self (mark : M) : (state.change i mark).cell i =
    { state.cell i with mark := mark } :=
  ite_eq_left rfl

/-- A change leaves the other cells as they are. -/
theorem cell_change_of_ne (mark : M) {j : state.alive} (other : j ≠ i) :
    (state.change i mark).cell j = state.cell j :=
  ite_eq_right other

/-- A change is an event of its cell. -/
theorem isAfterEvent_change (mark : M) : (state.change i mark).IsAfterEvent state i where
  t_eq := rfl
  chances_acting j same :=
    (congrArg (fun k => ((state.change i mark).cell k).chances) (Subtype.ext same : j = i)).trans
      (by rw [cell_change_self])
  waited_acting j same :=
    (congrArg (fun k => ((state.change i mark).cell k).waited) (Subtype.ext same : j = i)).trans
      (by rw [cell_change_self])
  chances_other j _ other := congrArg Cell.chances
    (state.cell_change_of_ne i mark (j := j) fun same => other (congrArg _ same))
  waited_other j _ other := congrArg Cell.waited
    (state.cell_change_of_ne i mark (j := j) fun same => other (congrArg _ same))
  name_born j new := absurd j.2 new
  chances_born j new := absurd j.2 new
  waited_born j new := absurd j.2 new

/-- That a cell leaves is an event of it. -/
theorem isAfterEvent_remove : (state.remove i).IsAfterEvent state i where
  t_eq := rfl
  chances_acting j same := absurd same (Finset.ne_of_mem_erase j.2)
  waited_acting j same := absurd same (Finset.ne_of_mem_erase j.2)
  chances_other _ _ _ := rfl
  waited_other _ _ _ := rfl
  name_born j new := absurd (Finset.mem_of_mem_erase j.2) new
  chances_born j new := absurd (Finset.mem_of_mem_erase j.2) new
  waited_born j new := absurd (Finset.mem_of_mem_erase j.2) new

/-- **What is summed over the cells** loses what the cell that leaves adds. -/
theorem sum_remove {A : Type*} [AddCommMonoid A] (f : Name → Cell ξ η M → A) :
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

/-! ### Random events -/

/-- **A random event that changes one cell.** Cell `i` becomes `cell`. -/
def strike (cell : Cell ξ η M) : State device κ ξ η M where
  t := state.t
  alive := state.alive
  cell j := if j = i then cell else state.cell j
  c := state.c

variable (cell : Cell ξ η M)

/-- What such an event makes of its cell. -/
theorem cell_strike_self : (state.strike i cell).cell i = cell :=
  ite_eq_left rfl

/-- It leaves the other cells as they are. -/
theorem cell_strike_of_ne {j : state.alive} (other : j ≠ i) :
    (state.strike i cell).cell j = state.cell j :=
  ite_eq_right other

/-- **It is a random event of its cell** if it leaves the cell as one does. -/
theorem isAfterChance_strike [DecidableEq η] {cell : Cell ξ η M} {sort : η}
    (struck : cell.IsStruck (state.cell i) sort) :
    (state.strike i cell).IsAfterChance state i sort where
  t_eq := rfl
  chances_acting j same :=
    (congrArg (fun k => ((state.strike i cell).cell k).chances)
      (Subtype.ext same : j = i)).trans (by rw [cell_strike_self]; exact struck.chances_eq)
  waited_acting j same :=
    (congrArg (fun k => ((state.strike i cell).cell k).waited)
      (Subtype.ext same : j = i)).trans (by rw [cell_strike_self]; exact struck.waited_eq)
  chances_other j _ other := congrArg Cell.chances
    (state.cell_strike_of_ne i cell (j := j) fun same => other (congrArg _ same))
  waited_other j _ other := congrArg Cell.waited
    (state.cell_strike_of_ne i cell (j := j) fun same => other (congrArg _ same))
  name_born j new := absurd j.2 new
  chances_born j new := absurd j.2 new
  waited_born j new := absurd j.2 new

/-! ### A cell sheds another -/

/-- **A cell sheds another.** Cell `i` becomes `cell`, and `born` joins the colony under the name
`name`, unless a cell has that name. -/
def shed (name : Name) (born : Cell ξ η M) : State device κ ξ η M where
  t := state.t
  alive := insert name state.alive
  cell j := if before : ↑j ∈ state.alive then (state.strike i cell).cell ⟨j, before⟩ else born
  c := state.c

variable {name : Name} {born : Cell ξ η M}

/-- The cells that were there are as a random event of cell `i` leaves them. -/
theorem cell_shed_of_mem (j : (state.shed i cell name born).alive) (before : ↑j ∈ state.alive) :
    (state.shed i cell name born).cell j = (state.strike i cell).cell ⟨j, before⟩ :=
  dite_eq_left before

/-- A cell that was not there is the one that is born. -/
theorem cell_shed_of_notMem (j : (state.shed i cell name born).alive) (new : ↑j ∉ state.alive) :
    (state.shed i cell name born).cell j = born ∧ (j : Name) = name :=
  ⟨dite_eq_right new, (Finset.mem_insert.mp j.2).resolve_right new⟩

/-- **To shed a cell is a random event** of the cell that sheds, if it is left as one leaves it, and
what is born has a name of one number more, has had no random event, and has waited for nothing. -/
theorem isAfterChance_shed [DecidableEq η] {cell : Cell ξ η M} {sort : η}
    (struck : cell.IsStruck (state.cell i) sort) {number : ℕ}
    (name_eq : name = (i : Name) ++ [number])
    (chances : born.chances = 0) (waited : born.waited = 0) :
    (state.shed i cell name born).IsAfterChance state i sort := by
  have strikes := state.isAfterChance_strike i struck
  have old (j : (state.shed i cell name born).alive) (same : (j : Name) = i) :
      ↑j ∈ state.alive := same ▸ i.2
  exact {
    t_eq := rfl
    chances_acting := fun j same =>
      (congrArg Cell.chances (state.cell_shed_of_mem i cell j (old j same))).trans
        (strikes.chances_acting ⟨j, old j same⟩ same)
    waited_acting := fun j same =>
      (congrArg Cell.waited (state.cell_shed_of_mem i cell j (old j same))).trans
        (strikes.waited_acting ⟨j, old j same⟩ same)
    chances_other := fun j before other =>
      (congrArg Cell.chances (state.cell_shed_of_mem i cell j before)).trans
        (strikes.chances_other ⟨j, before⟩ before other)
    waited_other := fun j before other =>
      (congrArg Cell.waited (state.cell_shed_of_mem i cell j before)).trans
        (strikes.waited_other ⟨j, before⟩ before other)
    name_born := fun j new => ⟨number, (state.cell_shed_of_notMem i cell j new).2.trans name_eq⟩
    chances_born := fun j new =>
      (congrArg Cell.chances (state.cell_shed_of_notMem i cell j new).1).trans chances
    waited_born := fun j new =>
      (congrArg Cell.waited (state.cell_shed_of_notMem i cell j new).1).trans waited }

/-- **What is summed over the cells** gains what the new cell adds, where its name is new. -/
theorem sum_shed {A : Type*} [AddCommMonoid A] (f : Name → Cell ξ η M → A)
    (new : name ∉ state.alive) :
    ∑ j : (state.shed i cell name born).alive, f j ((state.shed i cell name born).cell j) =
      f name born + ∑ j : (state.strike i cell).alive, f j ((state.strike i cell).cell j) := by
  classical
  let each : Name → A := fun j =>
    if before : j ∈ state.alive then f j ((state.strike i cell).cell ⟨j, before⟩) else f j born
  have after : ∑ j : (state.shed i cell name born).alive,
      f j ((state.shed i cell name born).cell j) = ∑ j ∈ insert name state.alive, each j := by
    refine Eq.trans ?_ (Finset.sum_coe_sort (insert name state.alive) each)
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases before : ↑j ∈ state.alive
    · simp only [each, dite_eq_left before, state.cell_shed_of_mem i cell j before]
    · simp only [each, dite_eq_right before, (state.cell_shed_of_notMem i cell j before).1]
  have old : ∑ j : (state.strike i cell).alive, f j ((state.strike i cell).cell j) =
      ∑ j ∈ state.alive, each j := by
    refine Eq.trans ?_ (Finset.sum_coe_sort state.alive each)
    exact Finset.sum_congr rfl fun (j : state.alive) _ => by
      have here : (j : Name) ∈ state.alive := j.2
      simp only [each, here, ↓reduceDIte]
      rfl
  rw [after, old, Finset.sum_insert new]
  exact congrArg (· + _) (dite_eq_right new)

end State

end MicroSimulator

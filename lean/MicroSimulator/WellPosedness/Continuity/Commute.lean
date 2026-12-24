module

public import MicroSimulator.WellPosedness.Continuity.NearLeave /- leave_of_divides, leave_of_dies -/

/-!
# Events that fall at one instant commute

Two sisters that grow alike divide at the same time. The model takes them in the order of their
names, and a small change to the start may reverse it. The outcome is the same, `leave_comm`,
because an event changes one cell and makes others named for it, and depends on nothing but that
cell and on what is due to it. The same holds for a cell that sheds a particle.

What is due to a cell depends on its numbers, on the signals, and on the time, which the event of
another leaves as they are. Only the joint at its upper tip depends on another cell. So two events
commute where that of one cell leaves what is due to the other as it was, which `KeepsApart` asks
for.

The proof looks a state up by name, `Model.look`. An event of cell `i` changes what is found under
`i` and under the names of its two daughters and of what it sheds next, `look_leave_of_ne`, and what
it puts there depends on the cell and on what is due to it, `look_leave_congr`. The names that two
cells change are different.
-/

@[expose] public section

open Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-! ### Looking a state up by name -/

open Classical in
/-- **The cell that has a name**, where one does. -/
noncomputable def look (state : model.State) (name : Name) :
    Option model.names.Cell :=
  if here : name ∈ state.alive then some (state.cell ⟨name, here⟩) else none

/-- A living cell is found. -/
theorem look_of_mem {state : model.State} {name : Name} (here : name ∈ state.alive) :
    look state name = some (state.cell ⟨name, here⟩) :=
  dite_eq_left here

/-- No other name is. -/
theorem look_of_notMem {state : model.State} {name : Name} (gone : name ∉ state.alive) :
    look state name = none :=
  dite_eq_right gone

/-- A name under which a cell is found is that of a living cell. -/
theorem mem_of_look {state : model.State} {name : Name}
    {cell : model.names.Cell}
    (found : look state name = some cell) : name ∈ state.alive := by
  by_contra gone
  rw [look_of_notMem gone] at found
  exact Option.some_ne_none _ found.symm

/-- A living cell is found, and no other. -/
theorem mem_alive_iff (state : model.State) (name : Name) :
    name ∈ state.alive ↔ (look state name).isSome := by
  by_cases here : name ∈ state.alive
  · simp [look_of_mem here, here]
  · simp [look_of_notMem here, here]

/-- **States are the same** if their times, signals, and cells by name are. -/
theorem eq_of_look {state state' : model.State} (t : state.t = state'.t) (c : state.c = state'.c)
    (same : ∀ name, look state name = look state' name) : state = state' := by
  have alive : state.alive = state'.alive := by
    ext name
    constructor <;> intro here
    · exact mem_of_look ((same name).symm.trans (look_of_mem here))
    · exact mem_of_look ((same name).trans (look_of_mem here))
  obtain ⟨t, alive, cell, c⟩ := state
  obtain ⟨t', alive', cell', c'⟩ := state'
  subst t c alive
  congr
  funext i
  have := same i
  rw [look_of_mem i.2, look_of_mem i.2] at this
  exact Option.some.inj this

/-! ### An event depends on its cell and on what is due to it -/

/-- **What a cell becomes** is the same in two states that agree on it, where the same is due. -/
theorem becoming_congr {state state' : model.State} {i : state.alive} {i' : state'.alive}
    (cell_eq : state.cell i = state'.cell i')
    (margins : ∀ kind, 0 ≤ marginOf state i kind ↔ 0 ≤ marginOf state' i' kind) :
    becoming state i = becoming state' i' := by
  unfold becoming
  simp only [cell_eq, margins]

/-- **What the event of a cell does**: it is gone, or divides, or changes its strain or lets go of
its joint, or, where it meets no condition, has a random event. -/
theorem event_cases (state : model.State) (name : Name) :
    0 ≤ marginOf state name .death ∨
      (marginOf state name .death < 0 ∧
        ∃ kind : model.Condition, kind.Divides ∧ 0 ≤ marginOf state name kind) ∨
      (marginOf state name .death < 0 ∧
        (∀ kind : model.Condition, kind.Divides → marginOf state name kind < 0) ∧
          ∃ kind : model.Condition, 0 ≤ marginOf state name kind) ∨
      ∀ kind : model.Condition, marginOf state name kind < 0 := by
  rcases le_or_gt 0 (marginOf state name .death) with dies | lives
  · exact .inl dies
  by_cases some : ∃ kind : model.Condition, kind.Divides ∧ 0 ≤ marginOf state name kind
  · exact .inr (.inl ⟨lives, some⟩)
  push Not at some
  by_cases changes : ∃ kind : model.Condition, 0 ≤ marginOf state name kind
  · exact .inr (.inr (.inl ⟨lives, some, changes⟩))
  · exact .inr (.inr (.inr fun kind => not_le.mp fun past => changes ⟨kind, past⟩))

/-- **The names that an event of a cell changes**: its own, those of its daughters, and those of
what it sheds next. -/
def Touches (state : model.State) (name other : Name) : Prop :=
  other = name ∨ (∃ second, other = Name.daughter name second) ∨
    ∃ cell ∈ look state name, ∃ sort,
      other = Name.shed name (Encodable.encode sort) (cell.chances sort)

/-- They are the same in two states that agree on the cell. -/
theorem touches_congr {state state' : model.State} {name : Name}
    (same : look state name = look state' name) (other : Name) :
    Touches state name other ↔ Touches state' name other := by
  unfold Touches
  rw [same]

variable {state : model.State} {draws : Draws model.names.Chance} {name other : Name}

open Classical in
/-- **What is found after a division**: the daughters under their names, nothing under that of the
parent, and under any other what was there. -/
theorem look_leave_of_divides {i : state.alive} (lives : marginOf state i .death < 0)
    {kind : model.Condition} (divides : kind.Divides)
    (due : 0 ≤ marginOf state i kind) (other : Name) :
    look (leave draws state i) other =
      if other = Name.daughter i false then
        some ((model.strain (becoming state i).mark.strain).daughter
          (draws.ofDivision i) (becoming state i) i (room_of_margin divides due) false)
      else if other = Name.daughter i true then
        some ((model.strain (becoming state i).mark.strain).daughter
          (draws.ofDivision i) (becoming state i) i (room_of_margin divides due) true)
      else if other = i then none else look state other := by
  rw [leave_of_divides draws lives divides due]
  generalize next_eq : state.divide i _ _ _ _ = next
  by_cases here : other ∈ next.alive
  · rw [look_of_mem here]
    subst next_eq
    simp only [State.divide, Finset.mem_insert, Finset.mem_erase] at here
    simp only [State.divide]
    by_cases first : other = Name.daughter i false
    · rw [ite_eq_left first, ite_eq_left first]
      rfl
    rw [ite_eq_right first, ite_eq_right first]
    by_cases second : other = Name.daughter i true
    · rw [ite_eq_left second, ite_eq_left second]
      rfl
    have old := (here.resolve_left first).resolve_left second
    rw [ite_eq_right second, ite_eq_right second, ite_eq_right old.1, dite_eq_left old.2,
      look_of_mem old.2]
  · rw [look_of_notMem here]
    subst next_eq
    simp only [State.divide, Finset.mem_insert, Finset.mem_erase, not_or, not_and] at here
    rw [ite_eq_right here.1, ite_eq_right here.2.1]
    split_ifs with own
    · rfl
    · exact (look_of_notMem (here.2.2 own)).symm

open Classical in
/-- **What is found after a cell is gone**: nothing under its name, and under any other what was
there. -/
theorem look_remove (i : state.alive) (other : Name) :
    look (state.remove i) other = if other = i then none else look state other := by
  by_cases here : other ∈ (state.remove i).alive
  · rw [look_of_mem here, ite_eq_right (Finset.ne_of_mem_erase here),
      look_of_mem (Finset.mem_of_mem_erase here)]
    rfl
  · rw [look_of_notMem here]
    split_ifs with own
    · rfl
    · exact (look_of_notMem fun old => here (Finset.mem_erase.mpr ⟨own, old⟩)).symm

open Classical in
/-- **What is found after a cell changes its strain**: under its name the cell with a new mark, and
under any other what was there. -/
theorem look_change (i : state.alive) (mark : Mark model.names) (other : Name) :
    look (state.change i mark) other =
      if other = i then some { state.cell i with mark := mark } else look state other := by
  by_cases here : other ∈ state.alive
  · refine (look_of_mem (state := state.change i mark) here).trans ?_
    by_cases own : other = i
    · subst own
      rw [ite_eq_left rfl]
      exact congrArg some (state.cell_change_self i mark)
    · rw [ite_eq_right own, look_of_mem here]
      exact congrArg some (state.cell_change_of_ne i mark (j := ⟨other, here⟩)
        fun same => own (congrArg Subtype.val same))
  · have not_own : other ≠ i := fun own => here (own.symm ▸ i.2)
    rw [ite_eq_right not_own, look_of_notMem here]
    exact look_of_notMem (state := state.change i mark) here

open Classical in
/-- **What is found after a random event**: under its name what the event makes of the cell, and
under any other what was there. -/
theorem look_strike (i : state.alive) (cell : model.names.Cell) (other : Name) :
    look (state.strike i cell) other = if other = i then some cell else look state other := by
  by_cases here : other ∈ state.alive
  · refine (look_of_mem (state := state.strike i cell) here).trans ?_
    by_cases own : other = i
    · subst own
      rw [ite_eq_left rfl]
      exact congrArg some (state.cell_strike_self i cell)
    · rw [ite_eq_right own, look_of_mem here]
      exact congrArg some (state.cell_strike_of_ne i cell (j := ⟨other, here⟩)
        fun same => own (congrArg Subtype.val same))
  · have not_own : other ≠ i := fun own => here (own.symm ▸ i.2)
    rw [ite_eq_right not_own, look_of_notMem here]
    exact look_of_notMem (state := state.strike i cell) here

open Classical in
/-- **What is found after a cell sheds another**: under its name what the event makes of it, under
the name of the new cell that one, and under any other what was there. -/
theorem look_shed (i : state.alive) (cell : model.names.Cell) (fresh : Name)
    (born : model.names.Cell) (other : Name) :
    look (state.shed i cell fresh born) other =
      if other = fresh ∧ other ∉ state.alive then some born else
        if other = i then some cell else look state other := by
  rw [← look_strike]
  by_cases own : other = fresh ∧ other ∉ state.alive
  · obtain ⟨rfl, new⟩ := own
    rw [ite_eq_left ⟨rfl, new⟩]
    have here : other ∈ (state.shed i cell other born).alive := Finset.mem_insert_self _ _
    rw [look_of_mem here]
    exact congrArg some (state.cell_shed_of_notMem i cell ⟨other, here⟩ new).1
  rw [ite_eq_right own]
  by_cases here : other ∈ state.alive
  · have here' : other ∈ (state.shed i cell fresh born).alive := Finset.mem_insert_of_mem here
    rw [look_of_mem here']
    exact (congrArg some (state.cell_shed_of_mem i cell ⟨other, here'⟩ here)).trans
      (look_of_mem (state := state.strike i cell) here).symm
  · rw [look_of_notMem fun mem =>
      (Finset.mem_insert.mp mem).elim (fun same => own ⟨same, here⟩) here]
    exact (look_of_notMem (state := state.strike i cell) here).symm

open Classical in
/-- **What is found after a random event**, whether or not the cell sheds a particle. -/
theorem look_chanceOf (i : state.alive) (sort : model.names.Chance) (other : Name) :
    look (chanceOf draws state i sort) other =
      if (other = Name.shed i (Encodable.encode sort) ((state.cell i).chances sort) ∧
          other ∉ state.alive) ∧ (bornOf draws state i sort).isSome then
        bornOf draws state i sort
      else if other = i then some (struckOf draws state i sort) else look state other := by
  unfold chanceOf
  cases sheds : bornOf draws state i sort with
  | none => simpa using look_strike i _ other
  | some born =>
    refine (look_shed i _ _ born other).trans ?_
    simp

/-- **A cell to which something is due, and which meets no condition, has a random event.** -/
theorem IsDueTo.exists_sortOf (due : IsDueTo draws state name)
    (stays : ∀ kind : model.Condition, marginOf state name kind < 0) :
    ∃ sort, sortOf (fun sort => 0 ≤ excessOf draws state name (.inr sort)) = some sort := by
  obtain ⟨kind | sort, past⟩ := due
  · exact absurd past (not_le.mpr (stays kind))
  · obtain ⟨sort, happens, _⟩ := Model.exists_sortOf
      (due := fun sort => 0 ≤ excessOf draws state name (.inr sort)) ⟨sort, past⟩
    exact ⟨sort, happens⟩

/-- **An event leaves all other names as they are.** -/
theorem look_leave_of_ne (due : IsDueTo draws state name)
    (apart : ¬ Touches state name other) :
    look (leave draws state name) other = look state other := by
  let i : state.alive := ⟨name, due.mem⟩
  obtain ⟨own, others⟩ := not_or.mp apart
  obtain ⟨daughters, shed⟩ := not_or.mp others
  push Not at daughters
  rcases event_cases state name with
    dies | ⟨lives, kind, divides, past⟩ | ⟨lives, whole, k, past⟩ | stays
  · rw [show leave draws state name = _ from leave_of_dies (i := i) draws dies, look_remove,
      ite_eq_right own]
  · refine (look_leave_of_divides (i := i) lives divides past other).trans ?_
    rw [ite_eq_right (daughters false), ite_eq_right (daughters true), ite_eq_right own]
  · rw [show leave draws state name = _ from leave_of_changes (i := i) draws lives whole past,
      look_change, ite_eq_right own]
  · obtain ⟨sort, happens⟩ := due.exists_sortOf stays
    rw [show leave draws state name = _ from leave_of_sortOf (i := i) draws stays happens,
      look_chanceOf, ite_eq_right own, ite_eq_right]
    exact fun same => shed ⟨_, look_of_mem due.mem, sort, same.1.1⟩

/-- **What an event puts under the names that it changes** depends on its cell and on what is due to
it. -/
theorem look_leave_congr {state' : model.State} (due : IsDueTo draws state name)
    (dues : ∀ cause, 0 ≤ excessOf draws state name cause ↔ 0 ≤ excessOf draws state' name cause)
    (agree : ∀ other, Touches state name other → look state other = look state' other)
    (touches : Touches state name other) :
    look (leave draws state name) other = look (leave draws state' name) other := by
  have same := agree name (.inl rfl)
  have margins (kind : model.Condition) :
      0 ≤ marginOf state name kind ↔ 0 ≤ marginOf state' name kind := dues (.inl kind)
  have before {kind : model.Condition} (negative : marginOf state name kind < 0) :
      marginOf state' name kind < 0 :=
    not_le.mp (mt (margins kind).mpr (not_le.mpr negative))
  have due' : IsDueTo draws state' name := due.imp fun cause => (dues cause).mp
  let i : state.alive := ⟨name, due.mem⟩
  let i' : state'.alive := ⟨name, due'.mem⟩
  have cell_eq : state.cell i = state'.cell i' := by
    rw [look_of_mem due.mem, look_of_mem due'.mem] at same
    exact Option.some.inj same
  rcases event_cases state name with
    dies | ⟨lives, kind, divides, past⟩ | ⟨lives, whole, k, past⟩ | stays
  · rw [show leave draws state name = _ from leave_of_dies (i := i) draws dies,
      show leave draws state' name = _ from leave_of_dies (i := i') draws ((margins _).mp dies),
      look_remove, look_remove, agree other touches]
  · have past' : 0 ≤ marginOf state' name kind := (margins kind).mp past
    refine (look_leave_of_divides (i := i) lives divides past other).trans
      (Eq.trans ?_ (look_leave_of_divides (i := i') (before lives) divides past' other).symm)
    have born (next next' : model.names.Cell) (room room') (alike : next = next')
        (second : Bool) :
        (model.strain next.mark.strain).daughter (draws.ofDivision name) next name room second =
          (model.strain next'.mark.strain).daughter (draws.ofDivision name) next' name room'
            second := by
      subst alike
      rfl
    have daughters := born (becoming state i) (becoming state' i')
      (room_of_margin (i := i) divides past)
      (room_of_margin (i := i') divides past') (becoming_congr cell_eq margins)
    by_cases first : other = Name.daughter name false
    · exact (ite_eq_left first).trans
        ((congrArg some (daughters false)).trans (ite_eq_left first).symm)
    refine (ite_eq_right first).trans (Eq.trans ?_ (ite_eq_right first).symm)
    by_cases second : other = Name.daughter name true
    · exact (ite_eq_left second).trans
        ((congrArg some (daughters true)).trans (ite_eq_left second).symm)
    refine (ite_eq_right second).trans (Eq.trans ?_ (ite_eq_right second).symm)
    exact congrArg (fun found => if other = name then none else found) (agree other touches)
  · rw [show leave draws state name = _ from leave_of_changes (i := i) draws lives whole past,
      show leave draws state' name = _ from leave_of_changes (i := i') draws (before lives)
        (fun kind divides => before (whole kind divides)) ((margins _).mp past),
      look_change, look_change, agree other touches, cell_eq, becoming_congr cell_eq margins]
  · obtain ⟨sort, happens⟩ := due.exists_sortOf stays
    have happens' : sortOf (fun sort => 0 ≤ excessOf draws state' name (.inr sort)) =
        some sort := by
      rw [← happens]
      exact congrArg sortOf (funext fun sort => propext (dues (.inr sort)).symm)
    have struck : struckOf draws state i sort = struckOf draws state' i' sort :=
      congrArg (fun cell => model.struck cell sort (draws.ofChance name cell sort)) cell_eq
    have born : bornOf draws state i sort = bornOf draws state' i' sort :=
      congrArg (fun cell => model.shedBy cell sort (draws.ofChance name cell sort)) cell_eq
    rw [show leave draws state name = _ from leave_of_sortOf (i := i) draws stays happens,
      show leave draws state' name = _ from leave_of_sortOf (i := i') draws
        (fun kind => before (stays kind)) happens',
      look_chanceOf, look_chanceOf, agree other touches, struck, born, cell_eq]
    have here : other ∈ state.alive ↔ other ∈ state'.alive := by
      rw [mem_alive_iff, mem_alive_iff, agree other touches]
    exact if_congr (and_congr_left' (and_congr_right' (not_congr here))) rfl rfl

/-! ### Two events -/

/-- **A state keeps its events apart** if the event of one cell leaves what is due to another as it
was, where something is due to both. -/
def KeepsApart (draws : Draws model.names.Chance) (state : model.State) : Prop :=
  ∀ name, IsDueTo draws state name → ∀ other ≠ name, IsDueTo draws state other → ∀ cause,
    0 ≤ excessOf draws (leave draws state name) other cause ↔ 0 ≤ excessOf draws state other cause

/-- An event leaves the signals as they are. -/
theorem leave_c : (leave draws state name).c = state.c := by
  unfold leave
  split_ifs
  · unfold Events.after
    split_ifs
    exacts [jump_c _ _ _, model.chance_c _ _ _ _, rfl]
  · rfl

section Two

variable {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach state)
  {first second : Name} (due : IsDueTo draws state first) (due' : IsDueTo draws state second)
  (apart : first ≠ second)
include inRange due due' apart

/-- Two cells change different names. -/
theorem not_touches_both {name : Name} (touches : Touches state first name) :
    ¬ Touches state second name := by
  have fresh (i : state.alive) (side : Bool) : Name.daughter i side ∉ state.alive :=
    inRange.orderly.isFresh i side
  have shed (i : state.alive) (cell) (found : cell ∈ look state i) (sort) :
      Name.shed i (Encodable.encode sort) (cell.chances sort) ∉ state.alive := by
    cases (Option.some.inj ((look_of_mem i.2).symm.trans found) : state.cell i = cell)
    exact inRange.orderly.shed_notMem i sort
  intro touches'
  rcases touches with rfl | ⟨side, rfl⟩ | ⟨cell, found, sort, rfl⟩ <;>
  rcases touches' with same | ⟨side', same⟩ | ⟨cell', found', sort', same⟩
  · exact apart same
  · exact fresh ⟨second, due'.mem⟩ side' (same ▸ due.mem)
  · exact shed ⟨second, due'.mem⟩ _ found' sort' (same ▸ due.mem)
  · exact fresh ⟨first, due.mem⟩ side (same ▸ due'.mem)
  · exact apart (List.append_inj_left' same rfl)
  · exact apart (List.append_inj_left' same rfl)
  · exact shed ⟨first, due.mem⟩ _ found sort (same ▸ due'.mem)
  · exact apart (List.append_inj_left' same rfl)
  · exact apart (List.append_inj_left' same rfl)

/-- **An event of one cell leaves another as it is.** -/
theorem look_leave_other : look (leave draws state first) second = look state second :=
  look_leave_of_ne due fun touches => not_touches_both inRange due due' apart touches (.inl rfl)

omit inRange in
/-- **An event of one cell leaves that of another due.** -/
theorem IsDueTo.leave (keeps : KeepsApart draws state) :
    IsDueTo draws (leave draws state first) second :=
  due'.imp fun cause => (keeps first due second apart.symm due' cause).mpr

/-- **Two events that are due at once commute.** -/
theorem leave_comm (keeps : KeepsApart draws state) :
    Model.leave draws (Model.leave draws state first) second =
      Model.leave draws (Model.leave draws state second) first := by
  have after := IsDueTo.leave due due' apart keeps
  have after' := IsDueTo.leave due' due apart.symm keeps
  -- an event of one leaves the names that one of the other changes as they are
  have names := touches_congr (look_leave_other inRange due due' apart)
  have names' := touches_congr (look_leave_other inRange due' due apart.symm)
  refine eq_of_look ?_ ?_ fun name => ?_
  · simp only [leave_t]
  · simp only [leave_c]
  by_cases one : Touches state first name
  · have other := not_touches_both inRange due due' apart one
    rw [look_leave_of_ne after (mt (names name).mp other)]
    exact look_leave_congr due
      (fun cause => (keeps second due' first apart due cause).symm)
      (fun name changed => (look_leave_of_ne due'
        (not_touches_both inRange due due' apart changed)).symm) one
  · rw [look_leave_of_ne after' (mt (names' name).mp one)]
    by_cases two : Touches state second name
    · exact (look_leave_congr due'
        (fun cause => (keeps first due second apart.symm due' cause).symm)
        (fun name changed => (look_leave_of_ne due
          (not_touches_both inRange due' due apart.symm changed)).symm) two).symm
    · rw [look_leave_of_ne after (mt (names name).mp two),
        look_leave_of_ne due one, look_leave_of_ne due' two]

end Two

end MicroSimulator.Model

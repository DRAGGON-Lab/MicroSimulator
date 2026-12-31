module

public import MicroSimulator.WellPosedness.Clean.Courses /- hasDerivAt_course, past_wait -/
public import MicroSimulator.WellPosedness.Measurability.Outcome /- step, steps_inRange -/

/-!
# A wait is used once, and decides nothing before

This module is about every document, whatever its cells do. Each random event of a cell has a wait
of its own, by the name of the cell, the sort of the event, and its number. The event comes when the
cell has waited that long.

A wait is used at most once. A cell that has had the event waits for the next of its sort, which has
another number. And no cell gets a name that was there before: a daughter and a particle are named
for the cell from which they come, and a cell divides once and counts what it sheds. `IsUsed` says
that a wait is not to be used any more, and it stays so while time passes and through all events,
`IsUsed.advance` and `IsUsed.leave`.

No event brings a random event closer, `wait_of_leave`. The cell of the event waits on for all that
it did not have, and a new cell has waited for nothing.

A wait decides nothing before it is over. Two colonies whose draws differ in one wait alone,
`Agree`, take the same steps as long as neither comes to it, `afterSteps_agree`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws draws' : Draws model.names.Chance}
  {state : model.State} {T : ℝ}

/-! ### What an event does to the waits -/

/-- **An event is one on a condition or a random one**, and a random one only where the cell meets
no condition. -/
theorem leave_isAfter (inRange : ∃ reach, InRange limits reach state) {name : Name}
    (due : IsDueTo draws state name) :
    (leave draws state name).IsAfterEvent state ⟨name, due.mem⟩ ∨
      ∃ sort, 0 ≤ excessOf draws state name (.inr sort) ∧
        (∀ kind : model.Condition, marginOf state name kind < 0) ∧
          (leave draws state name).IsAfterChance state ⟨name, due.mem⟩ sort := by
  obtain ⟨_, inRange⟩ := inRange
  let i : state.alive := ⟨name, due.mem⟩
  by_cases met : ∃ kind : model.Condition, 0 ≤ marginOf state name kind
  · left
    have met' : ∃ kind, 0 ≤ model.events.margin (settled state) i kind :=
      met.imp fun kind past => past.trans_eq (marginOf_eq i kind)
    rw [show leave draws state name = _ from leave_eq draws i]
    unfold Events.after
    rw [ite_eq_left met']
    exact model.events.after_jump (settled state) i _ (inRange.orderly.isFresh i)
  · right
    have stays (kind : model.Condition) : marginOf state name kind < 0 :=
      not_le.mp fun past => met ⟨kind, past⟩
    obtain ⟨sort, past⟩ : ∃ sort, 0 ≤ excessOf draws state name (.inr sort) := by
      obtain ⟨kind | sort, past⟩ := due
      exacts [absurd past (not_le.mpr (stays kind)), ⟨sort, past⟩]
    obtain ⟨sort, happens, past⟩ :=
      exists_sortOf (due := fun sort => 0 ≤ excessOf draws state name (.inr sort)) ⟨sort, past⟩
    refine ⟨sort, past, stays, ?_⟩
    rw [show leave draws state name = _ from leave_of_sortOf (i := i) draws stays happens]
    exact model.events.after_chance (settled state) i sort _

/-- **No event brings a random event closer**: what a cell has waited too long for after it, she had
before, by as much. -/
theorem wait_of_leave (inRange : ∃ reach, InRange limits reach state)
    (wait_pos : ∀ event, 0 < (draws event).1) {name : Name} (due : IsDueTo draws state name)
    {other : Name} {event : model.names.Chance × ℕ}
    (after : 0 ≤ past draws (leave draws state name) (other, some event)) :
    past draws (leave draws state name) (other, some event) =
      past draws state (other, some event) := by
  obtain ⟨sort, count⟩ := event
  have here := mem_of_look (awaits_of_past after).choose_spec.1
  have positive := wait_pos (other, some (sort, count))
  rw [past_wait here] at after ⊢
  have counted : ((leave draws state name).cell ⟨other, here⟩).chances sort = count := by
    by_contra not
    rw [ite_eq_right not] at after
    linarith
  rw [ite_eq_left counted] at after ⊢
  have old (before : other ∈ state.alive)
      (chances : ((leave draws state name).cell ⟨other, here⟩).chances sort =
        (state.cell ⟨other, before⟩).chances sort)
      (waited : ((leave draws state name).cell ⟨other, here⟩).waited sort =
        (state.cell ⟨other, before⟩).waited sort) :
      ((leave draws state name).cell ⟨other, here⟩).waited sort -
        (draws (other, some (sort, count))).1 = past draws state (other, some (sort, count)) := by
    rw [past_wait before, ite_eq_left (chances.symm.trans counted), waited]
  have new (zero : ((leave draws state name).cell ⟨other, here⟩).waited = 0) : False := by
    rw [zero, Pi.zero_apply] at after
    linarith
  rcases leave_isAfter inRange due with event | ⟨struck, -, -, chance⟩
  · by_cases before : other ∈ state.alive
    swap
    · exact (new (event.waited_born ⟨other, here⟩ before)).elim
    by_cases own : other = name
    · subst own
      exact old before (congrFun (event.chances_acting ⟨other, here⟩ rfl) sort)
        (congrFun (event.waited_acting ⟨other, here⟩ rfl) sort)
    · exact old before (congrFun (event.chances_other ⟨other, here⟩ before own) sort)
        (congrFun (event.waited_other ⟨other, here⟩ before own) sort)
  · by_cases before : other ∈ state.alive
    swap
    · exact (new (chance.waited_born ⟨other, here⟩ before)).elim
    by_cases own : other = name
    · subst own
      have chances := congrFun (chance.chances_acting ⟨other, here⟩ rfl) sort
      have waited := congrFun (chance.waited_acting ⟨other, here⟩ rfl) sort
      by_cases same : sort = struck
      · subst same
        rw [Function.update_self] at waited
        rw [waited] at after
        linarith
      · rw [Function.update_of_ne same] at chances waited
        exact old before chances waited
    · exact old before (congrFun (chance.chances_other ⟨other, here⟩ before own) sort)
        (congrFun (chance.waited_other ⟨other, here⟩ before own) sort)

/-- An event takes no random event back. -/
theorem chances_le_leave (inRange : ∃ reach, InRange limits reach state) {name : Name}
    (due : IsDueTo draws state name) (here : name ∈ (leave draws state name).alive)
    (sort : model.names.Chance) : (state.cell ⟨name, due.mem⟩).chances sort ≤
      ((leave draws state name).cell ⟨name, here⟩).chances sort := by
  rcases leave_isAfter inRange due with event | ⟨struck, -, -, chance⟩
  · exact (congrFun (event.chances_acting ⟨name, here⟩ rfl) sort).ge
  · rw [chance.chances_acting ⟨name, here⟩ rfl]
    by_cases same : sort = struck
    · subst same
      rw [Function.update_self]
      exact Nat.le_succ _
    · rw [Function.update_of_ne same]

/-! ### What is used -/

/-- **A name is taken** once no cell can be given it any more: what would lead to it from a living
cell is a particle that the cell has shed already. -/
def IsTaken (state : model.State) (name : Name) : Prop :=
  ∀ i : state.alive, ∀ k rest, name = (i : Name) ++ k :: rest →
    ∃ sort, ∃ count < (state.cell i).chances sort, k = Name.shedNumber (Encodable.encode sort) count

/-- **What is drawn for an event is used** if its cell cannot be born any more, and has had the
event if she lives. A cell that has divided does not live. -/
def IsUsed (state : model.State) (key : Key model) : Prop :=
  IsTaken state key.1 ∧ ∀ i : state.alive, (i : Name) = key.1 →
    ∃ event, key.2 = some event ∧ event.2 < (state.cell i).chances event.1

/-- The name of a living cell is taken. -/
theorem isTaken_of_mem (inRange : ∃ reach, InRange limits reach state) {name : Name}
    (here : name ∈ state.alive) : IsTaken state name := by
  obtain ⟨_, inRange⟩ := inRange
  exact fun i k rest same => inRange.orderly.apart i ⟨name, here⟩ k rest same

/-- A wait that is used is not awaited. -/
theorem IsUsed.not_awaits {name : Name} {event : model.names.Chance × ℕ}
    (used : IsUsed state (name, some event)) : ¬ Awaits state (name, some event) := by
  rintro ⟨cell, found, same⟩
  have here := mem_of_look found
  have cell_eq := Option.some.inj ((look_of_mem here).symm.trans found)
  obtain ⟨_, eq, this⟩ := used.2 ⟨name, here⟩ rfl
  obtain rfl := Option.some.inj eq
  rw [cell_eq, same] at this
  exact lt_irrefl _ this

/-- What a cell gives a name to next is not taken before. -/
private theorem not_touched {other : Name} (taken : IsTaken state other) {name : Name}
    (here : name ∈ state.alive) (rest : Name) :
    (∀ second, other ≠ Name.daughter name second ++ rest) ∧
      ∀ sort, other ≠
        Name.shed name (Encodable.encode sort)
          ((state.cell ⟨name, here⟩).chances sort) ++ rest := by
  constructor
  · intro second same
    obtain ⟨sort, count, -, eq⟩ := taken ⟨name, here⟩ second.toNat rest (by
      simpa [Name.daughter] using same)
    exact Name.toNat_ne_shedNumber _ _ _ eq
  · intro sort same
    obtain ⟨sort', count, less, eq⟩ := taken ⟨name, here⟩ _ rest (by
      simpa [Name.shed] using same)
    obtain ⟨sort_eq, count_eq⟩ := Name.shedNumber_inj.mp eq
    cases Encodable.encode_injective sort_eq
    omega

/-- A living cell after an event was there, unless the event made her. -/
private theorem old_or_new (inRange : ∃ reach, InRange limits reach state) {name : Name}
    (due : IsDueTo draws state name) (j : (leave draws state name).alive) :
    (∃ i : state.alive, (i : Name) = j ∧ ∀ sort, (state.cell i).chances sort ≤
      ((leave draws state name).cell j).chances sort) ∨
    (∃ second, (j : Name) = Name.daughter name second) ∨ ∃ sort, (j : Name) =
      Name.shed name (Encodable.encode sort) ((state.cell ⟨name, due.mem⟩).chances sort) := by
  by_cases touches : Touches state name j
  · rcases touches with own | daughter | ⟨cell, found, sort, eq⟩
    · obtain ⟨j, here⟩ := j
      change j = name at own
      subst own
      exact .inl ⟨⟨j, due.mem⟩, rfl, chances_le_leave inRange due here⟩
    · exact .inr (.inl daughter)
    · obtain rfl := Option.some.inj ((look_of_mem due.mem).symm.trans found)
      exact .inr (.inr ⟨sort, eq⟩)
  · have same := look_leave_of_ne due touches
    rw [look_of_mem j.2] at same
    have here := mem_of_look same.symm
    refine .inl ⟨⟨j, here⟩, rfl, fun sort => ?_⟩
    rw [Option.some.inj (same.trans (look_of_mem here))]

/-- **It stays used through all events.** -/
theorem IsUsed.leave (inRange : ∃ reach, InRange limits reach state) {name : Name}
    (due : IsDueTo draws state name) {key : Key model} (used : IsUsed state key) :
    IsUsed (Model.leave draws state name) key := by
  constructor
  · intro j k rest same
    rcases old_or_new inRange due j with ⟨i, i_eq, more⟩ | ⟨second, eq⟩ | ⟨sort, eq⟩
    · obtain ⟨sort, count, less, eq⟩ := used.1 i k rest (i_eq ▸ same)
      exact ⟨sort, count, less.trans_le (more sort), eq⟩
    · exact absurd (eq ▸ same) ((not_touched used.1 due.mem _).1 second)
    · exact absurd (eq ▸ same) ((not_touched used.1 due.mem _).2 sort)
  · intro j same
    rcases old_or_new inRange due j with ⟨i, i_eq, more⟩ | ⟨second, eq⟩ | ⟨sort, eq⟩
    · obtain ⟨event, eq, less⟩ := used.2 i (i_eq.trans same)
      exact ⟨event, eq, less.trans_le (more _)⟩
    · exact absurd (same.symm.trans (eq.trans (List.append_nil _).symm))
        ((not_touched used.1 due.mem []).1 second)
    · exact absurd (same.symm.trans (eq.trans (List.append_nil _).symm))
        ((not_touched used.1 due.mem []).2 sort)

/-- The name of a living cell stays taken when it has an event. -/
theorem isTaken_leave (inRange : ∃ reach, InRange limits reach state) {name : Name}
    (due : IsDueTo draws state name) : IsTaken (Model.leave draws state name) name := by
  intro j k rest same
  have taken := isTaken_of_mem inRange due.mem
  rcases old_or_new inRange due j with ⟨i, i_eq, more⟩ | ⟨second, eq⟩ | ⟨sort, eq⟩
  · obtain ⟨sort, count, less, eq⟩ := taken i k rest (i_eq ▸ same)
    exact ⟨sort, count, less.trans_le (more sort), eq⟩
  · exact absurd (eq ▸ same) ((not_touched taken due.mem _).1 second)
  · exact absurd (eq ▸ same) ((not_touched taken due.mem _).2 sort)

/-- **It stays used while time passes.** -/
theorem IsUsed.advance (sound : model.isSound) (covered : model.isCovered)
    (inRange : ∃ reach, InRange limits reach state) {t : ℝ} (t_nonneg : 0 ≤ t) {key : Key model}
    (used : IsUsed state key) : IsUsed (Model.advance state t) key := by
  obtain ⟨_, inRange⟩ := inRange
  have chances (i : state.alive) := (advance_cell sound covered inRange t_nonneg i).2.2
  constructor
  · intro i k rest same
    obtain ⟨sort, count, less, eq⟩ := used.1 i k rest same
    exact ⟨sort, count, less.trans_eq (congrFun (chances i) sort).symm, eq⟩
  · intro i same
    obtain ⟨event, eq, less⟩ := used.2 i same
    exact ⟨event, eq, less.trans_eq (congrFun (chances i) event.1).symm⟩

/-- **An event is due where a cell meets a condition or has waited long enough.** -/
theorem isDueTo_iff_wait {name : Name} : IsDueTo draws state name ↔
    (∃ kind : model.Condition, 0 ≤ marginOf state name kind) ∨
      ∃ event, 0 ≤ past draws state (name, some event) := by
  constructor
  · intro due
    have here := due.mem
    obtain ⟨kind | sort, reached⟩ := due
    · exact .inl ⟨kind, reached⟩
    · exact .inr ⟨_, reached.trans_eq (past_chance ⟨name, here⟩ sort).symm⟩
  · rintro (⟨kind, reached⟩ | ⟨⟨sort, count⟩, reached⟩)
    · exact ⟨.inl kind, reached⟩
    · obtain ⟨cell, found, rfl⟩ := awaits_of_past reached
      have here := mem_of_look found
      obtain rfl : state.cell ⟨name, here⟩ = cell :=
        Option.some.inj ((look_of_mem here).symm.trans found)
      exact ⟨.inr sort, reached.trans_eq (past_chance ⟨name, here⟩ sort)⟩

/-- **The wait that is over is used by the event**, where it is the only one and its cell meets no
condition. -/
theorem isUsed_leave (inRange : ∃ reach, InRange limits reach state) {name : Name}
    {event : model.names.Chance × ℕ} (reached : 0 ≤ past draws state (name, some event))
    (stays : ∀ kind : model.Condition, marginOf state name kind < 0)
    (only : ∀ other, 0 ≤ past draws state (name, some other) → other = event) :
    IsUsed (Model.leave draws state name) (name, some event) := by
  have due : IsDueTo draws state name := isDueTo_iff_wait.mpr (.inr ⟨_, reached⟩)
  refine ⟨isTaken_leave inRange due, fun j own => ?_⟩
  obtain ⟨_, valid⟩ := inRange
  obtain ⟨sort, happens⟩ := due.exists_sortOf stays
  obtain ⟨sort', happens', past⟩ :=
    exists_sortOf (due := fun sort => 0 ≤ excessOf draws state name (.inr sort)) (by
      obtain ⟨kind | sort, past⟩ := due
      exacts [absurd past (not_le.mpr (stays kind)), ⟨sort, past⟩])
  obtain rfl := Option.some.inj (happens.symm.trans happens')
  have same := only _ (past.trans_eq (past_chance ⟨name, due.mem⟩ sort).symm)
  have after : (Model.leave draws state name).IsAfterChance state ⟨name, due.mem⟩ sort := by
    rw [show Model.leave draws state name = _ from
      leave_of_sortOf (i := ⟨name, due.mem⟩) draws stays happens]
    exact model.events.after_chance (settled state) ⟨name, due.mem⟩ sort _
  refine ⟨event, rfl, ?_⟩
  rw [after.chances_acting j own, ← same, Function.update_self]
  exact Nat.lt_succ_self _

/-! ### Draws that differ in one wait -/

/-- **Draws that differ in one wait alone.** -/
structure Agree (key : Key model) (draws draws' : Draws model.names.Chance) : Prop where
  /-- all other waits are the same -/
  waits : ∀ event ≠ key, (draws' event).1 = (draws event).1
  /-- so are the numbers that each event draws -/
  numbers : ∀ event, (draws' event).2 = (draws event).2

/-- They agree the other way round. -/
theorem Agree.symm {key : Key model} (agree : Agree key draws draws') : Agree key draws' draws :=
  ⟨fun event other => (agree.waits event other).symm, fun event => (agree.numbers event).symm⟩

section Replay

variable {key : Key model} (agree : Agree key draws draws')
include agree

/-- **All other random events are as far off.** -/
theorem past_agree {name : Name} {event : model.names.Chance × ℕ}
    (different : (name, some event) ≠ key) :
    past draws' state (name, some event) = past draws state (name, some event) := by
  have same : threshold draws' state (name, some event) =
      threshold draws state (name, some event) := agree.waits _ different
  simp only [past, same]

/-- What is due is the same, where neither has come to the wait. -/
theorem isDueTo_agree (before : past draws state key < 0) (before' : past draws' state key < 0)
    (name : Name) : IsDueTo draws' state name ↔ IsDueTo draws state name := by
  rw [isDueTo_iff_wait, isDueTo_iff_wait]
  refine or_congr_right (exists_congr fun event => ?_)
  by_cases own : (name, some event) = key
  · exact iff_of_false (not_le.mpr (own ▸ before')) (not_le.mpr (own ▸ before))
  · rw [past_agree agree own]

/-- **An event leaves the same**, where neither has come to the wait. -/
theorem leave_agree (before : past draws state key < 0) (before' : past draws' state key < 0)
    {name : Name} (due : IsDueTo draws state name) :
    leave draws' state name = leave draws state name := by
  let i : state.alive := ⟨name, due.mem⟩
  by_cases met : ∃ kind : model.Condition, 0 ≤ marginOf state name kind
  · have met' : ∃ kind, 0 ≤ model.events.margin (settled state) i kind :=
      met.imp fun kind past => past.trans_eq (marginOf_eq i kind)
    rw [show leave draws state name = _ from leave_eq draws i,
      show leave draws' state name = _ from leave_eq draws' i]
    unfold Events.after
    rw [ite_eq_left met', ite_eq_left met']
    exact congrArg (model.events.jump (settled state) i) (agree.numbers (name, none))
  · have stays (kind : model.Condition) : marginOf state name kind < 0 :=
      not_le.mp fun past => met ⟨kind, past⟩
    obtain ⟨sort, happens⟩ := due.exists_sortOf stays
    have happens' : sortOf (fun sort => 0 ≤ excessOf draws' state name (.inr sort)) =
        some sort := by
      rw [← happens]
      refine congrArg sortOf (funext fun sort => propext ?_)
      rw [← past_chance (draws := draws) i, ← past_chance (draws := draws') i]
      by_cases own : ((i : Name), some (sort, (state.cell i).chances sort)) = key
      · exact iff_of_false (not_le.mpr (own ▸ before')) (not_le.mpr (own ▸ before))
      · rw [past_agree agree own]
    rw [show leave draws state name = _ from leave_of_sortOf (i := i) draws stays happens,
      show leave draws' state name = _ from leave_of_sortOf (i := i) draws' stays happens']
    have numbers : draws'.ofChance i (state.cell i) sort = draws.ofChance i (state.cell i) sort :=
      agree.numbers _
    unfold chanceOf bornOf struckOf
    rw [numbers]

end Replay

/-! ### Steps -/

/-- **The state at the next event**, before it comes. -/
noncomputable def atNext (draws : Draws model.names.Chance) (state : model.State) : model.State :=
  advance state (firstTime draws state)

/-- **What is drawn for an event does not decide the next one**: that of the step is another. -/
def Holds (T : ℝ) (draws : Draws model.names.Chance) (state : model.State) (key : Key model) :
    Prop :=
  IsDueBy T draws state → past draws (atNext draws state) key < 0

/-- The state after a number of steps. -/
noncomputable def afterSteps (T : ℝ) (draws : Draws model.names.Chance) (start : model.State)
    (n : ℕ) : model.State :=
  (step T draws)^[n] start

section Step

variable (sound : model.isSound) (covered : model.isCovered)
  {key : Key model}
include sound covered

/-- Where one has its next event, the other has one no later. -/
private theorem firstTime_le_of_agree (agree : Agree key draws draws')
    (inRange : ∃ reach, InRange limits reach state)
    (due : IsDueBy T draws state) (holds : Holds T draws state key) :
    IsDueBy T draws' state ∧ firstTime draws' state ≤ firstTime draws state := by
  obtain ⟨some, le⟩ := (isDueBy_iff sound covered inRange).mp due
  obtain ⟨nonneg, name, here⟩ := (isLeast_firstTime sound covered inRange some).1
  have here' : IsDueTo draws' (advance state (firstTime draws state)) name := by
    refine isDueTo_iff_wait.mpr ((isDueTo_iff_wait.mp here).imp_right fun ⟨event, reached⟩ => ?_)
    have other : (name, Option.some event) ≠ key := fun own =>
      absurd reached (not_le.mpr (own ▸ holds due))
    exact ⟨event, reached.trans_eq (past_agree agree other).symm⟩
  have some' : (dueTimes draws' state).Nonempty := ⟨_, nonneg, name, here'⟩
  have first := (isLeast_firstTime sound covered inRange some').2 ⟨nonneg, name, here'⟩
  exact ⟨(isDueBy_iff sound covered inRange).mpr ⟨some', first.trans le⟩, first⟩

/-- **Both take the same step**, where neither comes to the wait. -/
theorem step_agree (agree : Agree key draws draws')
    (inRange : ∃ reach, InRange limits reach state)
    (holds : Holds T draws state key) (holds' : Holds T draws' state key) :
    step T draws' state = step T draws state := by
  have forth := firstTime_le_of_agree (T := T) sound covered agree inRange
  have back := firstTime_le_of_agree (T := T) sound covered agree.symm inRange
  unfold step
  by_cases due : IsDueBy T draws state
  swap
  · rw [ite_eq_right due, ite_eq_right fun due' => due (back due' holds').1]
  obtain ⟨due', le⟩ := forth due holds
  have time := le_antisymm le (back due' holds').2
  rw [ite_eq_left due, ite_eq_left due', time]
  obtain ⟨some, -⟩ := (isDueBy_iff sound covered inRange).mp due
  have least := isLeast_firstTime sound covered inRange some
  have before := holds due
  have before' := holds' due'
  unfold atNext at before before'
  rw [time] at before'
  have dues := isDueTo_agree agree before before'
  have one := isFirst_chosen (draws := draws) least.1.2
  have one' := isFirst_chosen (draws := draws')
    (least.1.2.imp fun name => (dues name).mpr)
  have chosen := one'.unique
    ⟨(dues _).mpr one.1, fun other less due => one.2 other less ((dues other).mp due)⟩
  rw [chosen]
  exact leave_agree agree before before' one.1

/-- **They stay the same**, as long as neither comes to the wait. -/
theorem afterSteps_agree (agree : Agree key draws draws') {start : model.State}
    (inRange : start ∈ statesInRange limits) (early : start.t ≤ T) (n : ℕ)
    (holds : ∀ k < n, Holds T draws (afterSteps T draws start k) key)
    (holds' : ∀ k < n, Holds T draws' (afterSteps T draws' start k) key) :
    afterSteps T draws' start n = afterSteps T draws start n := by
  induction n with
  | zero => rfl
  | succ n before =>
    have same := before
      (fun k k_lt => holds k (by omega)) fun k k_lt => holds' k (by omega)
    have now := holds' n (by omega)
    rw [same] at now
    have next := step_agree sound covered agree
      (steps_inRange sound covered inRange early n).1 (holds n (by omega)) now
    unfold afterSteps at same ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', same]
    exact next

end Step

end MicroSimulator.Model

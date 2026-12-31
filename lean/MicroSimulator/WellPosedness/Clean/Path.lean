module

public import MicroSimulator.WellPosedness.Clean.Numbers /- HitsNoEdge -/
public import MicroSimulator.WellPosedness.Clean.Replay /- GoesWrong, atNext_facts -/

/-!
# Where nothing goes wrong

The path of a history is clean if all of its events are, `exists_path_of_not_goesWrong`. Its events
are of three kinds. Those for which a number was drawn come alone if nothing goes wrong, since no
other cell is at a level or due to die at the same instant. A cell passes her level then, and no
other is just at one after the event, `clean_step`.

The second kind is a death. It comes at a level that the document states, such as the end of a
channel. This can be just the place where a cell comes to rest, and nothing that is drawn need
prevent it. So of the deaths something has to be known, `DiesCleanly`: a cell that is due to die
would at once be past the condition if she went on, and the time is not over just then. Several
cells may die at one instant.

The third kind comes to cells that are longer than where they divide. Founders can be so right at
the start, and daughters when they are born, and several of these events can fall at one instant. A
cell that is longer by any amount stays so for a while, so she passes her level, and as no cell
hangs by a joint the events of two of them do not disturb each other. What has to be excluded is
that a cell is just as long as where she divides, or too long and due to die as well. `IsOffEdge`
says that no cell is. An event leaves it true, `IsOffEdge.leave`, since no daughter is born just as
long as where she divides, `HitsNone`. So the events of this instant are clean, `IsOffEdge.passes`,
and once all of them have come no cell is at a level.

An event that comes alone goes wrong only if it had not been due before, as `GoesWrong` asks. This
holds because an event that has been due is settled for good, `IsSettled`. It has come, or it is one
of a cell that is too long and still to divide.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws : Draws model.names.Chance}
  {state : model.State} {T : ℝ}

/-- **A cell that is due to die passes the condition**: she would at once be past it if she went
on. -/
def DiesAtOnce (state : model.State) : Prop :=
  ∀ name, 0 ≤ marginOf state name .death →
    ∃ δ > 0, ∀ t ∈ Ioc 0 δ, 0 < marginOf (advance state t) name .death

/-- **The events of a state can be clean**: a cell that is due to die passes the condition, and no
number that is drawn is on an edge. -/
def IsPassable (draws : Draws model.names.Chance) (state : model.State) : Prop :=
  DiesAtOnce state ∧ HitsNone draws state

/-- **The deaths of a history up to `T` are clean**, in whatever order those of one instant come. -/
structure DiesCleanly (T : ℝ) (draws : Draws model.names.Chance) (start : model.State) : Prop where
  /-- no founder is due to die -/
  starts : ∀ name, marginOf start name .death < 0
  /-- a cell that is due to die passes the condition -/
  passes : ∀ n, IsDueBy T draws (afterSteps T draws start n) →
    ∀ now, Follows draws (atNext draws (afterSteps T draws start n)) now → DiesAtOnce now
  /-- the time is not over just then -/
  early : ∀ n, IsDueBy T draws (afterSteps T draws start n) →
    (∃ name, 0 ≤ marginOf (atNext draws (afterSteps T draws start n)) name .death) →
      (afterSteps T draws start n).t + firstTime draws (afterSteps T draws start n) < T

/-- Where no cell dies on a condition, none is due to. -/
theorem marginOf_death_neg (never : model.neverDies) (state : model.State) (name : Name) :
    marginOf state name .death < 0 := by
  by_cases here : name ∈ state.alive
  swap
  · simp [marginOf, here]
  have none := Option.isNone_iff_eq_none.mp
    (of_decide_eq_true never (state.cell ⟨name, here⟩).mark.strain)
  rw [marginOf_eq ⟨name, here⟩]
  change (model.strain (state.cell ⟨name, here⟩).mark.strain).marginOf _
    (model.strain (state.cell ⟨name, here⟩).mark.strain).death < 0
  rw [none]
  simp [Strain.marginOf]

/-- **So its deaths are clean.** -/
theorem diesCleanly_of_neverDies (never : model.neverDies) (start : model.State) :
    DiesCleanly T draws start where
  starts := marginOf_death_neg never start
  passes _ _ now _ name dies := absurd dies (not_le.mpr (marginOf_death_neg never now name))
  early _ _ := fun ⟨name, dies⟩ => absurd dies (not_le.mpr (marginOf_death_neg never _ name))

section Path

variable (drawn : model.drawsLengths) (sound : model.isSound) (covered : model.isCovered)
include drawn sound covered

omit sound covered in
/-- No event of such a colony is on an edge, since no lineage is attached. -/
theorem not_isOnEdge_of_drawn (passable : IsPassable draws state) (i : state.alive)
    (cause : model.Condition ⊕ model.names.Chance) : ¬ IsOnEdge draws state i cause := by
  intro edge
  have attached := (passable.2.edges i cause edge).2.1
  rw [((drawsLengths_facts drawn).2 _).anchors] at attached
  exact absurd attached (by simp)

omit sound covered in
/-- **A cell that is due to die and at no level** has one cause for her event, and passes it. -/
theorem exists_cause_of_dies
    (simple : IsSimple limits state) (passable : IsPassable draws state) {name : Name}
    (dies : 0 ≤ marginOf state name .death) (below : ∀ event, past draws state (name, event) < 0) :
    ∃ cause : model.Condition ⊕ model.names.Chance,
      (∀ other, 0 ≤ excessOf draws state name other → other = cause) ∧
        (∀ i : state.alive, i = name → ¬ IsOnEdge draws state i cause) ∧
        ∃ δ > 0, ∀ t ∈ Ioc 0 δ, 0 < excessOf draws (advance state t) name cause := by
  have due : IsDueTo draws state name := ⟨.inl .death, dies⟩
  refine ⟨.inl .death, fun other reached => ?_, fun i _ =>
    not_isOnEdge_of_drawn drawn passable i _, passable.1 name dies⟩
  obtain kind | sort := other
  · by_contra different
    by_cases length : kind = .divisionLength
    · subst length
      exact absurd (reached.trans_eq (past_division (draws := draws) drawn simple name).symm)
        (not_le.mpr (below none))
    · exact absurd reached (not_le.mpr (marginOf_neg_of_drawn drawn simple name length
        fun same => different (congrArg _ same)))
  · exact absurd (reached.trans_eq (past_chance ⟨name, due.mem⟩ sort).symm)
      (not_le.mpr (below _))

omit sound covered in
/-- **Where no cell is at a level**, none is after a death, and the deaths of the instant are
passed and kept apart. -/
theorem IsQuiet.passes (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits state)
    (short : HasShortDaughters state) (quiet : IsQuiet draws state)
    (passable : ∀ now, Follows draws state now → IsPassable draws now) {now : model.State}
    (follows : Follows draws state now) :
    IsQuiet draws now ∧ Passes draws now ∧ KeepsApart draws now := by
  have all : IsSimple limits now ∧ HasShortDaughters now ∧ IsQuiet draws now := by
    induction follows with
    | none => exact ⟨simple, short, quiet⟩
    | event _ due before =>
      obtain ⟨simple, short, quiet⟩ := before
      refine ⟨simple.leave drawn wait_pos due, short.leave drawn simple due,
        fun key => not_le.mp fun reached => ?_⟩
      rcases past_of_leave drawn simple due wait_pos short reached with same | ⟨divides, -⟩
      · exact absurd (same ▸ reached) (not_le.mpr (quiet key))
      · exact absurd divides (not_le.mpr (quiet _))
  obtain ⟨simple, -, quiet⟩ := all
  obtain ⟨_, inRange⟩ := simple.inRange
  refine ⟨quiet, fun name due => ?_, keepsApart_of_free inRange fun i _ => simple.free i⟩
  rcases (isDueTo_iff_past drawn simple).mp due with dies | ⟨event, reached⟩
  · exact exists_cause_of_dies drawn simple (passable now follows) dies fun _ => quiet _
  · exact absurd reached (not_le.mpr (quiet _))

/-! ### Cells that are longer than where they divide -/

/-- **No cell is just at a level**, and none has waited as long as was drawn. A cell may be longer
than where she divides, and is not due to die then. -/
def IsOffEdge (draws : Draws model.names.Chance) (state : model.State) : Prop :=
  (∀ name, past draws state (name, none) ≠ 0) ∧
    (∀ name event, past draws state (name, some event) < 0) ∧
      ∀ name, 0 ≤ past draws state (name, none) → marginOf state name .death < 0

omit drawn sound covered in
/-- What has come is a length. -/
theorem IsOffEdge.pos (off : IsOffEdge draws state) {key : Key model}
    (reached : 0 ≤ past draws state key) : key = (key.1, none) ∧ 0 < past draws state key := by
  obtain ⟨name, _ | event⟩ := key
  · exact ⟨rfl, reached.lt_of_ne (off.1 name).symm⟩
  · exact absurd reached (not_le.mpr (off.2.1 name event))

omit sound covered in
/-- **A cell that is past a level after an event** was past it before, by as much, or she is born
past where she divides, and then not just at it and not due to die. -/
theorem past_or_born (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits state)
    (short : HasShortDaughters state) (edges : HitsNone draws state) {name : Name}
    (due : IsDueTo draws state name) {key : Key model}
    (reached : 0 ≤ past draws (leave draws state name) key) :
    past draws (leave draws state name) key = past draws state key ∨
      (key.2 = none ∧ past draws (leave draws state name) key ≠ 0 ∧
        marginOf (leave draws state name) key.1 .death < 0) := by
  rcases past_of_leave drawn simple due wait_pos short reached with
    same | ⟨divides, no, lives, second, eq⟩
  · exact .inl same
  refine .inr ⟨no, fun zero => edges.born ⟨name, due.mem⟩ _
    ⟨?_, second, sub_eq_zero.mp (eq.symm.trans zero)⟩, lives⟩
  obtain ⟨cell, found, some⟩ := awaits_of_past divides
  obtain rfl := Option.some.inj ((look_of_mem due.mem).symm.trans found)
  obtain ⟨length, stated⟩ := Option.ne_none_iff_exists'.mp some
  obtain ⟨lower, upper, even, less, -⟩ :=
    ((drawsLengths_facts drawn).2 (state.cell ⟨name, due.mem⟩).mark.strain).divisionLength
      length stated
  exact ⟨lower, upper, even ▸ stated, less⟩

omit sound covered in
/-- An event leaves no cell just at a level. -/
theorem IsOffEdge.leave (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits state)
    (short : HasShortDaughters state) (off : IsOffEdge draws state) (edges : HitsNone draws state)
    {name : Name} (due : IsDueTo draws state name) :
    IsOffEdge draws (Model.leave draws state name) := by
  refine ⟨fun other zero => off.1 other ?_, fun other event => not_le.mp fun reached => ?_,
    fun other reached => ?_⟩
  · rcases past_or_born drawn wait_pos simple short edges due zero.ge with same | ⟨-, no, -⟩
    exacts [same.symm.trans zero, absurd zero no]
  · rcases past_or_born drawn wait_pos simple short edges due reached with same | ⟨no, -⟩
    · exact absurd (same ▸ reached) (not_le.mpr (off.2.1 other event))
    · exact absurd no (by simp)
  · rcases past_or_born drawn wait_pos simple short edges due reached with same | ⟨-, -, lives⟩
    swap
    · exact lives
    have old : 0 ≤ past draws state (other, none) := reached.trans_eq same
    by_cases own : other = name
    · subst own
      exact absurd (awaits_of_past reached) (isSpent_of_divides drawn simple due old).not_awaits
    · obtain ⟨_, inRange⟩ := simple.inRange
      have due' : IsDueTo draws state other :=
        (isDueTo_iff_past drawn simple).mpr (.inr ⟨none, old⟩)
      exact (excessOf_congr (draws := draws) (cause := .inl .death) (leave_t _) (leave_c)
        (look_leave_other inRange due due' (Ne.symm own)) (by simp)).trans_lt (off.2.2 other old)

/-- **Such a state passes its events and keeps them apart**, and so do those that they leave. -/
theorem IsOffEdge.passes (wait_pos : ∀ event, 0 < (draws event).1)
    (simple : IsSimple limits state) (short : HasShortDaughters state) (off : IsOffEdge draws state)
    (passable : ∀ now, Follows draws state now → IsPassable draws now) {now : model.State}
    (follows : Follows draws state now) :
    Passes draws now ∧ KeepsApart draws now := by
  have all : IsSimple limits now ∧ HasShortDaughters now ∧ IsOffEdge draws now := by
    induction follows with
    | none => exact ⟨simple, short, off⟩
    | event earlier due before =>
      obtain ⟨simple, short, off⟩ := before
      exact ⟨simple.leave drawn wait_pos due, short.leave drawn simple due,
        off.leave drawn wait_pos simple short (passable _ earlier).2 due⟩
  obtain ⟨simple, short, off⟩ := all
  obtain ⟨_, inRange⟩ := simple.inRange
  refine ⟨fun name due => ?_, keepsApart_of_free inRange fun i _ => simple.free i⟩
  rcases (isDueTo_iff_past drawn simple).mp due with dies | ⟨event, reached⟩
  · refine exists_cause_of_dies drawn simple (passable now follows) dies fun event => ?_
    exact not_le.mp fun reached => absurd dies
      (not_le.mpr (off.2.2 name ((off.pos reached).1 ▸ reached)))
  obtain ⟨same, pos⟩ := off.pos reached
  rw [same] at reached pos
  refine ⟨.inl .divisionLength, fun other reached' => ?_, fun i _ =>
    not_isOnEdge_of_drawn drawn (passable now follows) i _, ?_⟩
  · obtain kind | sort := other
    · by_contra different
      by_cases dies : kind = .death
      · exact absurd reached' (not_le.mpr (dies ▸ off.2.2 name reached))
      exact absurd reached' (not_le.mpr (marginOf_neg_of_drawn drawn simple name
        (fun same => different (congrArg _ same)) dies))
    · have here := reached'.trans_eq (past_chance ⟨name, due.mem⟩ sort).symm
      exact absurd here (not_le.mpr (off.2.1 _ _))
  · have along := continuousOn_past (draws := draws) sound covered simple.inRange (name, none) 0
      (mem_Ici.mpr le_rfl)
    have start : past draws (advance now 0) (name, none) = past draws now (name, none) := by
      rw [advance_zero sound covered inRange]
    have near := along.eventually (lt_mem_nhds (pos.trans_eq start.symm))
    obtain ⟨δ, δ_pos, beyond⟩ := Metric.mem_nhdsWithin_iff.mp near
    refine ⟨δ / 2, by positivity, fun t t_mem => ?_⟩
    have := beyond ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos t_mem.1]
      linarith [t_mem.2], t_mem.1.le⟩
    exact this.trans_eq
      (past_division drawn (simple.advance drawn sound covered t_mem.1.le) name)

/-- **A step whose event is clean** leaves a colony in which no cell is just at a level, and
the event is a clean one of a path. -/
theorem clean_step (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits state)
    (short : HasShortDaughters state) (quiet : IsQuiet draws state) (due : IsDueBy T draws state)
    {key : Key model} (reached : 0 ≤ past draws (atNext draws state) key)
    (clean : IsClean T draws state key)
    (passable : ∀ now, Follows draws (atNext draws state) now → IsPassable draws now) :
    step T draws state = leave draws (atNext draws state) key.1 ∧
      IsDueTo draws (atNext draws state) key.1 ∧
      IsOffEdge draws (step T draws state) ∧ IsSpent (step T draws state) key ∧
      ∀ now, Follows draws (atNext draws state) now → Passes draws now ∧ KeepsApart draws now := by
  obtain ⟨steep, alone, lives, -⟩ := clean
  obtain ⟨-, -, simple', some, -, -, below, -⟩ := atNext_facts drawn sound covered simple quiet due
  have here : IsDueTo draws (atNext draws state) key.1 :=
    (isDueTo_iff_past drawn simple').mpr (.inr ⟨key.2, reached⟩)
  have only (other : Key model) (past' : 0 ≤ past draws (atNext draws state) other) :
      other = key := by
    by_contra different
    exact absurd past' (not_le.mpr (alone other different))
  have name_eq {name : Name} (due : IsDueTo draws (atNext draws state) name) : name = key.1 := by
    obtain ⟨event, reached⟩ :=
      ((isDueTo_iff_past drawn simple').mp due).resolve_left (not_le.mpr (lives name))
    exact congrArg Prod.fst (only _ reached)
  have step_eq : step T draws state = leave draws (atNext draws state) key.1 := by
    unfold step
    rw [ite_eq_left due]
    exact congrArg (leave draws (atNext draws state)) (name_eq (isFirst_chosen some).1)
  have after := simple.step (T := T) drawn sound covered wait_pos short
  have short' := (atNext_ready drawn sound covered simple short due).2.1
  have spent : IsSpent (step T draws state) key :=
    step_eq ▸ isSpent_leave drawn simple' here (lives _) only
  have off : IsOffEdge draws (step T draws state) := by
    have old {other : Key model}
        (reached : 0 ≤ past draws (leave draws (atNext draws state) key.1) other) :
        other.2 = none ∧ past draws (leave draws (atNext draws state) key.1) other ≠ 0 ∧
          marginOf (leave draws (atNext draws state) key.1) other.1 .death < 0 := by
      rcases past_or_born drawn wait_pos simple' short' (passable _ .none).2 here reached with
        same | born
      · exact absurd (step_eq ▸ awaits_of_past reached)
          (only _ (same ▸ reached) ▸ spent.not_awaits)
      · exact born
    rw [step_eq]
    refine ⟨fun name zero => (old zero.ge).2.1 zero, fun name event => not_le.mp fun reached => ?_,
      fun name reached => (old reached).2.2⟩
    exact absurd (old reached).1 (by simp)
  refine ⟨step_eq, here, off, spent, fun now follows => ?_⟩
  -- at this instant there is this event, and only deaths can follow it
  have next : Follows draws (atNext draws state) (step T draws state) :=
    step_eq ▸ .event .none here
  have either : now = atNext draws state ∨ Follows draws (step T draws state) now := by
    induction follows with
    | none => exact .inl rfl
    | @event now name _ due before =>
      rcases before with rfl | later
      · refine .inr ?_
        rw [name_eq due, ← step_eq]
        exact .none
      · exact .inr (.event later due)
  rcases either with rfl | later
  swap
  · exact off.passes drawn sound covered wait_pos after.1 after.2
      (fun now later => passable now (next.trans later)) later
  refine ⟨fun name due => ?_, fun name due other different due' =>
    absurd ((name_eq due').trans (name_eq due).symm) different⟩
  obtain rfl := name_eq due
  have continuous : ContinuousOn (fun s => past draws (advance (atNext draws state) s) key)
      (Ioi 0) := (continuousOn_past sound covered simple'.inRange key).mono Ioi_subset_Ici_self
  obtain ⟨δ, δ_pos, beyond⟩ := steep.exists_pos continuous
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key
  · refine ⟨.inl .divisionLength, fun other reached' => ?_, fun i _ =>
      not_isOnEdge_of_drawn drawn (passable _ .none) i _, δ, δ_pos, fun t t_mem => ?_⟩
    · obtain kind | sort := other
      · by_contra different
        by_cases dies : kind = .death
        · exact absurd reached' (not_le.mpr (dies ▸ lives name))
        exact absurd reached' (not_le.mpr (marginOf_neg_of_drawn drawn simple' name
          (fun same => different (congrArg _ same)) dies))
      · have := only _ (reached'.trans_eq (past_chance ⟨name, due.mem⟩ sort).symm)
        simp at this
    · exact (beyond t t_mem).trans_eq
        (past_division drawn (simple'.advance drawn sound covered t_mem.1.le) name)
  · obtain ⟨cell, found, chances⟩ := awaits_of_past reached
    obtain rfl := Option.some.inj ((look_of_mem due.mem).symm.trans found)
    have waited := past_chance (draws := draws) ⟨name, due.mem⟩ sort
    rw [chances] at waited
    refine ⟨.inr sort, fun other reached' => ?_, fun i _ =>
      not_isOnEdge_of_drawn drawn (passable _ .none) i _, δ, δ_pos, fun t t_mem => ?_⟩
    · obtain kind | sort' := other
      · by_cases length : kind = .divisionLength
        · subst length
          have := only _ (reached'.trans_eq (past_division (draws := draws) drawn simple' _).symm)
          simp at this
        by_cases dies : kind = .death
        · exact absurd reached' (not_le.mpr (dies ▸ lives _))
        · exact absurd reached' (not_le.mpr (marginOf_neg_of_drawn drawn simple' _ length dies))
      · have := only _ (reached'.trans_eq (past_chance ⟨name, due.mem⟩ sort').symm)
        simp only [Prod.mk.injEq, Option.some.injEq, true_and] at this
        exact congrArg _ this.1
    · obtain ⟨_, inRange⟩ := simple'.inRange
      have same := (advance_cell sound covered inRange t_mem.1.le ⟨name, due.mem⟩).2.2
      have := past_chance (draws := draws) (state := advance (atNext draws state) t)
        ⟨name, due.mem⟩ sort
      refine (beyond t t_mem).trans_eq (Eq.trans (congrArg (fun count =>
        past draws (advance (atNext draws state) t) (name, Option.some (sort, count))) ?_) this)
      exact chances.symm.trans (congrFun same sort).symm

/-- **What is drawn for an event is settled** if it is spent, or if the cell is past its level
already. -/
def IsSettled (draws : Draws model.names.Chance) (state : model.State) (key : Key model) : Prop :=
  IsSpent state key ∨ 0 < past draws state key

omit sound covered in
/-- It stays so through all events. -/
theorem IsSettled.leave (simple : IsSimple limits state) (off : IsOffEdge draws state) {name : Name}
    (due : IsDueTo draws state name) {key : Key model} (settled : IsSettled draws state key) :
    IsSettled draws (Model.leave draws state name) key := by
  obtain ⟨_, inRange⟩ := simple.inRange
  rcases settled with spent | pos
  · exact .inl (spent.leave drawn simple due)
  obtain ⟨same, -⟩ := off.pos pos.le
  by_cases own : key.1 = name
  · rw [same, own] at pos ⊢
    exact .inl (isSpent_of_divides drawn simple due pos.le)
  · have due' : IsDueTo draws state key.1 :=
      (isDueTo_iff_past drawn simple).mpr (.inr ⟨key.2, pos.le⟩)
    exact .inr (pos.trans_eq
      (past_congr (look_leave_other inRange due due' (Ne.symm own))).symm)

/-- **One step of a clean path**, if the event that comes is clean where nothing was due before. -/
theorem step_facts (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits state)
    (short : HasShortDaughters state) (off : IsOffEdge draws state) (early : state.t < T)
    (due : IsDueBy T draws state) (clean : IsQuiet draws state →
      ∀ key, 0 ≤ past draws (atNext draws state) key → IsClean T draws state key)
    (passable : ∀ now, Follows draws (atNext draws state) now → IsPassable draws now)
    (soon : (∃ name, 0 ≤ marginOf (atNext draws state) name .death) →
      state.t + firstTime draws state < T) :
    ∃ name, step T draws state = leave draws (atNext draws state) name ∧
      IsDueTo draws (atNext draws state) name ∧ 0 ≤ firstTime draws state ∧
      state.t + firstTime draws state < T ∧
      (∀ s ∈ Ico 0 (firstTime draws state), ∀ name, ¬ IsDueTo draws (advance state s) name) ∧
      (∀ now, Follows draws (atNext draws state) now → Passes draws now ∧ KeepsApart draws now) ∧
      IsOffEdge draws (step T draws state) ∧ ∀ key,
        IsSettled draws state key ∨ 0 ≤ past draws (atNext draws state) key →
          IsSettled draws (step T draws state) key := by
  by_cases quiet : IsQuiet draws state
  · obtain ⟨t_nonneg, -, simple', some, undue, -, -, -⟩ :=
      atNext_facts drawn sound covered simple quiet due
    have ready := simple.step (T := T) drawn sound covered wait_pos short
    by_cases level : ∃ key, 0 ≤ past draws (atNext draws state) key
    · -- a cell comes to a level
      obtain ⟨key, reached⟩ := level
      have clean := clean quiet key reached
      obtain ⟨step_eq, here, off', spent, passes⟩ :=
        clean_step drawn sound covered wait_pos simple short quiet due reached clean passable
      refine ⟨key.1, step_eq, here, t_nonneg, clean.2.2.2, undue, passes, off',
        fun other old => .inl ?_⟩
      rcases old with (old | pos) | reached'
      · rw [step_eq]
        exact (old.advance sound covered simple.inRange t_nonneg).leave drawn simple' here
      · exact absurd pos (quiet other).not_gt
      · have same : other = key := by
          by_contra different
          exact absurd reached' (not_le.mpr (clean.2.1 other different))
        exact same ▸ spent
    · -- there are only deaths
      have quiet' : IsQuiet draws (atNext draws state) :=
        fun key => not_le.mp fun reached => level ⟨key, reached⟩
      have here := (isFirst_chosen some).1
      have short' := (atNext_ready drawn sound covered simple short due).2.1
      have step_eq : step T draws state = leave draws (atNext draws state)
          (nameAt (chosen draws (atNext draws state))) := by
        unfold step
        rw [ite_eq_left due]
        rfl
      have dies : ∃ name, 0 ≤ marginOf (atNext draws state) name .death :=
        some.imp fun name due => ((isDueTo_iff_past drawn simple').mp due).resolve_right
          fun ⟨event, reached⟩ => level ⟨_, reached⟩
      have after : IsQuiet draws (step T draws state) :=
        (quiet'.passes drawn wait_pos simple' short' passable (step_eq ▸ .event .none here)).1
      refine ⟨_, step_eq, here, t_nonneg, soon dies, undue,
        fun now follows => (quiet'.passes drawn wait_pos simple' short' passable follows).2,
        ⟨fun name => (after _).ne, fun name event => after _,
          fun name reached => absurd reached (not_le.mpr (after _))⟩, fun other old => .inl ?_⟩
      rcases old with (old | pos) | reached
      · rw [step_eq]
        exact (old.advance sound covered simple.inRange t_nonneg).leave drawn simple' here
      · exact absurd pos (quiet other).not_gt
      · exact absurd ⟨other, reached⟩ level
  · obtain ⟨key, reached⟩ : ∃ key, 0 ≤ past draws state key := by simpa [IsQuiet] using quiet
    have now : ∃ name, IsDueTo draws state name :=
      ⟨key.1, (isDueTo_iff_past drawn simple).mpr (.inr ⟨key.2, reached⟩)⟩
    obtain ⟨zero, same⟩ := atNext_of_due sound covered simple now
    have here := (isFirst_chosen now).1
    have step_eq : step T draws state = leave draws state (nameAt (chosen draws state)) := by
      unfold step
      rw [ite_eq_left due]
      exact congrArg (fun now => leave draws now (nameAt (chosen draws now))) same
    rw [same] at passable
    rw [same, zero, step_eq]
    refine ⟨_, rfl, here, le_rfl, by simpa using early, fun s s_mem => ?_,
      fun now => off.passes drawn sound covered wait_pos simple short passable,
      off.leave drawn wait_pos simple short (passable _ .none).2 here, fun key old => ?_⟩
    · exact absurd (s_mem.1.trans_lt s_mem.2) (lt_irrefl _)
    · refine IsSettled.leave drawn simple off here ?_
      exact old.elim id fun reached => .inr (off.pos reached).2

/-- **Where nothing goes wrong at any step and the deaths are clean, the path is clean.** -/
theorem exists_path_of_not_goesWrong {start stop : model.State} {N : ℕ}
    (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits start)
    (short : HasShortDaughters start) (off : IsOffEdge draws start) (early : start.t < T)
    (deaths : DiesCleanly T draws start) (edges : HitsNoEdge T draws start)
    (path : Path draws T False start N stop)
    (right : ∀ n key, ¬ GoesWrong T n key draws start) :
    Path draws T True start N stop := by
  have ready := simple.after (T := T) drawn sound covered wait_pos short
  -- a level that was reached before is settled, and so not one that is reached now
  have clean (n : ℕ) (due : IsDueBy T draws (afterSteps T draws start n))
      (settled : ∀ k < n, ∀ key, 0 ≤ past draws (atNext draws (afterSteps T draws start k)) key →
        IsSettled draws (afterSteps T draws start n) key)
      (quiet : IsQuiet draws (afterSteps T draws start n))
      (key : Key model) (reached : 0 ≤ past draws (atNext draws (afterSteps T draws start n)) key) :
      IsClean T draws (afterSteps T draws start n) key := by
    by_contra wrong
    refine right n key ⟨wait_pos, quiet, fun k k_lt _ => ?_, due, reached, wrong⟩
    by_contra! old
    obtain ⟨t_nonneg, -⟩ := atNext_facts drawn sound covered (ready n).1 quiet due
    rcases settled k k_lt key old with spent | pos
    · exact spent.not_awaits ((awaits_advance sound covered (ready n).1.inRange t_nonneg key).mp
        (awaits_of_past reached))
    · exact absurd pos (quiet key).not_gt
  have next (n : ℕ) : afterSteps T draws start (n + 1) =
      step T draws (afterSteps T draws start n) :=
    Function.iterate_succ_apply' _ _ _
  have along (n : ℕ) (all : ∀ k < n, IsDueBy T draws (afterSteps T draws start k)) :
      IsOffEdge draws (afterSteps T draws start n) ∧ (afterSteps T draws start n).t < T ∧
        ∀ k < n, ∀ key, 0 ≤ past draws (atNext draws (afterSteps T draws start k)) key →
          IsSettled draws (afterSteps T draws start n) key := by
    induction n with
    | zero => exact ⟨off, early, fun k k_lt => absurd k_lt (Nat.not_lt_zero k)⟩
    | succ n before =>
      obtain ⟨off, early, settled⟩ := before fun k k_lt => all k (by omega)
      have due := all n (by omega)
      obtain ⟨name, step_eq, -, -, t_lt, -, -, off', settled'⟩ := step_facts drawn sound covered
        wait_pos (ready n).1 (ready n).2 off early due (clean n due settled)
          (fun now follows => ⟨deaths.passes n due now follows, edges n now follows⟩)
          (deaths.early n due)
      rw [next]
      refine ⟨off', ?_, fun k k_lt key reached => settled' key ?_⟩
      · rw [step_eq, leave_t]
        exact t_lt
      · rcases (Nat.lt_succ_iff.mp k_lt).eq_or_lt with rfl | less
        exacts [.inr reached, .inl (settled k less key reached)]
  obtain ⟨ended, stop_eq, all⟩ := path.steps sound covered simple.inRange
  have from_step (m n : ℕ) (sum : n + m = N) :
      Path draws T True (afterSteps T draws start n) m stop := by
    induction m generalizing n with
    | zero =>
      obtain rfl : n = N := by omega
      rw [← stop_eq]
      exact .rest (along n all).2.1.le fun t t_mem name due => ended ⟨t, t_mem, name, due⟩
    | succ m step =>
      obtain ⟨off, early, settled⟩ := along n fun k k_lt => all k (by omega)
      have due := all n (by omega)
      obtain ⟨name, step_eq, here, t_nonneg, t_lt, before, passes, -, -⟩ := step_facts drawn sound
        covered wait_pos (ready n).1 (ready n).2 off early due (clean n due settled)
          (fun now follows => ⟨deaths.passes n due now follows, edges n now follows⟩)
            (deaths.early n due)
      refine .event t_nonneg before here (fun absent => absurd trivial absent)
        (fun _ => ⟨passes, t_lt⟩) ?_
      have rest := step (n + 1) (by omega)
      rw [next, step_eq] at rest
      exact rest
  exact from_step N 0 (Nat.zero_add N)

end Path

end MicroSimulator.Model

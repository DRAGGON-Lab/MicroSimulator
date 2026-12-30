module

public import MicroSimulator.WellPosedness.Clean.Replay /- GoesWrong, atNext_facts -/

/-!
# Where nothing goes wrong

The path of a history is clean if all of its events are, `exists_path_of_not_goesWrong`. Its events
are of two kinds. Those that come after some time come alone, since no other cell is at a level at
the same instant. A cell passes her level then, and nothing is due after the event, `clean_step`.

The others come right at the start, to founders that are longer than where they divide. Several can
fall at this one instant. A founder that is longer by any amount stays so for a while, so she passes
her level, and as no cell hangs by a joint the events of two founders do not disturb each other.
What has to be excluded is that a founder is just as long as where she divides. `IsOffEdge` says
that no cell is just at a level, and an event leaves it true, `IsOffEdge.leave`. So the events of
this instant are clean, `IsOffEdge.passes`, and once all of them have come nothing is due.

An event that comes alone goes wrong only if it had not been due before, as `GoesWrong` asks. This
holds because an event that has been due is settled for good, `IsSettled`. It has come, or it is one
of a founder that is still to divide at the start.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws : Draws model.names.Chance}
  {state : model.State} {T : ℝ}

section Path

variable (drawn : model.drawsLengths) (sound : model.isSound) (covered : model.isCovered)
include drawn sound covered

omit sound covered in
/-- No event of such a colony is on an edge. -/
theorem not_isOnEdge_of_drawn (wait_pos : ∀ event, 0 < (draws event).1)
    (simple : IsSimple limits state) (i : state.alive)
    {cause : model.Condition ⊕ model.names.Chance} (past : 0 ≤ excessOf draws state i cause) :
    ¬ IsOnEdge draws state i cause := by
  have facts := (drawsLengths_facts drawn).2
  cases cause with
  | inl kind =>
    have fact := facts (becoming state i).mark.strain
    simp [IsOnEdge, Strain.OnEdge, fact.divisionAxis, fact.shares, fact.anchors]
  | inr sort =>
    have never := simple.not_isIdle wait_pos i past
    cases sort with
    | shed => exact absurd trivial never
    | tumble | react | meet | bind | unbind => exact id

/-- **A step whose event is clean** leaves a colony to which nothing is due, and the event is a
clean one of a path. -/
theorem clean_step (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits state)
    (short : HasShortDaughters state) (quiet : IsQuiet draws state) (due : IsDueBy T draws state)
    {key : Key model} (reached : 0 ≤ past draws (atNext draws state) key)
    (clean : IsClean T draws state key) :
    step T draws state = leave draws (atNext draws state) key.1 ∧
      IsDueTo draws (atNext draws state) key.1 ∧
      IsQuiet draws (step T draws state) ∧ IsSpent (step T draws state) key ∧
      ∀ now, Follows draws (atNext draws state) now → Passes draws now ∧ KeepsApart draws now := by
  obtain ⟨steep, alone, -⟩ := clean
  obtain ⟨t_pos, -, simple', some, -, below⟩ := atNext_facts drawn sound covered simple quiet due
  have here : IsDueTo draws (atNext draws state) key.1 :=
    (isDueTo_iff_past drawn simple').mpr ⟨key.2, reached⟩
  have only (other : Key model) (past' : 0 ≤ past draws (atNext draws state) other) :
      other = key := by
    by_contra different
    exact absurd past' (not_le.mpr (alone other different))
  have name_eq {name : Name} (due : IsDueTo draws (atNext draws state) name) : name = key.1 := by
    obtain ⟨event, reached⟩ := (isDueTo_iff_past drawn simple').mp due
    exact congrArg Prod.fst (only _ reached)
  have step_eq : step T draws state = leave draws (atNext draws state) key.1 := by
    unfold step
    rw [ite_eq_left due]
    exact congrArg (leave draws (atNext draws state)) (name_eq (isFirst_chosen some).1)
  have after := (simple.step (T := T) drawn sound covered wait_pos short).1
  have short' := (atNext_ready drawn sound covered simple short due).2.1
  have spent : IsSpent (step T draws state) key :=
    step_eq ▸ isSpent_leave drawn simple' here only
  have quiet' : IsQuiet draws (step T draws state) := by
    intro name due
    obtain ⟨event, reached⟩ := (isDueTo_iff_past drawn after).mp due
    have reached' : 0 ≤ past draws (leave draws (atNext draws state) key.1) (name, event) :=
      step_eq ▸ reached
    have old := reached'.trans_eq (past_of_leave drawn simple' here wait_pos short' reached')
    exact spent.not_awaits (only _ old ▸ awaits_of_past reached)
  refine ⟨step_eq, here, quiet', spent, fun now follows => ?_⟩
  -- at this instant there is this event and no other
  have either : now = atNext draws state ∨ now = step T draws state := by
    induction follows with
    | none => exact .inl rfl
    | @event now name _ due before =>
      rcases before with rfl | rfl
      · exact .inr (step_eq ▸ congrArg (leave draws (atNext draws state)) (name_eq due))
      · exact absurd due (quiet' name)
  rcases either with rfl | rfl
  swap
  · exact ⟨fun name due => absurd due (quiet' name), fun name due => absurd due (quiet' name)⟩
  refine ⟨fun name due => ?_, fun name due other different due' =>
    absurd ((name_eq due').trans (name_eq due).symm) different⟩
  obtain rfl := name_eq due
  have continuous : ContinuousOn (fun s => past draws (advance (atNext draws state) s) key)
      (Ioi 0) := (continuousOn_past sound covered simple'.inRange key).mono Ioi_subset_Ici_self
  obtain ⟨δ, δ_pos, beyond⟩ := steep.exists_pos continuous
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key
  · refine ⟨.inl .divisionLength, fun other reached' => ?_, fun i own =>
      not_isOnEdge_of_drawn drawn wait_pos simple' i
        (reached.trans_eq (own ▸ past_division drawn simple' _)), δ, δ_pos, fun t t_mem => ?_⟩
    · obtain kind | sort := other
      · by_contra different
        exact absurd reached' (not_le.mpr (marginOf_neg_of_drawn drawn simple' name
          fun same => different (congrArg _ same)))
      · have := only _ (reached'.trans_eq (past_chance ⟨name, due.mem⟩ sort).symm)
        simp at this
    · exact (beyond t t_mem).trans_eq
        (past_division drawn (simple'.advance drawn sound covered t_mem.1.le) name)
  · obtain ⟨cell, found, chances⟩ := awaits_of_past reached
    obtain rfl := Option.some.inj ((look_of_mem due.mem).symm.trans found)
    have waited := past_chance (draws := draws) ⟨name, due.mem⟩ sort
    rw [chances] at waited
    refine ⟨.inr sort, fun other reached' => ?_, fun i own =>
      not_isOnEdge_of_drawn drawn wait_pos simple' i
        (reached.trans_eq (waited.trans
          (congrArg (excessOf draws _ · (.inr sort)) own.symm))), δ, δ_pos, fun t t_mem => ?_⟩
    · obtain kind | sort' := other
      · by_cases length : kind = .divisionLength
        · subst length
          have := only _ (reached'.trans_eq (past_division (draws := draws) drawn simple' _).symm)
          simp at this
        · exact absurd reached' (not_le.mpr (marginOf_neg_of_drawn drawn simple' _ length))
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

/-! ### Cells that are too long from the start -/

/-- **No cell is just at a level**, and none has waited as long as was drawn. A cell may be longer
than where she divides. -/
def IsOffEdge (draws : Draws model.names.Chance) (state : model.State) : Prop :=
  (∀ name, past draws state (name, none) ≠ 0) ∧
    ∀ name event, past draws state (name, some event) < 0

omit drawn sound covered in
/-- What has come is a length. -/
theorem IsOffEdge.pos (off : IsOffEdge draws state) {key : Key model}
    (reached : 0 ≤ past draws state key) : key = (key.1, none) ∧ 0 < past draws state key := by
  obtain ⟨name, _ | event⟩ := key
  · exact ⟨rfl, reached.lt_of_ne (off.1 name).symm⟩
  · exact absurd reached (not_le.mpr (off.2 name event))

omit sound covered in
/-- An event leaves no cell just at a level. -/
theorem IsOffEdge.leave (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits state)
    (short : HasShortDaughters state) (off : IsOffEdge draws state) {name : Name}
    (due : IsDueTo draws state name) : IsOffEdge draws (Model.leave draws state name) := by
  refine ⟨fun other zero => off.1 other ?_, fun other event => not_le.mp fun reached => ?_⟩
  · exact (past_of_leave drawn simple due wait_pos short zero.ge).symm.trans zero
  · have same := past_of_leave drawn simple due wait_pos short reached
    exact absurd (same ▸ reached) (not_le.mpr (off.2 other event))

/-- **Such a state passes its events and keeps them apart**, and so do those that they leave. -/
theorem IsOffEdge.passes (wait_pos : ∀ event, 0 < (draws event).1)
    (simple : IsSimple limits state) (short : HasShortDaughters state) (off : IsOffEdge draws state)
    {now : model.State} (follows : Follows draws state now) :
    Passes draws now ∧ KeepsApart draws now := by
  have all : IsSimple limits now ∧ HasShortDaughters now ∧ IsOffEdge draws now := by
    induction follows with
    | none => exact ⟨simple, short, off⟩
    | event _ due before =>
      obtain ⟨simple, short, off⟩ := before
      exact ⟨simple.leave drawn wait_pos due short, short.leave drawn simple due,
        off.leave drawn wait_pos simple short due⟩
  obtain ⟨simple, short, off⟩ := all
  obtain ⟨_, inRange⟩ := simple.inRange
  refine ⟨fun name due => ?_, keepsApart_of_free inRange fun i _ => simple.free i⟩
  obtain ⟨event, reached⟩ := (isDueTo_iff_past drawn simple).mp due
  obtain ⟨same, pos⟩ := off.pos reached
  rw [same] at reached pos
  refine ⟨.inl .divisionLength, fun other reached' => ?_, fun i own =>
    not_isOnEdge_of_drawn drawn wait_pos simple i
      (reached.trans_eq (own ▸ past_division drawn simple _)), ?_⟩
  · obtain kind | sort := other
    · by_contra different
      exact absurd reached' (not_le.mpr (marginOf_neg_of_drawn drawn simple name
        fun same => different (congrArg _ same)))
    · have here := reached'.trans_eq (past_chance ⟨name, due.mem⟩ sort).symm
      exact absurd here (not_le.mpr (off.2 _ _))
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

/-- **What is drawn for an event is settled** if it is spent, or if the cell is past its level
already. -/
def IsSettled (draws : Draws model.names.Chance) (state : model.State) (key : Key model) : Prop :=
  IsSpent state key ∨ 0 < past draws state key

omit sound covered in
/-- It stays so through all events. -/
theorem IsSettled.leave (simple : IsSimple limits state) (off : IsOffEdge draws state) {name : Name}
    (due : IsDueTo draws state name) (reached : 0 ≤ past draws state (name, none))
    {key : Key model} (settled : IsSettled draws state key) :
    IsSettled draws (Model.leave draws state name) key := by
  obtain ⟨_, inRange⟩ := simple.inRange
  rcases settled with spent | pos
  · exact .inl (spent.leave drawn simple due)
  obtain ⟨same, -⟩ := off.pos pos.le
  by_cases own : key.1 = name
  · rw [same, own]
    exact .inl (isSpent_of_divides drawn simple due reached)
  · have due' : IsDueTo draws state key.1 :=
      (isDueTo_iff_past drawn simple).mpr ⟨key.2, pos.le⟩
    exact .inr (pos.trans_eq
      (past_congr (look_leave_other inRange due due' (Ne.symm own))).symm)

/-- **One step of a clean path**, if the event that comes is clean where nothing was due before. -/
theorem step_facts (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits state)
    (short : HasShortDaughters state) (off : IsOffEdge draws state) (early : state.t < T)
    (due : IsDueBy T draws state) (clean : IsQuiet draws state →
      ∀ key, 0 ≤ past draws (atNext draws state) key → IsClean T draws state key) :
    ∃ name, step T draws state = leave draws (atNext draws state) name ∧
      IsDueTo draws (atNext draws state) name ∧ 0 ≤ firstTime draws state ∧
      state.t + firstTime draws state < T ∧
      (∀ s ∈ Ico 0 (firstTime draws state), ∀ name, ¬ IsDueTo draws (advance state s) name) ∧
      (∀ now, Follows draws (atNext draws state) now → Passes draws now ∧ KeepsApart draws now) ∧
      IsOffEdge draws (step T draws state) ∧ ∀ key,
        IsSettled draws state key ∨ 0 ≤ past draws (atNext draws state) key →
          IsSettled draws (step T draws state) key := by
  by_cases quiet : IsQuiet draws state
  · obtain ⟨t_pos, -, simple', ⟨name, some⟩, before, -⟩ :=
      atNext_facts drawn sound covered simple quiet due
    obtain ⟨event, reached⟩ := (isDueTo_iff_past drawn simple').mp some
    have clean := clean quiet (name, event) reached
    obtain ⟨step_eq, here, quiet', spent, passes⟩ :=
      clean_step drawn sound covered wait_pos simple short quiet due reached clean
    have simple_next := (simple.step (T := T) drawn sound covered wait_pos short).1
    have below := past_neg_of_quiet drawn simple_next quiet'
    refine ⟨name, step_eq, here, t_pos.le, clean.2.2, fun s s_mem name due => ?_, passes,
      ⟨fun name => (below _).ne, fun name event => below _⟩, fun key old => .inl ?_⟩
    · obtain ⟨event, reached⟩ :=
        (isDueTo_iff_past drawn (simple.advance drawn sound covered s_mem.1)).mp due
      exact absurd reached (not_le.mpr (before s s_mem _))
    · rcases old with (old | pos) | reached'
      · rw [step_eq]
        exact (old.advance sound covered simple.inRange t_pos.le).leave drawn simple' here
      · exact absurd pos (past_neg_of_quiet drawn simple quiet key).not_gt
      · have same : key = (name, event) := by
          by_contra different
          exact absurd reached' (not_le.mpr (clean.2.1 key different))
        exact same ▸ spent
  · have now : ∃ name, IsDueTo draws state name := by simpa [IsQuiet] using quiet
    obtain ⟨zero, same⟩ := atNext_of_due sound covered simple now
    have here := (isFirst_chosen now).1
    have reached : 0 ≤ past draws state (nameAt (chosen draws state), none) := by
      obtain ⟨event, reached⟩ := (isDueTo_iff_past drawn simple).mp here
      have := (off.pos reached).1
      exact this ▸ reached
    have step_eq : step T draws state = leave draws state (nameAt (chosen draws state)) := by
      unfold step
      rw [ite_eq_left due]
      exact congrArg (fun now => leave draws now (nameAt (chosen draws now))) same
    rw [same, zero, step_eq]
    refine ⟨_, rfl, here, le_rfl, by simpa using early, fun s s_mem => ?_,
      fun now => off.passes drawn sound covered wait_pos simple short,
      off.leave drawn wait_pos simple short here, fun key old => ?_⟩
    · exact absurd (s_mem.1.trans_lt s_mem.2) (lt_irrefl _)
    · refine IsSettled.leave drawn simple off here reached ?_
      exact old.elim id fun reached => .inr (off.pos reached).2

/-- **Where nothing goes wrong at any step, the path is clean.** -/
theorem exists_path_of_not_goesWrong {start stop : model.State} {N : ℕ}
    (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits start)
    (short : HasShortDaughters start) (off : IsOffEdge draws start) (early : start.t < T)
    (path : Path draws T False start N stop) (right : ∀ n key, ¬ GoesWrong T n key draws start) :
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
    obtain ⟨t_pos, -⟩ := atNext_facts drawn sound covered (ready n).1 quiet due
    rcases settled k k_lt key old with spent | pos
    · exact spent.not_awaits ((awaits_advance sound covered (ready n).1.inRange t_pos.le key).mp
        (awaits_of_past reached))
    · exact absurd pos (past_neg_of_quiet drawn (ready n).1 quiet key).not_gt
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
      refine .event t_nonneg before here (fun absent => absurd trivial absent)
        (fun _ => ⟨passes, t_lt⟩) ?_
      have rest := step (n + 1) (by omega)
      rw [next, step_eq] at rest
      exact rest
  exact from_step N 0 (Nat.zero_add N)

end Path

end MicroSimulator.Model

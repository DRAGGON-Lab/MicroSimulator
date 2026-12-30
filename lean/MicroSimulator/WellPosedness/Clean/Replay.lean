module

public import MicroSimulator.Foundations.CriticalValues /- passesSteeply_or_mem -/
public import MicroSimulator.WellPosedness.Clean.Courses /- continuousOn_past, past_of_leave -/
public import MicroSimulator.WellPosedness.Measurability.Outcome /- step, firstTime, IsDueBy -/

/-!
# A history told again with another number

An event for which a number was drawn is not clean, `IsClean`, if one of three things happens. The
cell comes to its level but does not pass it steeply, another event is due at the same instant, or
the time is over just then. This module proves that each happens with probability zero. The number
would have to be one of a few, and it is not known before the event comes.

Fix an event and all draws but the number `y` that belongs to it. Tell the history again with other
values of `y`. As long as the event has not come, `y` decides nothing, and the histories are the
same, `step_relength` and `afterSteps_relength`. So there is one course `f(t)` of the cell after `n`
other events, whatever `y` is, and the event comes at the first time `t` with `f(t) = y`. If it goes
wrong, `y` is one of these numbers.

* If the cell does not pass the level steeply, `y` is a critical value of `f`, a value `f(t)` with
  `f'(t) = 0`. The critical values of a function that has a derivative have measure zero,
  `volume_critical_eq_zero`.
* If another event is due at the same instant, be it the death of a cell, `t` is the first time at
  which any other is due. This time does not depend on `y`, so `y` is one number.
* If the time is over, `y` is the value of `f` at the end, which is one number too.

These form a set of measure zero that does not depend on `y`. The number is drawn from a
distribution with a density, so it is in the set with probability zero, `measure_goesWrong`.

The argument is about steps before which no cell is at a level that was drawn, `IsQuiet`. The
founders can be longer than where they divide, and then they divide at once, `atNext_of_due`. `Path`
looks at these, and at the deaths, which come at a level that the document states.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws draws' : Draws model.names.Chance}
  {state state' : model.State} {T : ℝ}

/-- **No cell is at a level that was drawn.** One may be due to die. -/
def IsQuiet (draws : Draws model.names.Chance) (state : model.State) : Prop :=
  ∀ key, past draws state key < 0

/-- **The state at the next event**, before it comes. -/
noncomputable def atNext (draws : Draws model.names.Chance) (state : model.State) : model.State :=
  advance state (firstTime draws state)

/-- **What is drawn for an event does not decide the next one**: that of the step is another. -/
def Holds (T : ℝ) (draws : Draws model.names.Chance) (state : model.State) (key : Key model) :
    Prop :=
  IsDueBy T draws state → past draws (atNext draws state) key < 0

/-! ### One step -/

section Step

variable (drawn : model.drawsLengths) (sound : model.isSound) (covered : model.isCovered)
include drawn sound covered

/-- **At the next event** a cell is to die or at a level, and none is past one. A level is reached
only after some time. -/
theorem atNext_facts (simple : IsSimple limits state) (quiet : IsQuiet draws state)
    (due : IsDueBy T draws state) : 0 ≤ firstTime draws state ∧
      firstTime draws state ≤ T - state.t ∧ IsSimple limits (atNext draws state) ∧
      (∃ name, IsDueTo draws (atNext draws state) name) ∧
      (∀ s ∈ Ico 0 (firstTime draws state), ∀ name, ¬ IsDueTo draws (advance state s) name) ∧
      (∀ s ∈ Ico 0 (firstTime draws state), ∀ key, past draws (advance state s) key < 0) ∧
      (∀ key, past draws (atNext draws state) key ≤ 0) ∧
      ∀ key, 0 ≤ past draws (atNext draws state) key → 0 < firstTime draws state := by
  obtain ⟨some, le⟩ := (isDueBy_iff sound covered simple.inRange).mp due
  have least := isLeast_firstTime sound covered simple.inRange some
  have nonneg : 0 ≤ firstTime draws state := least.1.1
  have none (s) (s_mem : s ∈ Ico 0 (firstTime draws state)) (name : Name) :
      ¬ IsDueTo draws (advance state s) name := fun due =>
    absurd (least.2 ⟨s_mem.1, name, due⟩) (not_le.mpr s_mem.2)
  have before (s) (s_mem : s ∈ Ico 0 (firstTime draws state)) (key : Key model) :
      past draws (advance state s) key < 0 := not_le.mp fun due => none s s_mem key.1
    ((isDueTo_iff_past drawn (simple.advance drawn sound covered s_mem.1)).mpr
      (.inr ⟨key.2, due⟩))
  -- where the event comes at once no level is reached
  have start (zero : 0 = firstTime draws state) (key : Key model) :
      past draws (atNext draws state) key < 0 := by
    obtain ⟨_, inRange⟩ := simple.inRange
    rw [atNext, ← zero, advance_zero sound covered inRange]
    exact quiet key
  refine ⟨nonneg, le, simple.advance drawn sound covered nonneg, least.1.2, none, before,
    fun key => ?_, fun key reached => nonneg.lt_of_ne fun zero =>
      absurd reached (not_le.mpr (start zero key))⟩
  rcases nonneg.eq_or_lt with zero | pos
  · exact (start zero key).le
  have along := (continuousOn_past (draws := draws) sound covered simple.inRange key _
    pos.le).mono_left (nhdsWithin_mono _
      fun s (s_mem : s ∈ Ico 0 (firstTime draws state)) => s_mem.1)
  have : (𝓝[Ico 0 (firstTime draws state)] firstTime draws state).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico pos.ne]
    exact ⟨pos.le, le_rfl⟩
  exact le_of_tendsto along (eventually_nhdsWithin_of_forall fun s s_mem => (before s s_mem key).le)

omit drawn in
/-- **What is due already comes at once.** -/
theorem atNext_of_due (simple : IsSimple limits state) (due : ∃ name, IsDueTo draws state name) :
    firstTime draws state = 0 ∧ atNext draws state = state := by
  obtain ⟨name, due⟩ := due
  obtain ⟨_, inRange⟩ := simple.inRange
  have now : 0 ∈ dueTimes draws state := by
    refine ⟨le_rfl, name, ?_⟩
    rwa [advance_zero sound covered inRange]
  have least := isLeast_firstTime sound covered simple.inRange ⟨0, now⟩
  have zero : firstTime draws state = 0 := le_antisymm (least.2 now) least.1.1
  exact ⟨zero, by rw [atNext, zero, advance_zero sound covered inRange]⟩

/-- **At the next event no cell is too long**, if none was before. -/
theorem atNext_ready (simple : IsSimple limits state) (short : HasShortDaughters state)
    (due : IsDueBy T draws state) : IsSimple limits (atNext draws state) ∧
      HasShortDaughters (atNext draws state) ∧ ∃ name, IsDueTo draws (atNext draws state) name := by
  by_cases quiet : IsQuiet draws state
  · obtain ⟨-, -, simple', some, -, -, below, -⟩ :=
      atNext_facts drawn sound covered simple quiet due
    exact ⟨simple', hasShortDaughters_of_below drawn simple' fun i =>
      (past_division drawn simple' _).symm.trans_le (below _), some⟩
  · obtain ⟨key, reached⟩ : ∃ key, 0 ≤ past draws state key := by simpa [IsQuiet] using quiet
    have now : ∃ name, IsDueTo draws state name :=
      ⟨key.1, (isDueTo_iff_past drawn simple).mpr (.inr ⟨key.2, reached⟩)⟩
    rw [(atNext_of_due sound covered simple now).2]
    exact ⟨simple, short, now⟩

/-- **A step leaves such a colony.** -/
theorem IsSimple.step (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits state)
    (short : HasShortDaughters state) :
    IsSimple limits (Model.step T draws state) ∧ HasShortDaughters (Model.step T draws state) := by
  unfold Model.step
  split_ifs with due
  · obtain ⟨simple', short', some⟩ := atNext_ready drawn sound covered simple short due
    exact ⟨simple'.leave drawn wait_pos (isFirst_chosen some).1 short',
      short'.leave drawn simple' (isFirst_chosen some).1⟩
  · exact ⟨simple, short⟩

/-- Where one of two alike has its next event, the other has one no later. -/
private theorem firstTime_le (simple : IsSimple limits state) (simple' : IsSimple limits state')
    (clock : state'.t = state.t) {key : Key model}
    (same : ∀ t ≥ 0, ∀ other ≠ key,
      past draws' (advance state' t) other = past draws (advance state t) other)
    (dying : ∀ t ≥ 0, ∀ name,
      marginOf (advance state' t) name .death = marginOf (advance state t) name .death)
    (due : IsDueBy T draws state) (holds : Holds T draws state key) :
    IsDueBy T draws' state' ∧ firstTime draws' state' ≤ firstTime draws state := by
  obtain ⟨some, le⟩ := (isDueBy_iff sound covered simple.inRange).mp due
  obtain ⟨nonneg, name, here⟩ := (isLeast_firstTime sound covered simple.inRange some).1
  have here' : IsDueTo draws' (advance state' (firstTime draws state)) name := by
    refine (isDueTo_iff_past drawn (simple'.advance drawn sound covered nonneg)).mpr ?_
    refine ((isDueTo_iff_past drawn (simple.advance drawn sound covered nonneg)).mp here).imp
      (fun dies => dies.trans_eq (dying _ nonneg name).symm) fun ⟨event, reached⟩ => ?_
    have other : (name, event) ≠ key := fun own => absurd reached (not_le.mpr (own ▸ holds due))
    exact ⟨event, reached.trans_eq (same _ nonneg _ other).symm⟩
  have some' : (dueTimes draws' state').Nonempty := ⟨_, nonneg, name, here'⟩
  have first := (isLeast_firstTime sound covered simple'.inRange some').2 ⟨nonneg, name, here'⟩
  exact ⟨(isDueBy_iff sound covered simple'.inRange).mpr
    ⟨some', first.trans (le.trans_eq (by rw [clock]))⟩, first⟩

variable {key : Key model} {f : Name → Fin model.names.strains → ℝ → ℝ}
  (twins : Twins key f draws draws')
include twins

/-- **What two alike are past** is the same at each later time, but for the event for which they
drew differently. -/
theorem past_advance_relength (simple : IsSimple limits state)
    (simple' : IsSimple limits (relength f state)) {t : ℝ} (t_nonneg : 0 ≤ t) {other : Key model}
    (different : other ≠ key) : past draws' (advance (relength f state) t) other =
      past draws (advance state t) other := by
  obtain ⟨_, inRange⟩ := simple.inRange
  obtain ⟨_, inRange'⟩ := simple'.inRange
  rw [advance_relength drawn f sound covered inRange inRange' t_nonneg]
  exact past_relength twins different

omit twins in
/-- So is how far each cell is from her death. -/
theorem marginOf_advance_relength (simple : IsSimple limits state)
    (simple' : IsSimple limits (relength f state)) {t : ℝ} (t_nonneg : 0 ≤ t) (name : Name) :
    marginOf (advance (relength f state) t) name .death =
      marginOf (advance state t) name .death := by
  obtain ⟨_, inRange⟩ := simple.inRange
  obtain ⟨_, inRange'⟩ := simple'.inRange
  rw [advance_relength drawn f sound covered inRange inRange' t_nonneg]
  exact marginOf_death_relength drawn f _ name

/-- **Two alike take the same step**, where neither comes to the event for which they drew
differently. -/
theorem step_relength (simple : IsSimple limits state)
    (simple' : IsSimple limits (relength f state)) (holds : Holds T draws state key)
    (holds' : Holds T draws' (relength f state) key) :
    Model.step T draws' (relength f state) = relength f (Model.step T draws state) := by
  have same (t : ℝ) (t_nonneg : t ≥ 0) (other : Key model) (different : other ≠ key) :=
    past_advance_relength drawn sound covered twins simple simple' t_nonneg different
  have dying (t : ℝ) (t_nonneg : t ≥ 0) (name : Name) :=
    marginOf_advance_relength drawn sound covered simple simple' t_nonneg name
  have forth := firstTime_le (T := T) drawn sound covered simple simple' rfl same dying
  have back := firstTime_le (T := T) drawn sound covered simple' simple rfl
    (fun t t_nonneg other different => (same t t_nonneg other different).symm)
      fun t t_nonneg name => (dying t t_nonneg name).symm
  unfold Model.step
  by_cases due : IsDueBy T draws state
  swap
  · rw [ite_eq_right due, ite_eq_right fun due' => due (back due' holds').1]
  obtain ⟨due', le⟩ := forth due holds
  have time := le_antisymm le (back due' holds').2
  rw [ite_eq_left due, ite_eq_left due', time]
  obtain ⟨some, -⟩ := (isDueBy_iff sound covered simple.inRange).mp due
  have least := isLeast_firstTime sound covered simple.inRange some
  have nonneg := least.1.1
  obtain ⟨_, inRange⟩ := simple.inRange
  obtain ⟨_, inRange'⟩ := simple'.inRange
  have before := holds due
  have before' := holds' due'
  have later := simple.advance drawn sound covered nonneg
  have later' := simple'.advance drawn sound covered nonneg
  unfold atNext at before before'
  rw [time] at before'
  rw [advance_relength drawn f sound covered inRange inRange' nonneg] at before' later' ⊢
  -- the same is due to both
  have dues (name) : IsDueTo draws' (relength f (advance state (firstTime draws state))) name ↔
      IsDueTo draws (advance state (firstTime draws state)) name := by
    rw [isDueTo_iff_past drawn later, isDueTo_iff_past drawn later',
      marginOf_death_relength drawn]
    refine or_congr_right (exists_congr fun event => ?_)
    by_cases own : (name, event) = key
    · exact iff_of_false (not_le.mpr (own ▸ before')) (not_le.mpr (own ▸ before))
    · rw [past_relength twins own]
  have one := isFirst_chosen (draws := draws) least.1.2
  have one' := isFirst_chosen (draws := draws')
    (state := relength f (advance state (firstTime draws state)))
      (least.1.2.imp fun name => (dues name).mpr)
  have chosen := one'.unique
    ⟨(dues _).mpr one.1, fun other less due => one.2 other less ((dues other).mp due)⟩
  rw [chosen]
  exact leave_twins twins drawn later later' one.1 ((dues _).mpr one.1) before before'

end Step

/-! ### Many steps -/

/-- The state after a number of steps. -/
noncomputable def afterSteps (T : ℝ) (draws : Draws model.names.Chance) (start : model.State)
    (n : ℕ) : model.State :=
  (step T draws)^[n] start

/-- **The next event is clean** if its cell passes the level steeply, no other cell is at one, none
is due to die, and the time is not over. -/
def IsClean (T : ℝ) (draws : Draws model.names.Chance) (state : model.State) (key : Key model) :
    Prop :=
  PassesSteeply (fun s => past draws (advance (atNext draws state) s) key) ∧
    (∀ other ≠ key, past draws (atNext draws state) other < 0) ∧
      (∀ name, marginOf (atNext draws state) name .death < 0) ∧ state.t + firstTime draws state < T

/-- **What is drawn for an event goes wrong at a step** if that event comes then, for the first
time, and is not clean. -/
def GoesWrong (T : ℝ) (n : ℕ) (key : Key model) (draws : Draws model.names.Chance)
    (start : model.State) : Prop :=
  (∀ event, 0 < (draws event).1) ∧ IsQuiet draws (afterSteps T draws start n) ∧
    (∀ k < n, Holds T draws (afterSteps T draws start k) key) ∧
      IsDueBy T draws (afterSteps T draws start n) ∧
        0 ≤ past draws (atNext draws (afterSteps T draws start n)) key ∧
          ¬ IsClean T draws (afterSteps T draws start n) key

section Steps

variable (drawn : model.drawsLengths) (sound : model.isSound) (covered : model.isCovered)
  {start : model.State}
include drawn sound covered

/-- Such a colony stays one. -/
theorem IsSimple.after (wait_pos : ∀ event, 0 < (draws event).1) (simple : IsSimple limits start)
    (short : HasShortDaughters start) (n : ℕ) :
    IsSimple limits (Model.afterSteps T draws start n) ∧
      HasShortDaughters (Model.afterSteps T draws start n) := by
  induction n with
  | zero => exact ⟨simple, short⟩
  | succ n before =>
    unfold Model.afterSteps
    rw [Function.iterate_succ_apply']
    exact before.1.step drawn sound covered wait_pos before.2

/-- **Two alike stay alike**, as long as neither comes to the event for which they drew
differently. -/
theorem afterSteps_relength {key : Key model} {f : Name → Fin model.names.strains → ℝ → ℝ}
    (twins : Twins key f draws draws')
    (wait_pos : ∀ event, 0 < (draws event).1) (wait_pos' : ∀ event, 0 < (draws' event).1)
    (simple : IsSimple limits start) (simple' : IsSimple limits (relength f start))
    (short : HasShortDaughters start) (n : ℕ)
    (holds : ∀ k < n, Holds T draws (Model.afterSteps T draws start k) key)
    (holds' : ∀ k < n, Holds T draws' (Model.afterSteps T draws' (relength f start) k) key) :
    Model.afterSteps T draws' (relength f start) n =
      relength f (Model.afterSteps T draws start n) := by
  induction n with
  | zero => rfl
  | succ n before =>
    have same := before
      (fun k k_lt => holds k (by omega)) fun k k_lt => holds' k (by omega)
    have here := (simple.after (T := T) drawn sound covered wait_pos short n).1
    have here' := (simple'.after (T := T) drawn sound covered wait_pos' short n).1
    have now := holds' n (by omega)
    rw [same] at here' now
    have next := step_relength drawn sound covered twins here here' (holds n (by omega)) now
    rw [← same] at next
    simpa only [Model.afterSteps, Function.iterate_succ_apply'] using next

/-- **What is drawn for an event goes wrong with probability zero**, whatever else is drawn. The
other draws and the start are those of `v`, and differ from one `v` to another in what the event
waits for alone. The level that this sets comes from no value on a set of measure zero but with
probability zero. -/
theorem measure_goesWrong {V : Type*} [MeasurableSpace V] (ν : Measure V) {key : Key model}
    (world : V → Draws model.names.Chance × model.State)
    (simple : ∀ v, IsSimple limits (world v).2) (short : ∀ v, HasShortDaughters (world v).2)
    (alike : ∀ v₀, ∃ f : V → Name → Fin model.names.strains → ℝ → ℝ,
      (∀ v, Twins key (f v) (world v₀).1 (world v).1 ∧ (world v).2 = relength (f v) (world v₀).2) ∧
      ∀ state : model.State, Awaits state key → ∀ N : Set ℝ, volume N = 0 →
        ν {v | threshold (world v).1 (relength (f v) state) key ∈ N} = 0) (n : ℕ) :
    ν {v | GoesWrong T n key (world v).1 (world v).2} = 0 := by
  rcases eq_empty_or_nonempty {v | GoesWrong T n key (world v).1 (world v).2} with none | ⟨v₀, bad₀⟩
  · rw [none, measure_empty]
  obtain ⟨wait_pos₀, quiet₀, holds₀, due₀, reached₀, -⟩ := bad₀
  obtain ⟨f, twins, null⟩ := alike v₀
  set draws₀ := (world v₀).1
  set last := Model.afterSteps T draws₀ (world v₀).2 n with last_eq
  have simple₀ : IsSimple limits last := ((simple v₀).after drawn sound covered wait_pos₀
    (short v₀) n).1
  have facts₀ := atNext_facts drawn sound covered simple₀ quiet₀ due₀
  have awaits : Awaits last key :=
    (awaits_advance sound covered simple₀.inRange facts₀.1 key).mp (awaits_of_past reached₀)
  let along (t : ℝ) : ℝ := course (advance last t) key
  -- the first time at which another event is due
  let others : Set ℝ := {t | 0 ≤ t ∧ ((∃ other ≠ key, 0 ≤ past draws₀ (advance last t) other) ∨
    ∃ name, 0 ≤ marginOf (advance last t) name .death)}
  let levels : Set ℝ := criticalValues along ∪ {along (sInf others), along (T - last.t)}
  have small : volume levels = 0 := measure_union_null (volume_critical_eq_zero along)
    ((Set.toFinite _).measure_zero _)
  refine measure_mono_null (fun v bad => ?_) (null last awaits levels small)
  obtain ⟨wait_pos, quiet, holds, due, reached, wrong⟩ := bad
  obtain ⟨twin, starts⟩ := twins v
  have simple' := simple v
  rw [starts] at quiet holds due reached wrong simple'
  have same := afterSteps_relength (T := T) drawn sound covered twin wait_pos₀ wait_pos (simple v₀)
    simple' (short v₀) n holds₀ holds
  have short' : HasShortDaughters (relength (f v) (world v₀).2) := short v₀
  have simple_last := (simple'.after (T := T) drawn sound covered wait_pos short' n).1
  rw [same] at quiet due reached wrong simple_last
  rw [← last_eq] at quiet due reached wrong simple_last
  obtain ⟨-, t_le, -, -, undue, before, below, later⟩ :=
    atNext_facts drawn sound covered simple_last quiet due
  have t_pos := later key reached
  set t := firstTime (world v).1 (relength (f v) last) with t_eq
  set level := threshold (world v).1 (relength (f v) last) key with level_eq
  -- how far the cell is past the level, by how far she has come in the first world
  have past_eq (s : ℝ) (s_nonneg : 0 ≤ s) :
      past (world v).1 (advance (relength (f v) last) s) key = along s - level := by
    rw [past_advance sound covered simple_last.inRange s_nonneg
      ((awaits_relength key).mpr awaits)]
    obtain ⟨_, inRange⟩ := simple₀.inRange
    obtain ⟨_, inRange'⟩ := simple_last.inRange
    rw [advance_relength drawn (f v) sound covered inRange inRange' s_nonneg, course_relength]
  have reaches : along t = level := by
    have least := reached.trans_eq (past_eq t t_pos.le)
    have most := (past_eq t t_pos.le).symm.trans_le (below key)
    linarith
  change level ∈ levels
  by_contra rare
  -- the level is not the one at the first time at which another event is due
  have not_other (here : t ∈ others) : False := by
    refine rare (.inr (.inl ?_))
    have first : IsLeast others t := by
      refine ⟨here, fun s ⟨s_nonneg, due⟩ => not_lt.mp fun less => ?_⟩
      rcases due with ⟨other, different, due⟩ | ⟨name, dies⟩
      · have := before s ⟨s_nonneg, less⟩ other
        rw [past_advance_relength drawn sound covered twin simple₀ simple_last s_nonneg
          different] at this
        linarith
      · exact undue s ⟨s_nonneg, less⟩ name ⟨.inl .death, dies.trans_eq
          (marginOf_advance_relength drawn sound covered simple₀ simple_last s_nonneg name).symm⟩
    rw [first.csInf_eq, reaches]
  refine wrong ⟨?_, fun other different => ?_, fun name => ?_, ?_⟩
  · -- the level is not critical
    have steep := (passesSteeply_or_mem t_pos
      (hasDerivAt_course sound covered simple₀.inRange key t_pos) reaches fun s s_mem => by
        have := (past_eq s s_mem.1).symm.trans_lt (before s s_mem key)
        exact (by linarith : along s ≤ level)).resolve_right fun critical => rare (.inl critical)
    obtain ⟨m, above⟩ := steep
    refine ⟨m, fun q q_pos q_lt => (above q q_pos q_lt).trans_eq ?_⟩
    obtain ⟨_, inRange'⟩ := simple_last.inRange
    beta_reduce
    unfold atNext
    rw [← t_eq, advance_advance sound covered inRange' t_pos.le q_pos.le, past_eq _ (by linarith)]
  · -- no other cell is at a level
    exact not_le.mp fun due' => not_other ⟨t_pos.le, .inl ⟨other, different, due'.trans_eq
      (past_advance_relength drawn sound covered twin simple₀ simple_last t_pos.le different)⟩⟩
  · -- none is due to die
    exact not_le.mp fun dies => not_other ⟨t_pos.le, .inr ⟨name, dies.trans_eq
      (marginOf_advance_relength drawn sound covered simple₀ simple_last t_pos.le name)⟩⟩
  · -- nor where the time is over
    refine lt_of_le_of_ne (by linarith) fun over => rare (.inr (.inr ?_))
    have : T - last.t = t := by
      change last.t + t = T at over
      linarith
    rw [mem_singleton_iff, this, reaches]

end Steps

end MicroSimulator.Model

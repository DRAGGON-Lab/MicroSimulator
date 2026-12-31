module

public import MicroSimulator.WellPosedness.Clean.Almost /- measurable_past, measurableSet_holds -/

/-!
# In every document only the conditions can spoil a history

A history is clean if each of its events is. The events are of two kinds. A random event comes when
its wait is over, and the wait is drawn. An event on a condition, such as a division, a death, or a
change of strain, comes when a quantity of the cell reaches a level that the document states or that
was drawn for the cell at her birth.

This module proves that almost surely no random event goes wrong, `ae_not_waitGoesWrong`, whatever
the document says. The proof is that of `Replay` for a wait. Tell the history again with another
value `w` of one wait. Up to the event nothing changes, `afterSteps_agree`. So the event comes when
the cell has waited for the time `w`, on a course that does not depend on `w`. It goes wrong only if
`w` is a critical value of this course, the value at which some other event is due, or that at the
end. These numbers have measure zero.

The other numbers that are drawn for the events fall on no edge either, `ae_hitsNoEdge`. What is
left are the conditions, `MeetsConditions`. A cell that meets one has to go past it, and
the time must not be over just then. Whether this is so depends on the document. It cannot hold for
all of them, since a cell can come to rest just at a level that is stated. Where it holds the
history is clean, `exists_path_of_meetsConditions`, so for every document almost all histories
that meet their conditions cleanly are clean, `ae_path_of_meetsConditions`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws draws' : Draws model.names.Chance}
  {state start : model.State} {T : ℝ}

/-! ### When a random event goes wrong -/

/-- **No cell has waited long enough** for a random event. One may meet a condition. -/
def IsCalm (draws : Draws model.names.Chance) (state : model.State) : Prop :=
  ∀ name event, past draws state (name, some event) < 0

/-- **The next event is a random one that is clean.** The rate of the event is positive, no other
event is due, and the time is not over. -/
def IsAlone (T : ℝ) (draws : Draws model.names.Chance) (state : model.State) (key : Key model) :
    Prop :=
  PassesSteeply (fun s => past draws (advance (atNext draws state) s) key) ∧
    (∀ name event, (name, some event) ≠ key →
      past draws (atNext draws state) (name, some event) < 0) ∧
      (∀ name (kind : model.Condition), marginOf (atNext draws state) name kind < 0) ∧
        state.t + firstTime draws state < T

/-- **A wait goes wrong at a step** if it is over then, for the first time, and the event is not
clean. -/
def WaitGoesWrong (T : ℝ) (n : ℕ) (key : Key model) (draws : Draws model.names.Chance)
    (start : model.State) : Prop :=
  IsCalm draws (afterSteps T draws start n) ∧
    (∀ k < n, Holds T draws (afterSteps T draws start k) key) ∧
      IsDueBy T draws (afterSteps T draws start n) ∧
        0 ≤ past draws (atNext draws (afterSteps T draws start n)) key ∧
          ¬ IsAlone T draws (afterSteps T draws start n) key

section Null

variable (sound : model.isSound) (covered : model.isCovered)
include sound covered

/-- **At the next event** no cell has waited too long, and a wait is over only after some time. -/
theorem atNext_calm (inRange : ∃ reach, InRange limits reach state) (calm : IsCalm draws state)
    (due : IsDueBy T draws state) : 0 ≤ firstTime draws state ∧
      firstTime draws state ≤ T - state.t ∧
      (∃ name, IsDueTo draws (atNext draws state) name) ∧
      (∀ s ∈ Ico 0 (firstTime draws state), ∀ name, ¬ IsDueTo draws (advance state s) name) ∧
      (∀ name event, past draws (atNext draws state) (name, some event) ≤ 0) ∧
      ∀ name event, 0 ≤ past draws (atNext draws state) (name, some event) →
        0 < firstTime draws state := by
  obtain ⟨some, le⟩ := (isDueBy_iff sound covered inRange).mp due
  have least := isLeast_firstTime sound covered inRange some
  have nonneg : 0 ≤ firstTime draws state := least.1.1
  have none (s) (s_mem : s ∈ Ico 0 (firstTime draws state)) (name : Name) :
      ¬ IsDueTo draws (advance state s) name := fun due =>
    absurd (least.2 ⟨s_mem.1, name, due⟩) (not_le.mpr s_mem.2)
  have at_once (zero : 0 = firstTime draws state) (name) (event) :
      past draws (atNext draws state) (name, Option.some event) < 0 := by
    obtain ⟨_, inRange⟩ := inRange
    rw [atNext, ← zero, advance_zero sound covered inRange]
    exact calm name event
  refine ⟨nonneg, le, least.1.2, none, fun name event => ?_, fun name event reached =>
    nonneg.lt_of_ne fun zero => absurd reached (not_le.mpr (at_once zero name event))⟩
  rcases nonneg.eq_or_lt with zero | pos
  · exact (at_once zero name event).le
  have along := (continuousOn_past (draws := draws) sound covered inRange
    (name, Option.some event) _ pos.le).mono_left (nhdsWithin_mono _
      fun s (s_mem : s ∈ Ico 0 (firstTime draws state)) => s_mem.1)
  have : (𝓝[Ico 0 (firstTime draws state)] firstTime draws state).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico pos.ne]
    exact ⟨pos.le, le_rfl⟩
  exact le_of_tendsto along (eventually_nhdsWithin_of_forall fun s s_mem =>
    (not_le.mp fun reached => none s s_mem name (isDueTo_iff_wait.mpr (.inr ⟨event, reached⟩))).le)

/-- **One wait goes wrong with probability zero**, whatever else is drawn. -/
theorem waitGoesWrong_null (inRange : start ∈ statesInRange limits) (early : start.t ≤ T) (n : ℕ)
    (name : Name) (event : model.names.Chance × ℕ) (draws : Draws model.names.Chance)
    (z : ℕ → unitInterval) : expMeasure 1 {w | WaitGoesWrong T n (name, some event)
      (Function.update draws (name, some event) (w, z)) start} = 0 := by
  set key : Key model := (name, some event) with key_eq
  let world (w : ℝ) : Draws model.names.Chance := Function.update draws key (w, z)
  have wait_eq (w : ℝ) (state : model.State) : threshold (world w) state key = w := by
    simp [threshold, world, key_eq]
  have agree (w w' : ℝ) : Agree key (world w) (world w') := by
    refine ⟨fun other different => ?_, fun other => ?_⟩
    · simp only [world, Function.update_of_ne different]
    · by_cases same : other = key
      · subst same
        simp only [world, Function.update_self]
      · simp only [world, Function.update_of_ne same]
  rcases eq_empty_or_nonempty {w | WaitGoesWrong T n key (world w) start} with none | ⟨w₀, bad₀⟩
  · exact (congrArg _ none).trans measure_empty
  obtain ⟨calm₀, holds₀, due₀, reached₀, -⟩ := bad₀
  set last := afterSteps T (world w₀) start n with last_eq
  have valid : last ∈ statesInRange limits := (steps_inRange sound covered inRange early n).1
  have t₀ := (atNext_calm sound covered valid calm₀ due₀).1
  have awaits : Awaits last key :=
    (awaits_advance sound covered valid t₀ key).mp (awaits_of_past reached₀)
  let along (t : ℝ) : ℝ := course (advance last t) key
  -- the first time at which another event is due
  let others : Set ℝ := {t | 0 ≤ t ∧
    ((∃ name event, (name, some event) ≠ key ∧
      0 ≤ past (world w₀) (advance last t) (name, some event)) ∨
        ∃ name, ∃ kind : model.Condition, 0 ≤ marginOf (advance last t) name kind)}
  let levels : Set ℝ := criticalValues along ∪ {along (sInf others), along (T - last.t)}
  have small : volume levels = 0 := measure_union_null (volume_critical_eq_zero along)
    ((Set.toFinite _).measure_zero _)
  refine measure_mono_null (fun w bad => ?_) (withDensity_absolutelyContinuous _ _ small)
  obtain ⟨calm, holds, due, reached, wrong⟩ := bad
  have same := afterSteps_agree (T := T) sound covered (agree w₀ w) inRange early n holds₀ holds
  change IsCalm (world w) (afterSteps T (world w) start n) at calm
  change IsDueBy T (world w) (afterSteps T (world w) start n) at due
  change 0 ≤ past (world w) (atNext (world w) (afterSteps T (world w) start n)) key at reached
  change ¬ IsAlone T (world w) (afterSteps T (world w) start n) key at wrong
  rw [same, ← last_eq] at calm due reached wrong
  obtain ⟨-, t_le, -, undue, below, later⟩ := atNext_calm sound covered valid calm due
  have t_pos := later name event reached
  set t := firstTime (world w) last with t_eq
  have past_eq (s : ℝ) (s_nonneg : 0 ≤ s) :
      past (world w) (advance last s) key = along s - w := by
    rw [past_advance sound covered valid s_nonneg awaits, wait_eq]
  have reaches : along t = w := by
    have least := reached.trans_eq (past_eq t t_pos.le)
    have most := (past_eq t t_pos.le).symm.trans_le (below name event)
    linarith
  change w ∈ levels
  by_contra rare
  have not_other (here : t ∈ others) : False := by
    refine rare (.inr (.inl ?_))
    have first : IsLeast others t := by
      refine ⟨here, fun s ⟨s_nonneg, due⟩ => not_lt.mp fun less => ?_⟩
      rcases due with ⟨name, event, different, due⟩ | ⟨name, kind, met⟩
      · exact undue s ⟨s_nonneg, less⟩ name (isDueTo_iff_wait.mpr
          (.inr ⟨event, due.trans_eq (past_agree (agree w₀ w) different).symm⟩))
      · exact undue s ⟨s_nonneg, less⟩ name (isDueTo_iff_wait.mpr (.inl ⟨kind, met⟩))
    rw [first.csInf_eq, reaches]
  refine wrong ⟨?_, fun name event different => ?_, fun name kind => ?_, ?_⟩
  · have steep := (passesSteeply_or_mem t_pos
      (hasDerivAt_course sound covered valid key t_pos) reaches fun s s_mem => by
        have := not_le.mp fun reached => undue s s_mem name
          (isDueTo_iff_wait.mpr (.inr ⟨event, reached⟩))
        have := (past_eq s s_mem.1).symm.trans_lt this
        exact (by linarith : along s ≤ w)).resolve_right fun critical => rare (.inl critical)
    obtain ⟨m, above⟩ := steep
    refine ⟨m, fun q q_pos q_lt => (above q q_pos q_lt).trans_eq ?_⟩
    obtain ⟨_, valid⟩ := valid
    beta_reduce
    unfold atNext
    rw [← t_eq, advance_advance sound covered valid t_pos.le q_pos.le, past_eq _ (by linarith)]
  · exact not_le.mp fun due => not_other ⟨t_pos.le, .inl ⟨name, event, different,
      due.trans_eq (past_agree (agree w₀ w) different)⟩⟩
  · exact not_le.mp fun met => not_other ⟨t_pos.le, .inr ⟨name, kind, met⟩⟩
  · refine lt_of_le_of_ne (by linarith) fun over => rare (.inr (.inr ?_))
    have : T - last.t = t := by
      change last.t + t = T at over
      linarith
    rw [mem_singleton_iff, this, reaches]

/-- It is measurable whether a wait goes wrong. -/
theorem measurableSet_waitGoesWrong (inRange : start ∈ statesInRange limits) (early : start.t ≤ T)
    (n : ℕ) (key : Key model) :
    MeasurableSet {draws : Draws model.names.Chance | WaitGoesWrong T n key draws start} := by
  have random_draws : Measurable (id : Draws model.names.Chance → _) := measurable_id
  have within (k) (draws) : afterSteps T draws start k ∈ statesInRange limits :=
    (steps_inRange sound covered inRange early k).1
  have steps (k : ℕ) : StronglyMeasurable fun draws => afterSteps T draws start k := by
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ k before =>
      simp only [afterSteps, Function.iterate_succ_apply']
      exact stronglyMeasurable_step sound covered random_draws before (within k) T
  have next := stronglyMeasurable_atNext sound covered random_draws (steps n) (within n)
  have next_mem := atNext_mem (draws := id) sound covered (within n)
  have calm : MeasurableSet {draws | IsCalm draws (afterSteps T draws start n)} := by
    simp only [IsCalm, ofPred_forall]
    exact .iInter fun name => .iInter fun event => measurableSet_lt
      (measurable_past random_draws (steps n) (name, some event)) measurable_const
  have holds : MeasurableSet
      {draws | ∀ k < n, Holds T draws (afterSteps T draws start k) key} := by
    simp only [ofPred_forall]
    exact .iInter fun k => .iInter fun _ =>
      measurableSet_holds sound covered random_draws (steps k) (within k) key
  have steep : MeasurableSet {draws | PassesSteeply fun s =>
      past draws (advance (atNext draws (afterSteps T draws start n)) s) key} := by
    simp only [PassesSteeply, ofPred_exists, ofPred_forall]
    refine .iUnion fun m => .iInter fun q => .iInter fun q_pos => .iInter fun _ => ?_
    exact measurableSet_le measurable_const (measurable_past random_draws
      (stronglyMeasurable_advance sound covered next next_mem measurable_const
        fun _ => q_pos.le) key)
  have alone : MeasurableSet {draws | ∀ name event, (name, some event) ≠ key →
      past draws (atNext draws (afterSteps T draws start n)) (name, some event) < 0} := by
    simp only [ofPred_forall]
    exact .iInter fun name => .iInter fun event => .iInter fun _ =>
      measurableSet_lt (measurable_past random_draws next (name, some event)) measurable_const
  have stays : MeasurableSet {draws | ∀ name (kind : model.Condition),
      marginOf (atNext draws (afterSteps T draws start n)) name kind < 0} := by
    simp only [ofPred_forall, ← not_le]
    exact .iInter fun name => .iInter fun kind =>
      (measurableSet_excess sound random_draws next next_mem name (.inl kind)).compl
  have soon : MeasurableSet {draws | (afterSteps T draws start n).t +
      firstTime draws (afterSteps T draws start n) < T} :=
    measurableSet_lt ((State.continuous_t.comp_stronglyMeasurable (steps n)).measurable.add
      (measurable_firstTime sound covered random_draws (steps n) (within n))) measurable_const
  exact calm.inter (holds.inter
    ((measurableSet_isDueBy sound covered random_draws (steps n) (within n) T).inter
      ((measurableSet_le measurable_const (measurable_past random_draws next key)).inter
        (steep.inter (alone.inter (stays.inter soon))).compl)))

/-- **Almost surely no wait goes wrong.** -/
theorem ae_not_waitGoesWrong (inRange : start ∈ statesInRange limits) (early : start.t ≤ T) :
    ∀ᵐ draws ∂Draws.law (η := model.names.Chance), ∀ n name event,
      ¬ WaitGoesWrong T n (name, some event) draws start := by
  have probability : IsProbabilityMeasure (Draws.law (η := model.names.Chance)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => Draws.lawOfOne))
  have exponential := isProbabilityMeasure_expMeasure one_pos
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun name => ae_all_iff.mpr fun event => ?_
  have measurable := measurableSet_waitGoesWrong sound covered inRange early n (name, some event)
  refine measure_eq_zero_iff_ae_notMem.mp
    (infinitePi_eq_zero_of_update measurable (name, some event) fun draws => ?_)
  refine (Measure.prod_apply_symm (measurable_update (a := (name, some event)) draws
    measurable)).trans ?_
  refine (lintegral_congr fun z => ?_).trans lintegral_zero
  exact waitGoesWrong_null sound covered inRange early n name event draws z

end Null

/-! ### The conditions -/

/-- **A state passes its conditions.** A cell that meets one meets no other, and would at once
be past it if she went on. A lineage that is attached is not so just at the split. The event of one
cell does not decide what is due to another. -/
structure PassesConditions (draws : Draws model.names.Chance) (state : model.State) : Prop where
  /-- a cell meets one condition at a time -/
  only : ∀ name (kind other : model.Condition), 0 ≤ marginOf state name kind →
    0 ≤ marginOf state name other → other = kind
  /-- no lineage is attached just at the split of its cell -/
  beside : ∀ (i : state.alive) (kind : model.Condition), 0 ≤ marginOf state i kind →
    ¬ (model.strain (becoming state i).mark.strain).IsAtSplit (draws.ofDivision i) (state.cell i)
  /-- a cell goes past the condition -/
  beyond : ∀ name (kind : model.Condition), 0 ≤ marginOf state name kind →
    ∃ δ > 0, ∀ t ∈ Ioc 0 δ, 0 < marginOf (advance state t) name kind
  /-- the events of the cells are kept apart -/
  apart : KeepsApart draws state

/-- **A history up to `T` meets its conditions cleanly.** This is all that is asked of a history
besides what almost all have. -/
structure MeetsConditions (T : ℝ) (draws : Draws model.names.Chance) (start : model.State) :
    Prop where
  /-- the conditions met at an instant are passed, in whatever order the events come -/
  passes : ∀ n, IsDueBy T draws (afterSteps T draws start n) →
    ∀ now, Follows draws (atNext draws (afterSteps T draws start n)) now →
      PassesConditions draws now
  /-- the time is not over just then -/
  early : ∀ n, IsDueBy T draws (afterSteps T draws start n) →
    (∃ name, ∃ kind : model.Condition,
      0 ≤ marginOf (atNext draws (afterSteps T draws start n)) name kind) →
        (afterSteps T draws start n).t + firstTime draws (afterSteps T draws start n) < T

/-- Where no wait is over, what passes its conditions passes its events, and no wait is over after
them. -/
theorem IsCalm.passes (wait_pos : ∀ event, 0 < (draws event).1)
    (inRange : ∃ reach, InRange limits reach state) (calm : IsCalm draws state)
    (conditions : ∀ now, Follows draws state now → PassesConditions draws now)
    (edges : ∀ now, Follows draws state now → HitsNone draws now) {now : model.State}
    (follows : Follows draws state now) :
    (∃ reach, InRange limits reach now) ∧ IsCalm draws now ∧ Passes draws now ∧
      KeepsApart draws now := by
  have all : (∃ reach, InRange limits reach now) ∧ IsCalm draws now := by
    induction follows with
    | none => exact ⟨inRange, calm⟩
    | event _ due before =>
      obtain ⟨valid, calm⟩ := before
      refine ⟨valid.choose_spec.leave due, fun name event => not_le.mp fun reached => ?_⟩
      exact absurd (wait_of_leave valid wait_pos due reached ▸ reached) (not_le.mpr (calm _ _))
  obtain ⟨valid, calm⟩ := all
  have good := conditions now follows
  refine ⟨valid, calm, fun name due => ?_, good.apart⟩
  obtain ⟨kind, met⟩ := (isDueTo_iff_wait.mp due).resolve_right
    fun ⟨event, reached⟩ => absurd reached (not_le.mpr (calm _ _))
  refine ⟨.inl kind, fun other reached => ?_, fun i own edge =>
      good.beside i kind (own ▸ met) ((edges now follows).edges i _ edge).2,
    good.beyond name kind met⟩
  obtain other | sort := other
  · exact congrArg _ (good.only name kind other met reached)
  · exact absurd (reached.trans_eq (past_chance ⟨name, due.mem⟩ sort).symm)
      (not_le.mpr (calm _ _))

section Path

variable (sound : model.isSound) (covered : model.isCovered)
include sound covered

/-- **A random event that is alone is clean**, and so are the events on conditions that it brings
about. After it no wait is over, and its own is used. -/
theorem IsAlone.clean (wait_pos : ∀ event, 0 < (draws event).1)
    (inRange : ∃ reach, InRange limits reach (atNext draws state)) {name : Name}
    {event : model.names.Chance × ℕ} (alone : IsAlone T draws state (name, some event))
    (reached : 0 ≤ past draws (atNext draws state) (name, some event))
    (conditions : ∀ now, Follows draws (atNext draws state) now → PassesConditions draws now)
    (edges : ∀ now, Follows draws (atNext draws state) now → HitsNone draws now) :
    (∀ other, IsDueTo draws (atNext draws state) other → other = name) ∧
      IsCalm draws (leave draws (atNext draws state) name) ∧
      IsUsed (leave draws (atNext draws state) name) (name, some event) ∧
      ∀ now, Follows draws (atNext draws state) now → Passes draws now ∧ KeepsApart draws now := by
  obtain ⟨steep, others, stays, -⟩ := alone
  set here := atNext draws state
  have only {other : Name} {event' : model.names.Chance × ℕ}
      (past' : 0 ≤ past draws here (other, some event')) :
      ((other, some event') : Key model) = (name, some event) := by
    by_contra different
    exact absurd past' (not_le.mpr (others _ _ different))
  have due : IsDueTo draws here name := isDueTo_iff_wait.mpr (.inr ⟨event, reached⟩)
  have name_eq (other : Name) (due : IsDueTo draws here other) : other = name := by
    obtain ⟨event', reached⟩ := (isDueTo_iff_wait.mp due).resolve_left
      fun ⟨kind, met⟩ => absurd met (not_le.mpr (stays _ _))
    exact congrArg Prod.fst (only reached)
  have used : IsUsed (leave draws here name) (name, some event) :=
    isUsed_leave inRange reached (stays name) fun other reached =>
      Option.some.inj (congrArg Prod.snd (only reached))
  have calm : IsCalm draws (leave draws here name) := fun other event' =>
    not_le.mp fun after => by
      have same := only (after.trans_eq (wait_of_leave inRange wait_pos due after))
      rw [same] at after
      exact used.not_awaits (awaits_of_past after)
  refine ⟨name_eq, calm, used, fun now follows => ?_⟩
  have either : now = here ∨ Follows draws (leave draws here name) now := by
    induction follows with
    | none => exact .inl rfl
    | @event now other _ due' before =>
      rcases before with rfl | later
      · exact .inr (name_eq _ due' ▸ .none)
      · exact .inr (.event later due')
  rcases either with rfl | later
  swap
  · exact (calm.passes wait_pos (inRange.choose_spec.leave due)
      (fun now later => conditions now ((Follows.event .none due).trans later))
        (fun now later => edges now ((Follows.event .none due).trans later)) later).2.2
  refine ⟨fun other due' => ?_, (conditions _ .none).apart⟩
  obtain rfl := name_eq other due'
  have continuous : ContinuousOn (fun s => past draws (advance here s) (other, some event))
      (Ioi 0) := (continuousOn_past sound covered inRange _).mono Ioi_subset_Ici_self
  obtain ⟨δ, δ_pos, beyond⟩ := steep.exists_pos continuous
  obtain ⟨sort, count⟩ := event
  obtain ⟨cell, found, chances⟩ := awaits_of_past reached
  obtain rfl := Option.some.inj ((look_of_mem due.mem).symm.trans found)
  have waited := past_chance (draws := draws) ⟨other, due.mem⟩ sort
  rw [chances] at waited
  have excess := reached.trans_eq waited
  refine ⟨.inr sort, fun cause reached' => ?_, fun i own edge => ?_, δ, δ_pos,
    fun t t_mem => ?_⟩
  · obtain kind | sort' := cause
    · exact absurd reached' (not_le.mpr (stays other kind))
    · have := only (reached'.trans_eq (past_chance ⟨other, due.mem⟩ sort').symm)
      simp only [Prod.mk.injEq, Option.some.injEq, true_and] at this
      exact congrArg _ this.1
  · obtain ⟨⟨_, kind⟩, -⟩ := (edges _ .none).edges i _ edge
    exact absurd kind (by simp)
  · obtain ⟨_, inRange⟩ := inRange
    have same := (advance_cell sound covered inRange t_mem.1.le ⟨other, due.mem⟩).2.2
    have := past_chance (draws := draws) (state := advance here t) ⟨other, due.mem⟩ sort
    refine (beyond t t_mem).trans_eq (Eq.trans (congrArg (fun count =>
      past draws (advance here t) (other, Option.some (sort, count))) ?_) this)
    exact chances.symm.trans (congrFun same sort).symm

/-- **Where no wait goes wrong and the conditions are met cleanly, the path is clean.** -/
theorem exists_path_of_meetsConditions {stop : model.State} {N : ℕ}
    (wait_pos : ∀ event, 0 < (draws event).1) (inRange : start ∈ statesInRange limits)
    (waited : ∀ i, (start.cell i).waited = 0) (path : Path draws T False start N stop)
    (right : ∀ n name event, ¬ WaitGoesWrong T n (name, some event) draws start)
    (edges : HitsNoEdge T draws start) (meets : MeetsConditions T draws start) :
    Path draws T True start N stop := by
  have valid (n : ℕ) : afterSteps T draws start n ∈ statesInRange limits :=
    (steps_inRange sound covered inRange path.le n).1
  have next (n : ℕ) : afterSteps T draws start (n + 1) =
      step T draws (afterSteps T draws start n) :=
    Function.iterate_succ_apply' _ _ _
  -- one step, from a state in which no wait is over, and what was over before is used
  have one (n : ℕ) (due : IsDueBy T draws (afterSteps T draws start n))
      (calm : IsCalm draws (afterSteps T draws start n))
      (used : ∀ k < n, ∀ name event,
        0 ≤ past draws (atNext draws (afterSteps T draws start k)) (name, some event) →
          IsUsed (afterSteps T draws start n) (name, some event)) :
      ∃ name, afterSteps T draws start (n + 1) =
          leave draws (atNext draws (afterSteps T draws start n)) name ∧
        IsDueTo draws (atNext draws (afterSteps T draws start n)) name ∧
        (afterSteps T draws start n).t + firstTime draws (afterSteps T draws start n) < T ∧
        (∀ now, Follows draws (atNext draws (afterSteps T draws start n)) now →
          Passes draws now ∧ KeepsApart draws now) ∧
        IsCalm draws (afterSteps T draws start (n + 1)) ∧ ∀ k < n + 1, ∀ name event,
          0 ≤ past draws (atNext draws (afterSteps T draws start k)) (name, some event) →
            IsUsed (afterSteps T draws start (n + 1)) (name, some event) := by
    obtain ⟨t_nonneg, -, dues, -, -, -⟩ := atNext_calm sound covered (valid n) calm due
    have valid' : ∃ reach, InRange limits reach (atNext draws (afterSteps T draws start n)) := by
      obtain ⟨_, inRange⟩ := valid n
      exact inRange.advance sound covered t_nonneg
    have here := (isFirst_chosen dues).1
    have step_eq : afterSteps T draws start (n + 1) =
        leave draws (atNext draws (afterSteps T draws start n))
          (nameAt (chosen draws (atNext draws (afterSteps T draws start n)))) := by
      rw [next]
      unfold step
      rw [ite_eq_left due]
      rfl
    have old (k) (k_lt : k < n) (name) (event)
        (reached : 0 ≤ past draws (atNext draws (afterSteps T draws start k)) (name, some event)) :
        IsUsed (afterSteps T draws start (n + 1)) (name, some event) := by
      rw [step_eq]
      exact ((used k k_lt name event reached).advance sound covered (valid n) t_nonneg).leave
        valid' here
    by_cases over : ∃ name event,
        0 ≤ past draws (atNext draws (afterSteps T draws start n)) (name, some event)
    · obtain ⟨name, event, reached⟩ := over
      have alone : IsAlone T draws (afterSteps T draws start n) (name, some event) := by
        by_contra wrong
        refine right n name event ⟨calm, fun k k_lt _ => ?_, due, reached, wrong⟩
        by_contra! before
        exact (used k k_lt name event before).not_awaits
          ((awaits_advance sound covered (valid n) t_nonneg _).mp (awaits_of_past reached))
      obtain ⟨name_eq, calm', used', passes⟩ := alone.clean sound covered wait_pos valid' reached
        (meets.passes n due) (edges n)
      have own := name_eq _ here
      refine ⟨_, step_eq, here, alone.2.2.2, passes, ?_, fun k k_lt other event' reached' => ?_⟩
      · rw [step_eq, own]
        exact calm'
      · rcases (Nat.lt_succ_iff.mp k_lt).eq_or_lt with rfl | less
        swap
        · exact old k less other event' reached'
        have same : ((other, some event') : Key model) = (name, some event) := by
          by_contra different
          exact absurd reached' (not_le.mpr (alone.2.1 _ _ different))
        simp only [Prod.mk.injEq, Option.some.injEq] at same
        rw [step_eq, own, same.1, same.2]
        exact used'
    · push Not at over
      have calm' : IsCalm draws (atNext draws (afterSteps T draws start n)) := over
      have met := (isDueTo_iff_wait.mp here).resolve_right
        fun ⟨event, reached⟩ => absurd reached (not_le.mpr (over _ _))
      refine ⟨_, step_eq, here, meets.early n due ⟨_, met⟩,
        fun now follows =>
          (calm'.passes wait_pos valid' (meets.passes n due) (edges n) follows).2.2, ?_,
        fun k k_lt other event' reached' => ?_⟩
      · rw [step_eq]
        exact (calm'.passes wait_pos valid' (meets.passes n due) (edges n)
          (.event .none here)).2.1
      · rcases (Nat.lt_succ_iff.mp k_lt).eq_or_lt with rfl | less
        · exact absurd reached' (not_le.mpr (over _ _))
        · exact old k less other event' reached'
  have begins : IsCalm draws start := by
    refine fun name event => not_le.mp fun reached => ?_
    obtain ⟨sort, count⟩ := event
    have here := mem_of_look (awaits_of_past reached).choose_spec.1
    have positive := wait_pos (name, some (sort, count))
    rw [past_wait here, waited] at reached
    split_ifs at reached
    · rw [Pi.zero_apply] at reached
      linarith
    · linarith
  have along (n : ℕ) (all : ∀ k < n, IsDueBy T draws (afterSteps T draws start k)) :
      IsCalm draws (afterSteps T draws start n) ∧ ∀ k < n, ∀ name event,
        0 ≤ past draws (atNext draws (afterSteps T draws start k)) (name, some event) →
          IsUsed (afterSteps T draws start n) (name, some event) := by
    induction n with
    | zero => exact ⟨begins, fun k k_lt => absurd k_lt (Nat.not_lt_zero k)⟩
    | succ n before =>
      obtain ⟨calm, used⟩ := before fun k k_lt => all k (by omega)
      obtain ⟨_, -, -, -, -, calm', used'⟩ := one n (all n (by omega)) calm used
      exact ⟨calm', used'⟩
  obtain ⟨ended, stop_eq, all⟩ := path.steps sound covered inRange
  have from_step (m n : ℕ) (sum : n + m = N) :
      Path draws T True (afterSteps T draws start n) m stop := by
    induction m generalizing n with
    | zero =>
      obtain rfl : n = N := by omega
      rw [← stop_eq]
      exact .rest (steps_inRange sound covered inRange path.le n).2
        fun t t_mem name due => ended ⟨t, t_mem, name, due⟩
    | succ m step =>
      obtain ⟨calm, used⟩ := along n fun k k_lt => all k (by omega)
      have due := all n (by omega)
      obtain ⟨name, step_eq, here, t_lt, passes, -, -⟩ := one n due calm used
      obtain ⟨t_nonneg, -, -, undue, -, -⟩ := atNext_calm sound covered (valid n) calm due
      refine .event t_nonneg undue here (fun absent => absurd trivial absent)
        (fun _ => ⟨passes, t_lt⟩) ?_
      have rest := step (n + 1) (by omega)
      rw [step_eq] at rest
      exact rest
  exact from_step N 0 (Nat.zero_add N)

/-- **For every document almost all histories that meet their conditions cleanly are clean.** -/
theorem ae_path_of_meetsConditions (allowed : start ∈ model.starts)
    {outcome : Draws model.names.Chance → model.State}
    (reaches : ∀ᵐ draws ∂Draws.law, model.coupled.Reaches draws start T (outcome draws)) :
    ∀ᵐ draws ∂Draws.law, MeetsConditions T draws start →
      ∃ N, Path draws T True start N (outcome draws) := by
  obtain ⟨limits, inRange⟩ := IsStart.exists_inRange sound allowed
  by_cases early : start.t ≤ T
  · filter_upwards [ae_not_waitGoesWrong sound covered inRange early,
      ae_hitsNoEdge sound covered inRange early, reaches, Draws.ae_isEndless]
        with draws right edges ⟨N, stretch, history, ends⟩ endless meets
    exact ⟨N, ends ▸ exists_path_of_meetsConditions sound covered endless.wait_pos inRange
      allowed.waited_eq (Path.of_isHistory sound covered inRange history (clean := False) nofun)
        right edges meets⟩
  · filter_upwards [reaches] with draws ⟨N, stretch, history, ends⟩
    exact absurd (Path.of_isHistory sound covered inRange history (clean := False) nofun).le early

end Path

end MicroSimulator.Model

module

public import MicroSimulator.WellPosedness.Clean.Edges /- volume_isHit_eq_zero -/
public import MicroSimulator.WellPosedness.Clean.Waits /- IsUsed, afterSteps -/

/-!
# The numbers of an event are used once

Numbers are drawn for each event besides its wait: where a cell divides, at which length each
daughter will, which of them gets a molecule, and at which place a particle starts. This module
proves, for every document, that almost surely none of them falls on an edge, `ae_hitsNoEdge`.

For a cell that is given this holds, as `Edges` shows. But the cell is one of a history, and it has
to be excluded that the history knows the numbers beforehand. It does not. The numbers belong to one
event, by the name of the cell and the number of the event, and an event comes only once, as in
`Waits`. So let two draws differ in the numbers of one event alone, `Differ`. They have the same
events at the same times until this one comes, and leave the same states, `afterSteps_eq_of_differ`.
At the event the cell is thus one and the same whatever the numbers are, and almost no numbers are
on an edge for her.

Several events can fall at one instant, and what is left between two of them depends on the order in
which they are taken. There are countably many orders, `afterAll`, so the sentence holds for all of
them at once.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws draws' : Draws model.names.Chance}
  {state start : model.State} {T : ℝ} {key : Key model}

/-! ### The next event -/

section Next

variable {Ω : Type*} [MeasurableSpace Ω] (sound : model.isSound) (covered : model.isCovered)
  {draws : Ω → Draws model.names.Chance} (random_draws : Measurable draws)
  {state : Ω → model.State} (random : StronglyMeasurable state)
  (mem : ∀ ω, state ω ∈ statesInRange limits)
include sound covered mem

include random_draws random in
/-- The state at the next event is measurable. -/
theorem stronglyMeasurable_atNext :
    StronglyMeasurable fun ω => atNext (draws ω) (state ω) :=
  stronglyMeasurable_advance sound covered random mem
    (measurable_firstTime sound covered random_draws random mem) fun _ =>
      Real.sInf_nonneg fun _ due => due.1

omit [MeasurableSpace Ω] in
/-- It is in range. -/
theorem atNext_mem (ω : Ω) : atNext (draws ω) (state ω) ∈ statesInRange limits := by
  obtain ⟨_, inRange⟩ := mem ω
  exact inRange.advance sound covered (Real.sInf_nonneg fun _ due => due.1)

end Next

/-! ### Draws that differ in the numbers of one event -/

/-- **Draws that differ in the numbers of one event alone.** All waits are the same. -/
structure Differ (key : Key model) (draws draws' : Draws model.names.Chance) : Prop where
  /-- the waits are the same -/
  waits : ∀ event, (draws' event).1 = (draws event).1
  /-- so are the numbers of all other events -/
  numbers : ∀ event ≠ key, (draws' event).2 = (draws event).2

section Differ

variable (differ : Differ key draws draws')
include differ

/-- The same is due. -/
theorem excessOf_differ (state : model.State) (name : Name)
    (cause : model.Condition ⊕ model.names.Chance) :
    excessOf draws' state name cause = excessOf draws state name cause := by
  cases cause with
  | inl => rfl
  | inr sort =>
    by_cases here : name ∈ state.alive
    · rw [← past_chance ⟨name, here⟩, ← past_chance ⟨name, here⟩]
      have same (event) : threshold draws' state (name, some event) =
          threshold draws state (name, some event) := differ.waits _
      simp only [past, same]
    · simp [excessOf, here]

/-- So events are due to the same cells. -/
theorem isDueTo_differ (state : model.State) (name : Name) :
    IsDueTo draws' state name ↔ IsDueTo draws state name :=
  exists_congr fun cause => by rw [excessOf_differ differ]

/-- And at the same time. -/
theorem atNext_differ (state : model.State) : atNext draws' state = atNext draws state := by
  simp only [atNext, firstTime, dueTimes, isDueTo_differ differ]

/-- **An event leaves the same**, unless it uses the numbers. -/
theorem leave_differ (inRange : ∃ reach, InRange limits reach state) {name : Name}
    (due : IsDueTo draws state name) (unused : ¬ IsUsed (leave draws state name) key) :
    leave draws' state name = leave draws state name := by
  let i : state.alive := ⟨name, due.mem⟩
  have taken := isTaken_leave inRange due
  obtain ⟨_, valid⟩ := inRange
  by_cases met : ∃ kind : model.Condition, 0 ≤ marginOf state name kind
  · have met' : ∃ kind, 0 ≤ model.events.margin (settled state) i kind :=
      met.imp fun kind past => past.trans_eq (marginOf_eq i kind)
    have eq (draws : Draws model.names.Chance) : leave draws state name =
        model.events.jump (settled state) i (draws.ofDivision i) := by
      rw [show leave draws state name = _ from leave_eq draws i]
      unfold Events.after
      rw [ite_eq_left met']
    by_cases own : (name, none) = key
    · rw [eq draws']
      by_cases stays : name ∈ (leave draws state name).alive
      · rw [eq draws] at stays ⊢
        exact model.events.jump_eq (settled state) i _ _ (valid.orderly.isFresh i) stays
      · refine absurd ⟨?_, fun j same => ?_⟩ unused
        · exact own ▸ taken
        · refine absurd ?_ stays
          have same : (j : Name) = name := same.trans (congrArg Prod.fst own).symm
          have here := j.2
          rwa [same] at here
    · rw [eq, eq]
      exact congrArg (model.events.jump (settled state) i) (differ.numbers _ own)
  · have stays (kind : model.Condition) : marginOf state name kind < 0 :=
      not_le.mp fun past => met ⟨kind, past⟩
    obtain ⟨sort, happens⟩ := due.exists_sortOf stays
    have happens' : sortOf (fun sort => 0 ≤ excessOf draws' state name (.inr sort)) =
        some sort := by
      simp only [excessOf_differ differ]
      exact happens
    have eq := leave_of_sortOf (i := i) draws stays happens
    by_cases own : (name, some (sort, (state.cell i).chances sort)) = key
    · refine absurd ⟨own ▸ taken, fun j same => ⟨_, (congrArg Prod.snd own).symm, ?_⟩⟩ unused
      have after : (leave draws state name).IsAfterChance state i sort := by
        rw [show leave draws state name = _ from eq]
        exact model.events.after_chance (settled state) i sort _
      rw [after.chances_acting j (same.trans (congrArg Prod.fst own).symm), Function.update_self]
      exact Nat.lt_succ_self _
    · rw [show leave draws state name = _ from eq,
        show leave draws' state name = _ from leave_of_sortOf (i := i) draws' stays happens']
      have numbers : draws'.ofChance i (state.cell i) sort =
          draws.ofChance i (state.cell i) sort := differ.numbers _ own
      unfold chanceOf bornOf struckOf
      rw [numbers]

end Differ

/-! ### Events in any order -/

open Classical in
/-- **What is left of a state by events of the cells of a list**, the last first, each if one is
due. -/
noncomputable def afterAll (draws : Draws model.names.Chance) (state : model.State) :
    List Name → model.State
  | [] => state
  | name :: before =>
    if IsDueTo draws (afterAll draws state before) name then
      leave draws (afterAll draws state before) name
    else afterAll draws state before

/-- All that can follow a state is left so. -/
theorem Follows.exists_afterAll {now : model.State} (follows : Follows draws state now) :
    ∃ names, now = afterAll draws state names := by
  induction follows with
  | none => exact ⟨[], rfl⟩
  | @event now name _ due before =>
    obtain ⟨names, rfl⟩ := before
    exact ⟨name :: names, (ite_eq_left due).symm⟩

/-- It is in range if the state is. -/
theorem afterAll_inRange (inRange : ∃ reach, InRange limits reach state) (names : List Name) :
    ∃ reach, InRange limits reach (afterAll draws state names) := by
  induction names with
  | nil => exact inRange
  | cons name before within =>
    unfold afterAll
    split_ifs with due
    exacts [within.choose_spec.leave due, within]

/-- What is used stays used. -/
theorem IsUsed.afterAll (inRange : ∃ reach, InRange limits reach state)
    (used : IsUsed state key) (names : List Name) :
    IsUsed (Model.afterAll draws state names) key := by
  induction names with
  | nil => exact used
  | cons name before used =>
    unfold Model.afterAll
    split_ifs with due
    exacts [used.leave (afterAll_inRange inRange before) due, used]

/-- **It is the same for both draws**, as long as the numbers are not used. -/
theorem afterAll_differ (differ : Differ key draws draws')
    (inRange : ∃ reach, InRange limits reach state) (names : List Name)
    (unused : ¬ IsUsed (afterAll draws state names) key) :
    afterAll draws' state names = afterAll draws state names := by
  induction names with
  | nil => rfl
  | cons name before same =>
    have valid := afterAll_inRange (draws := draws) inRange before
    unfold afterAll at unused ⊢
    split_ifs at unused with due
    · have same := same fun used => unused (used.leave valid due)
      rw [same, ite_eq_left due, ite_eq_left ((isDueTo_differ differ _ _).mpr due)]
      exact leave_differ differ valid due unused
    · rw [same unused, ite_eq_right due, ite_eq_right (mt (isDueTo_differ differ _ _).mp due)]

/-! ### Edges -/

/-- **The numbers of an event hit an edge**, for the cell as she is in a state before it. -/
def HitsEdge (draws : Draws model.names.Chance) (state : model.State) (key : Key model) : Prop :=
  ∃ cell, look state key.1 = some cell ∧ match key.2 with
    | none => ∃ s, (model.strain s).IsHit (draws key).2 cell ∨
        (model.strain s).IsBornDue (draws key).2 cell
    | some (sort, count) => cell.chances sort = count ∧ model.IsChanceOnEdge cell sort (draws key).2

/-- Then they are not used yet. -/
theorem HitsEdge.not_isUsed (hits : HitsEdge draws state key) : ¬ IsUsed state key := by
  rintro ⟨-, used⟩
  obtain ⟨name, event⟩ := key
  obtain ⟨cell, found, hits⟩ := hits
  have here := mem_of_look found
  obtain rfl := Option.some.inj ((look_of_mem here).symm.trans found)
  obtain ⟨⟨sort, count⟩, rfl, less⟩ := used ⟨name, here⟩ rfl
  exact less.ne' hits.1

/-- **No numbers hit an edge in a state.** -/
structure HitsNone (draws : Draws model.names.Chance) (state : model.State) : Prop where
  /-- what is left is a lineage that is attached just at the split of its cell -/
  edges : ∀ (i : state.alive) (cause : model.Condition ⊕ model.names.Chance),
    IsOnEdge draws state i cause → (∃ kind, cause = .inl kind) ∧
      (model.strain (becoming state i).mark.strain).IsAtSplit (draws.ofDivision i) (state.cell i)
  /-- no daughter would be born just as long as where she divides -/
  born : ∀ (i : state.alive) s,
    ¬ (model.strain s).IsBornDue (draws.ofDivision i) (state.cell i)

/-- **The numbers of a history up to `T` hit no edge**, in whatever order the events of an instant
come. -/
def HitsNoEdge (T : ℝ) (draws : Draws model.names.Chance) (start : model.State) : Prop :=
  ∀ n now, Follows draws (atNext draws (afterSteps T draws start n)) now → HitsNone draws now

section Almost

variable (sound : model.isSound) (covered : model.isCovered)
include sound covered

/-- The state at the next event is in range. -/
private theorem atNext_inRange (inRange : ∃ reach, InRange limits reach state) :
    ∃ reach, InRange limits reach (atNext draws state) :=
  inRange.choose_spec.advance sound covered (Real.sInf_nonneg fun _ due => due.1)

/-- What is used stays so through a step. -/
private theorem isUsed_step (inRange : ∃ reach, InRange limits reach state)
    (used : IsUsed state key) : IsUsed (step T draws state) key := by
  unfold step
  split_ifs with due
  · obtain ⟨some, -⟩ := (isDueBy_iff sound covered inRange).mp due
    have least := (isLeast_firstTime sound covered inRange some).1
    exact (used.advance sound covered inRange least.1).leave
      (inRange.choose_spec.advance sound covered least.1) (isFirst_chosen least.2).1
  · exact used

/-- **Steps are the same for both draws**, as long as the numbers are not used. -/
theorem afterSteps_eq_of_differ (differ : Differ key draws draws')
    (inRange : start ∈ statesInRange limits) (early : start.t ≤ T) (n : ℕ)
    (unused : ¬ IsUsed (afterSteps T draws start n) key) :
    afterSteps T draws' start n = afterSteps T draws start n := by
  induction n with
  | zero => rfl
  | succ n same =>
    have valid : ∃ reach, InRange limits reach (afterSteps T draws start n) :=
      (steps_inRange sound covered inRange early n).1
    have next (draws) : afterSteps T draws start (n + 1) =
        step T draws (afterSteps T draws start n) := Function.iterate_succ_apply' _ _ _
    rw [next] at unused
    have same := same fun used => unused (isUsed_step sound covered valid used)
    rw [next, next, same]
    unfold step at unused ⊢
    have times : IsDueBy T draws' (afterSteps T draws start n) ↔
        IsDueBy T draws (afterSteps T draws start n) := by
      simp only [IsDueBy, isDueTo_differ differ]
    split_ifs at unused with due
    · rw [ite_eq_left due, ite_eq_left (times.mpr due)]
      obtain ⟨some, -⟩ := (isDueBy_iff sound covered valid).mp due
      have least := (isLeast_firstTime sound covered valid some).1
      have there := atNext_differ differ (afterSteps T draws start n)
      unfold atNext at there
      have who : chosen draws' = chosen (model := model) draws := by
        funext state
        simp only [chosen, IsFirst, isDueTo_differ differ]
      rw [there, who]
      exact leave_differ differ (valid.choose_spec.advance sound covered least.1)
        (isFirst_chosen least.2).1 unused
    · rw [ite_eq_right due, ite_eq_right (mt times.mp due)]

/-- **Almost no numbers of an event hit an edge**, whatever else is drawn. -/
theorem hitsEdge_null (inRange : start ∈ statesInRange limits) (early : start.t ≤ T) (n : ℕ)
    (names : List Name) (key : Key model) (draws : Draws model.names.Chance) (w : ℝ) :
    evenly {z | HitsEdge (Function.update draws key (w, z)) (afterAll
      (Function.update draws key (w, z)) (atNext (Function.update draws key (w, z))
        (afterSteps T (Function.update draws key (w, z)) start n)) names) key} = 0 := by
  let world (z : ℕ → unitInterval) : Draws model.names.Chance := Function.update draws key (w, z)
  let there (z : ℕ → unitInterval) : model.State :=
    afterAll (world z) (atNext (world z) (afterSteps T (world z) start n)) names
  change evenly {z | HitsEdge (world z) (there z) key} = 0
  rcases eq_empty_or_nonempty {z | HitsEdge (world z) (there z) key} with none | ⟨z₀, hits₀⟩
  · exact (congrArg _ none).trans measure_empty
  have same (z) : there z = there z₀ := by
    have differ : Differ key (world z₀) (world z) := by
      refine ⟨fun event => ?_, fun event other => ?_⟩
      · by_cases own : event = key
        · subst own
          simp only [world, Function.update_self]
        · simp only [world, Function.update_of_ne own]
      · simp only [world, Function.update_of_ne other]
    have valid := (steps_inRange (draws := world z₀) sound covered inRange early n).1
    have valid' := atNext_inRange (draws := world z₀) sound covered valid
    have nonneg : 0 ≤ firstTime (world z₀) (afterSteps T (world z₀) start n) :=
      Real.sInf_nonneg fun _ due => due.1
    have steps := afterSteps_eq_of_differ sound covered differ inRange early n fun used =>
      hits₀.not_isUsed ((used.advance sound covered valid nonneg).afterAll valid' names)
    change afterAll (world z) (atNext (world z) (afterSteps T (world z) start n)) names = _
    rw [steps, atNext_differ differ]
    exact afterAll_differ differ valid' names hits₀.not_isUsed
  obtain ⟨cell, found, -⟩ := hits₀
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key
  · refine measure_mono_null (fun z hits => ?_) (measure_iUnion_null fun s =>
      measure_union_null (volume_isHit_eq_zero (model.strain s) cell)
        (volume_isBornDue_eq_zero (model.strain s) cell))
    obtain ⟨cell', found', s, hit⟩ := hits
    rw [same z] at found'
    obtain rfl := Option.some.inj (found.symm.trans found')
    simp only [world, Function.update_self] at hit
    exact mem_iUnion.mpr ⟨s, hit⟩
  · refine measure_mono_null (fun z hits => ?_) (model.volume_isChanceOnEdge_eq_zero cell sort)
    obtain ⟨cell', found', -, hit⟩ := hits
    rw [same z] at found'
    obtain rfl := Option.some.inj (found.symm.trans found')
    simp only [world, Function.update_self] at hit
    exact hit

omit covered in
/-- What is left by events in an order is strongly measurable. -/
private theorem stronglyMeasurable_afterAll {there : Draws model.names.Chance → model.State}
    (random : StronglyMeasurable there) (within : ∀ draws, there draws ∈ statesInRange limits)
    (names : List Name) : StronglyMeasurable fun draws => afterAll draws (there draws) names := by
  induction names with
  | nil => exact random
  | cons name before random =>
    exact stronglyMeasurable_leave measurable_id random name sound fun cause =>
      measurableSet_excess sound measurable_id random
        (fun draws => afterAll_inRange (within draws) before) name cause

omit sound covered in
/-- It is measurable whether numbers hit an edge. -/
private theorem measurableSet_hitsEdge {there : Draws model.names.Chance → model.State}
    (random : StronglyMeasurable there) (key : Key model) :
    MeasurableSet {draws | HitsEdge draws (there draws) key} := by
  rcases isEmpty_or_nonempty model.names.Cell with none | ⟨⟨other⟩⟩
  · convert MeasurableSet.empty
    exact eq_empty_iff_forall_notMem.mpr fun _ ⟨cell, _⟩ => none.elim cell
  obtain ⟨name, event⟩ := key
  let cell (draws) := State.cellOr other (there draws) name
  have random_cell : StronglyMeasurable cell :=
    (State.continuous_cellOr other name).comp_stronglyMeasurable random
  have numbers : Measurable fun draws : Draws model.names.Chance => (draws (name, event)).2 :=
    (measurable_pi_apply _).snd
  have eq : {draws | HitsEdge draws (there draws) (name, event)} =
      {draws | name ∈ (there draws).alive} ∩ {draws | match event with
        | none => ∃ s, (model.strain s).IsHit (draws (name, event)).2 (cell draws) ∨
            (model.strain s).IsBornDue (draws (name, event)).2 (cell draws)
        | some (sort, count) => (cell draws).chances sort = count ∧
          model.IsChanceOnEdge (cell draws) sort (draws (name, event)).2} := by
    ext draws
    constructor
    · rintro ⟨found, eq, hits⟩
      refine ⟨mem_of_look eq, ?_⟩
      have : cell draws = found := by
        simp only [cell, cellOr_eq_look, eq, Option.getD_some]
      rw [mem_ofPred_eq, this]
      cases event <;> exact hits
    · rintro ⟨here, hits⟩
      refine ⟨cell draws, ?_, ?_⟩
      · simp only [cell, cellOr_eq_look, look_of_mem here, Option.getD_some]
      · cases event <;> exact hits
  rw [eq]
  refine (measurableSet_mem_alive random name).inter ?_
  cases event with
  | none =>
    simp only [ofPred_exists]
    exact .iUnion fun s => (measurableSet_isHit (model.strain s) numbers random_cell).union
      (measurableSet_isBornDue (model.strain s) numbers random_cell)
  | some event =>
    have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random_cell
    have counts : Measurable fun draws => (cell draws).chances event.1 :=
      ((continuous_apply event.1).comp_stronglyMeasurable parts.snd.snd.snd.fst).measurable
    exact (counts (measurableSet_singleton event.2)).inter
      (model.measurableSet_isChanceOnEdge numbers random_cell event.1)

/-- **Almost surely the numbers of a history hit no edge**, whatever the document says. -/
theorem ae_hitsNoEdge (inRange : start ∈ statesInRange limits) (early : start.t ≤ T) :
    ∀ᵐ draws ∂Draws.law, HitsNoEdge T draws start := by
  have probability : IsProbabilityMeasure (Draws.law (η := model.names.Chance)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => Draws.lawOfOne))
  have exponential := isProbabilityMeasure_expMeasure one_pos
  have within (k) (draws) : afterSteps T draws start k ∈ statesInRange limits :=
    (steps_inRange sound covered inRange early k).1
  have steps (k : ℕ) : StronglyMeasurable fun draws => afterSteps T draws start k := by
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ k before =>
      simp only [afterSteps, Function.iterate_succ_apply']
      exact stronglyMeasurable_step sound covered measurable_id before (within k) T
  have all : ∀ᵐ draws ∂Draws.law (η := model.names.Chance), ∀ n names key, ¬ HitsEdge draws
      (afterAll draws (atNext draws (afterSteps T draws start n)) names) key := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun names => ae_all_iff.mpr fun key => ?_
    have next := stronglyMeasurable_atNext sound covered measurable_id (steps n) (within n)
    have measurable := measurableSet_hitsEdge (stronglyMeasurable_afterAll sound next
      (atNext_mem (draws := id) sound covered (within n)) names) key
    refine measure_eq_zero_iff_ae_notMem.mp
      (infinitePi_eq_zero_of_update measurable key fun draws => ?_)
    refine (Measure.measure_prod_null (measurable_update (a := key) draws measurable)).mpr
      (.of_forall fun w => ?_)
    exact hitsEdge_null sound covered inRange early n names key draws w
  filter_upwards [all] with draws right n now follows
  obtain ⟨names, rfl⟩ := follows.exists_afterAll
  refine ⟨fun i cause edge => ?_, fun i s born =>
    right n names (i, none) ⟨_, look_of_mem i.2, s, .inr born⟩⟩
  cases cause with
  | inl kind =>
    refine ⟨⟨kind, rfl⟩, ((model.strain _).onEdge_iff.mp edge).resolve_left fun hit => ?_⟩
    exact right n names (i, none) ⟨_, look_of_mem i.2, _, .inl hit⟩
  | inr sort =>
    exact absurd ⟨_, look_of_mem i.2, rfl, edge⟩ (right n names (i, some (sort, _)))

end Almost

end MicroSimulator.Model

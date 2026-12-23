module

public import MicroSimulator.Document.NearPath /- exists_first, tendsto_advance_inRange -/
public import MicroSimulator.Document.RandomLeave /- stronglyMeasurable_leave -/

/-!
# The outcome is measurable

A history takes one event after another, and each step is a measurable function of the draws: the
first time at which an event is due, the state at that time, and what the event leaves. After as
many steps as the history has events, the time runs out. `Model.outcome` is the state that this
leads to, and `Model.stronglyMeasurable_outcome` says that it is a strongly measurable function of
the draws.
-/

@[expose] public section

open Filter Topology MeasureTheory TopologicalSpace Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-! ### One step -/

/-- The times after which an event is due. -/
def dueTimes (state : model.State) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ name, IsDueTo (advance state t) name}

/-- **The first time at which an event is due**, and `0` where none ever is. -/
noncomputable def firstTime (state : model.State) : ℝ :=
  sInf (dueTimes state)

/-- **An event is due** before the time `T` is over. -/
def IsDueBy (T : ℝ) (state : model.State) : Prop :=
  ∃ t ∈ Icc 0 (T - state.t), ∃ name, IsDueTo (advance state t) name

/-- The names of cells, counted. -/
def nameAt (n : ℕ) : Name :=
  (Encodable.decode n).getD []

/-- **The cell of the next event**: of those to which one is due, the first that is counted. -/
noncomputable def chosen (state : model.State) : ℕ :=
  sInf {n | IsDueTo state (nameAt n)}

open Classical in
/-- **One step** of a history up to the time `T`: the next event, if there is one. -/
noncomputable def step (T : ℝ) (draws : Draws) (state : model.State) : model.State :=
  if IsDueBy T state then
    leave draws (advance state (firstTime state))
      (nameAt (chosen (advance state (firstTime state))))
  else state

/-- **How many steps** a history takes until the time is over. -/
noncomputable def stepCount (T : ℝ) (draws : Draws) (start : model.State) : ℕ :=
  sInf {n | ¬ IsDueBy T ((step T draws)^[n] start)}

/-- **The outcome** at the time `T`: the state after all steps and the time that is left. -/
noncomputable def outcome (T : ℝ) (draws : Draws) (start : model.State) : model.State :=
  let last := (step T draws)^[stepCount T draws start] start
  advance last (T - last.t)

/-- An event that is due to some cell is due to that which is chosen. -/
theorem isDueTo_chosen {state : model.State} (some : ∃ name, IsDueTo state name) :
    IsDueTo state (nameAt (chosen state)) := by
  obtain ⟨name, due⟩ := some
  refine Nat.sInf_mem (s := {n | IsDueTo state (nameAt n)}) ⟨Encodable.encode name, ?_⟩
  change IsDueTo state (nameAt _)
  rwa [nameAt, Encodable.encodek]

section Steps

variable (sound : model.isSound) (covered : model.coversDevice) {limits : model.Limits}
  {state : model.State} (inRange : ∃ reach, InRange limits reach state) {T : ℝ} {draws : Draws}
include sound covered inRange

/-- The first time is the least at which an event is due. -/
theorem isLeast_firstTime (some : (dueTimes state).Nonempty) :
    IsLeast (dueTimes state) (firstTime state) := by
  obtain ⟨T, T_nonneg, due⟩ := some
  obtain ⟨t, t_mem, due, first⟩ := exists_first sound covered inRange
    ⟨T, ⟨T_nonneg, le_rfl⟩, due⟩
  have least : IsLeast (dueTimes state) t := ⟨⟨t_mem.1, due⟩, fun s ⟨s_nonneg, name, due⟩ =>
    not_lt.mp fun before => first s ⟨s_nonneg, before⟩ name due⟩
  rwa [firstTime, least.csInf_eq]

/-- An event is due by a time if the first one is. -/
theorem isDueBy_iff : IsDueBy T state ↔
    (dueTimes state).Nonempty ∧ firstTime state ≤ T - state.t := by
  constructor
  · rintro ⟨t, t_mem, due⟩
    have some : (dueTimes state).Nonempty := ⟨t, t_mem.1, due⟩
    exact ⟨some, ((isLeast_firstTime sound covered inRange some).2 ⟨t_mem.1, due⟩).trans t_mem.2⟩
  · rintro ⟨some, le⟩
    have first := (isLeast_firstTime sound covered inRange some).1
    exact ⟨_, ⟨first.1, le⟩, first.2⟩

/-- A step leads to a state in range, before the time is over. -/
theorem step_inRange (later : state.t ≤ T) :
    (∃ reach, InRange limits reach (step T draws state)) ∧ (step T draws state).t ≤ T := by
  unfold step
  split_ifs with due
  · obtain ⟨some, le⟩ := (isDueBy_iff sound covered inRange).mp due
    have first := (isLeast_firstTime sound covered inRange some).1
    obtain ⟨_, within⟩ := inRange
    obtain ⟨far, within⟩ := within.advance sound covered first.1
    refine ⟨⟨far, within.leave (isDueTo_chosen first.2) draws⟩, ?_⟩
    rw [leave_t, advance_t]
    linarith
  · exact ⟨inRange, later⟩

/-- So do several. -/
theorem steps_inRange (later : state.t ≤ T) (n : ℕ) :
    (∃ reach, InRange limits reach ((step T draws)^[n] state)) ∧
      ((step T draws)^[n] state).t ≤ T := by
  induction n with
  | zero => exact ⟨inRange, later⟩
  | succ n before =>
    rw [Function.iterate_succ_apply']
    exact step_inRange sound covered before.1 before.2

/-- **The steps follow a path to its end.** -/
theorem Path.steps {n : ℕ} {stop : model.State} (path : Path draws T False state n stop) :
    ¬ IsDueBy T ((step T draws)^[n] state) ∧
      advance ((step T draws)^[n] state) (T - ((step T draws)^[n] state).t) = stop := by
  induction n generalizing state with
  | zero =>
    cases path with
    | rest later quiet => exact ⟨fun ⟨t, t_mem, name, due⟩ => quiet t t_mem name due, rfl⟩
  | succ n rest =>
    cases path with
    | @event _ _ t name _ t_nonneg quiet due _ after =>
    have before := after.le
    rw [leave_t, advance_t] at before
    have least : IsLeast (dueTimes state) t := ⟨⟨t_nonneg, name, due⟩, fun s ⟨s_nonneg, _, due⟩ =>
      not_lt.mp fun before => quiet s ⟨s_nonneg, before⟩ _ due⟩
    have due_by : IsDueBy T state := ⟨t, ⟨t_nonneg, by linarith⟩, name, due⟩
    have step_eq : step T draws state =
        leave draws (advance state t) (nameAt (chosen (advance state t))) := by
      unfold step
      rw [ite_eq_left due_by, firstTime, least.csInf_eq]
    have within : ∃ reach, InRange limits reach (advance state t) := by
      obtain ⟨_, inRange⟩ := inRange
      exact inRange.advance sound covered t_nonneg
    have first := isDueTo_chosen ⟨name, due⟩
    obtain ⟨m, same, path⟩ := Path.of_due sound covered within first
      (Path.now sound covered within due (clean := False) nofun after)
    obtain rfl : n = m := Nat.succ.inj same
    rw [Function.iterate_succ_apply, step_eq]
    obtain ⟨reach, within⟩ := within
    exact rest ⟨reach, within.leave first draws⟩ path

/-- **The outcome is the end of the path.** -/
theorem outcome_eq {n : ℕ} {stop : model.State} (path : Path draws T False state n stop) :
    outcome T draws state = stop := by
  obtain ⟨ended, stop_eq⟩ := path.steps sound covered inRange
  have first : ¬ IsDueBy T ((step T draws)^[stepCount T draws state] state) :=
    Nat.sInf_mem (s := {n | ¬ IsDueBy T ((step T draws)^[n] state)}) ⟨n, ended⟩
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le
    (Nat.sInf_le (s := {n | ¬ IsDueBy T ((step T draws)^[n] state)}) ended)
  have still : (step T draws)^[stepCount T draws state + more] state =
      (step T draws)^[stepCount T draws state] state := by
    rw [add_comm, Function.iterate_add_apply]
    have fixed : step T draws ((step T draws)^[stepCount T draws state] state) =
        (step T draws)^[stepCount T draws state] state := ite_eq_right first
    exact Function.iterate_fixed fixed more
  change (step T draws)^[stepCount T draws state + more] state = _ at still
  have stop_eq' : advance ((step T draws)^[stepCount T draws state + more] state)
      (T - ((step T draws)^[stepCount T draws state + more] state).t) = stop := stop_eq
  rw [still] at stop_eq'
  exact stop_eq'

end Steps

/-! ### Each step is measurable -/

/-- **What holds around every point where it holds** is measurable for a random point. -/
theorem measurableSet_of_eventually {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [PseudoMetrizableSpace E] {f : Ω → E} (random : StronglyMeasurable f) {X : Set E}
    (mem : ∀ ω, f ω ∈ X) {P : E → Prop} (around : ∀ x ∈ X, P x → ∀ᶠ y in 𝓝[X] x, P y) :
    MeasurableSet {ω | P (f ω)} := by
  borelize E
  have open_P : IsOpen {x : X | P x} := isOpen_iff_eventually.mpr fun x here => by
    have := around x x.2 here
    rwa [nhdsWithin_eq_map_subtype_coe x.2, eventually_map] at this
  exact (random.measurable.subtype_mk (h := mem)) open_P.measurableSet

/-- **The least of a random set of numbers is measurable**, if it is for each number whether it is
in the set. -/
theorem measurableSet_sInf_eq {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Set ℕ}
    (mem : ∀ n, MeasurableSet {ω | n ∈ S ω}) (n : ℕ) : MeasurableSet {ω | sInf (S ω) = n} := by
  have : {ω | sInf (S ω) = n} = ({ω | n ∈ S ω} ∩ ⋂ m < n, {ω | m ∈ S ω}ᶜ) ∪
      ((⋂ m, {ω | m ∈ S ω}ᶜ) ∩ {_ω | n = 0}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro rfl
      rcases (S ω).eq_empty_or_nonempty with none | some
      · exact .inr ⟨fun m => none ▸ notMem_empty m, none ▸ Nat.sInf_empty⟩
      · exact .inl ⟨Nat.sInf_mem some, fun m less => Nat.notMem_of_lt_sInf less⟩
    · rintro (⟨here, less⟩ | ⟨none, rfl⟩)
      · exact le_antisymm (Nat.sInf_le here) (not_lt.mp fun before =>
          less _ before (Nat.sInf_mem ⟨n, here⟩))
      · rw [eq_empty_of_forall_notMem none, Nat.sInf_empty]
  rw [this]
  exact ((mem n).inter (.biInter (to_countable _) fun m _ => (mem m).compl)).union
    ((MeasurableSet.iInter fun m => (mem m).compl).inter (.const _))

section Random

variable {Ω : Type*} [MeasurableSpace Ω] (sound : model.isSound) (covered : model.coversDevice)
  {limits : model.Limits} {state : Ω → model.State} (random : StronglyMeasurable state)
  (mem : ∀ ω, state ω ∈ statesInRange limits)
include sound covered random mem

/-- It is measurable whether a condition is met. -/
theorem measurableSet_margin (name : Name) (kind : Condition) :
    MeasurableSet {ω | 0 ≤ marginOf (state ω) name kind} := by
  have := measurableSet_of_eventually random mem (P := fun state => marginOf state name kind < 0)
    fun _ ⟨_, inRange⟩ less =>
      (tendsto_marginOf sound covered inRange name kind).eventually_lt_const less
  refine .of_compl ?_
  convert this using 1
  ext ω
  simp

/-- It is measurable whether an event is due to a cell. -/
theorem measurableSet_isDueTo (name : Name) : MeasurableSet {ω | IsDueTo (state ω) name} := by
  have : {ω | IsDueTo (state ω) name} = ⋃ kind, {ω | 0 ≤ marginOf (state ω) name kind} := by
    ext ω
    simp [IsDueTo]
  exact this ▸ .iUnion fun kind => measurableSet_margin sound covered random mem name kind

/-- It is measurable whether an event is due within a time. -/
theorem measurableSet_due_within {t : ℝ} (t_nonneg : 0 ≤ t) :
    MeasurableSet {ω | ∃ s ∈ Icc 0 t, ∃ name, IsDueTo (advance (state ω) s) name} := by
  have := measurableSet_of_eventually random mem
    (P := fun state => ∀ s ∈ Icc 0 t, ∀ name, ¬ IsDueTo (advance state s) name)
    fun _ inRange quiet => by
      obtain ⟨η, η_pos, near⟩ := exists_quiet sound covered inRange t_nonneg quiet
      exact near.mono fun _ quiet s s_mem => quiet s ⟨s_mem.1, by linarith [s_mem.2]⟩
  refine .of_compl ?_
  convert this using 1
  ext ω
  simp

/-- It is measurable whether an event is ever due. -/
theorem measurableSet_nonempty_dueTimes : MeasurableSet {ω | (dueTimes (state ω)).Nonempty} := by
  have : {ω | (dueTimes (state ω)).Nonempty} =
      ⋃ n : ℕ, {ω | ∃ s ∈ Icc (0 : ℝ) n, ∃ name, IsDueTo (advance (state ω) s) name} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t, t_nonneg, due⟩
      obtain ⟨n, le⟩ := exists_nat_ge t
      exact ⟨n, t, ⟨t_nonneg, le⟩, due⟩
    · rintro ⟨_, t, t_mem, due⟩
      exact ⟨t, t_mem.1, due⟩
  exact this ▸ .iUnion fun n => measurableSet_due_within sound covered random mem n.cast_nonneg

/-- **The first time at which an event is due is measurable.** -/
theorem measurable_firstTime : Measurable fun ω => firstTime (state ω) := by
  refine measurable_of_Iic fun t => ?_
  rcases lt_or_ge t 0 with before | t_nonneg
  · have : (fun ω => firstTime (state ω)) ⁻¹' Iic t = ∅ := by
      refine eq_empty_of_forall_notMem fun ω (le : firstTime (state ω) ≤ t) => ?_
      have : 0 ≤ firstTime (state ω) := Real.sInf_nonneg fun _ due => due.1
      linarith
    exact this ▸ .empty
  · have : (fun ω => firstTime (state ω)) ⁻¹' Iic t =
        {ω | ∃ s ∈ Icc 0 t, ∃ name, IsDueTo (advance (state ω) s) name} ∪
          {ω | (dueTimes (state ω)).Nonempty}ᶜ := by
      ext ω
      change firstTime (state ω) ≤ t ↔ _ ∨ ¬ (dueTimes (state ω)).Nonempty
      by_cases some : (dueTimes (state ω)).Nonempty
      · have least := isLeast_firstTime sound covered (mem ω) some
        refine ⟨fun le => .inl ⟨_, ⟨least.1.1, le⟩, least.1.2⟩, fun either => ?_⟩
        obtain ⟨s, s_mem, due⟩ := either.resolve_right (not_not.mpr some)
        exact (least.2 ⟨s_mem.1, due⟩).trans s_mem.2
      · refine ⟨fun _ => .inr some, fun _ => ?_⟩
        rw [firstTime, not_nonempty_iff_eq_empty.mp some, Real.sInf_empty]
        exact t_nonneg
    exact this ▸ (measurableSet_due_within sound covered random mem t_nonneg).union
      (measurableSet_nonempty_dueTimes sound covered random mem).compl

/-- It is measurable whether an event is due by a time. -/
theorem measurableSet_isDueBy (T : ℝ) : MeasurableSet {ω | IsDueBy T (state ω)} := by
  have : {ω | IsDueBy T (state ω)} = {ω | (dueTimes (state ω)).Nonempty} ∩
      {ω | firstTime (state ω) ≤ T - (state ω).t} := by
    ext ω
    exact isDueBy_iff sound covered (mem ω)
  exact this ▸ (measurableSet_nonempty_dueTimes sound covered random mem).inter
    (measurableSet_le (measurable_firstTime sound covered random mem)
      ((State.continuous_t.comp_stronglyMeasurable random).measurable.const_sub T))

/-- **The state after a random time is strongly measurable.** -/
theorem stronglyMeasurable_advance {time : Ω → ℝ} (random_time : Measurable time)
    (nonneg : ∀ ω, 0 ≤ time ω) : StronglyMeasurable fun ω => advance (state ω) (time ω) := by
  refine ContinuousOn.comp_stronglyMeasurable (g := fun p : model.State × ℝ => advance p.1 p.2)
    (s := statesInRange limits ×ˢ Ici 0) ?_ (random.prodMk random_time.stronglyMeasurable)
      fun ω => ⟨mem ω, nonneg ω⟩
  rintro ⟨start, t⟩ ⟨⟨_, inRange⟩, t_nonneg⟩
  unfold ContinuousWithinAt
  rw [nhdsWithin_prod_eq]
  exact tendsto_advance sound covered inRange t_nonneg

/-- **A step is strongly measurable.** -/
theorem stronglyMeasurable_step (T : ℝ) {draws : Ω → Draws} (random_draws : Measurable draws) :
    StronglyMeasurable fun ω => step T (draws ω) (state ω) := by
  classical
  have nonneg (ω) : 0 ≤ firstTime (state ω) := Real.sInf_nonneg fun _ due => due.1
  let there (ω : Ω) : model.State := advance (state ω) (firstTime (state ω))
  have random_there : StronglyMeasurable there := stronglyMeasurable_advance sound covered random
    mem (measurable_firstTime sound covered random mem) nonneg
  have mem_there (ω) : there ω ∈ statesInRange limits := by
    obtain ⟨_, inRange⟩ := mem ω
    exact inRange.advance sound covered (nonneg ω)
  have left : StronglyMeasurable fun ω => if IsDueTo (there ω) (nameAt (chosen (there ω))) then
      leave (draws ω) (there ω) (nameAt (chosen (there ω))) else there ω :=
    stronglyMeasurable_choose (n := fun ω => chosen (there ω))
      (measurableSet_sInf_eq fun n =>
        measurableSet_isDueTo sound covered random_there mem_there (nameAt n))
      (fun n => stronglyMeasurable_leave random_draws random_there (nameAt n) fun kind =>
        measurableSet_margin sound covered random_there mem_there (nameAt n) kind) fun _ => rfl
  have eq : (fun ω => step T (draws ω) (state ω)) = fun ω => if IsDueBy T (state ω) then
      if IsDueTo (there ω) (nameAt (chosen (there ω))) then
        leave (draws ω) (there ω) (nameAt (chosen (there ω))) else there ω
      else state ω := by
    funext ω
    unfold step
    by_cases due : IsDueBy T (state ω)
    · have some := ((isDueBy_iff sound covered (mem ω)).mp due).1
      have first := (isLeast_firstTime sound covered (mem ω) some).1
      rw [ite_eq_left due, ite_eq_left due, ite_eq_left (isDueTo_chosen first.2)]
    · rw [ite_eq_right due, ite_eq_right due]
  rw [eq]
  exact left.ite (measurableSet_isDueBy sound covered random mem T) random

end Random

/-- **The outcome is a strongly measurable function of the draws.** -/
theorem stronglyMeasurable_outcome (sound : model.isSound) (covered : model.coversDevice)
    {limits : model.Limits} {start : model.State} (inRange : ∃ reach, InRange limits reach start)
    {T : ℝ} (later : start.t ≤ T) : StronglyMeasurable fun draws => outcome T draws start := by
  have within (draws : Draws) (n : ℕ) :=
    steps_inRange sound covered inRange (draws := draws) later n
  have steps (n : ℕ) : StronglyMeasurable fun draws => (step T draws)^[n] start := by
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ n before =>
      simp only [Function.iterate_succ_apply']
      exact stronglyMeasurable_step sound covered before (fun draws => (within draws n).1) T
        measurable_id
  refine stronglyMeasurable_choose (n := fun draws => stepCount T draws start)
    (measurableSet_sInf_eq fun n =>
      (measurableSet_isDueBy sound covered (steps n) (fun draws => (within draws n).1) T).compl)
    (h := fun n draws => advance ((step T draws)^[n] start) (T - ((step T draws)^[n] start).t))
    (fun n => stronglyMeasurable_advance sound covered (steps n) (fun draws => (within draws n).1)
      ((State.continuous_t.comp_stronglyMeasurable (steps n)).measurable.const_sub T)
        fun draws => sub_nonneg.mpr (within draws n).2) fun _ => rfl

end MicroSimulator.Model

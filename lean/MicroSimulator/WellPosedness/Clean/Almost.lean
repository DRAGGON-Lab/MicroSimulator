module

public import MicroSimulator.Foundations.Redraw /- infinitePi_eq_zero_of_update -/
public import MicroSimulator.WellPosedness.Clean.Founders /- founding_update -/
public import MicroSimulator.WellPosedness.Clean.Path /- exists_path_of_not_goesWrong -/

/-!
# Almost all histories are clean

`Replay` proves that what is drawn for one event goes wrong with probability zero, whatever else is
drawn. Here this is put together for all events. The numbers that a history draws are independent.
So a set of draws has probability zero if it has for each way to fix all numbers but one,
`infinitePi_eq_zero_of_update`, once the set is known to be measurable, `measurableSet_goesWrong`.

There are three kinds of number. The wait for a random event has one of its own among the draws. The
length at which a daughter divides comes from one of the numbers for the division of her parent, one
for each daughter. And the length at which a founder divides comes from the numbers `v` with which
the colony starts. Since `v` and the draws of the history are independent, they can be fixed in
either order. An event is known by the name of its cell and its count, and there are countably many
of these, as there are of steps. So almost surely nothing goes wrong for any of them,
`ae_not_goesWrong`. And almost surely no founder is just as long as where it divides,
`ae_past_ne_zero`.

It follows that almost all histories whose deaths are clean, `DiesCleanly`, are clean altogether,
for almost all `v` and any numbers `u` that are drawn for the founders besides, `ae_path`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {T : ℝ}

/-! ### It is measurable whether something goes wrong -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω] (sound : model.isSound) (covered : model.isCovered)
  {draws : Ω → Draws model.names.Chance} (random_draws : Measurable draws)

section State

variable {state : Ω → model.State} (random : StronglyMeasurable state)
  (mem : ∀ ω, state ω ∈ statesInRange limits)
include sound covered random_draws random

omit sound covered in
/-- How far a cell is past a level is measurable. -/
theorem measurable_past (key : Key model) :
    Measurable fun ω => past (draws ω) (state ω) key :=
  ((continuous_past key).comp_stronglyMeasurable
    (random_draws.stronglyMeasurable.prodMk random)).measurable

include mem

/-- The state at the next event is measurable. -/
theorem stronglyMeasurable_atNext :
    StronglyMeasurable fun ω => atNext (draws ω) (state ω) :=
  stronglyMeasurable_advance sound covered random mem
    (measurable_firstTime sound covered random_draws random mem) fun _ =>
      Real.sInf_nonneg fun _ due => due.1

omit [MeasurableSpace Ω] random_draws random in
/-- It is in range. -/
theorem atNext_mem (ω : Ω) : atNext (draws ω) (state ω) ∈ statesInRange limits := by
  obtain ⟨_, inRange⟩ := mem ω
  exact inRange.advance sound covered (Real.sInf_nonneg fun _ due => due.1)

omit sound covered mem in
/-- It is measurable whether no cell is at a level. -/
theorem measurableSet_isQuiet : MeasurableSet {ω | IsQuiet (draws ω) (state ω)} := by
  simp only [IsQuiet, ofPred_forall]
  exact .iInter fun key => measurableSet_lt (measurable_past random_draws random key)
    measurable_const

/-- It is measurable whether the next event is another. -/
theorem measurableSet_holds (key : Key model) :
    MeasurableSet {ω | Holds T (draws ω) (state ω) key} := by
  have later := measurable_past random_draws
    (stronglyMeasurable_atNext sound covered random_draws random mem) key
  have : {ω | Holds T (draws ω) (state ω) key} = {ω | IsDueBy T (draws ω) (state ω)}ᶜ ∪
      {ω | past (draws ω) (atNext (draws ω) (state ω)) key < 0} := by
    ext ω
    simp [Holds, imp_iff_not_or]
  exact this ▸ (measurableSet_isDueBy sound covered random_draws random mem T).compl.union
    (measurableSet_lt later measurable_const)

/-- It is measurable whether the next event is clean. -/
theorem measurableSet_isClean (key : Key model) :
    MeasurableSet {ω | IsClean T (draws ω) (state ω) key} := by
  have next := stronglyMeasurable_atNext sound covered random_draws random mem
  have next_mem := atNext_mem (draws := draws) sound covered mem
  have steep : MeasurableSet {ω | PassesSteeply fun s =>
      past (draws ω) (advance (atNext (draws ω) (state ω)) s) key} := by
    simp only [PassesSteeply, ofPred_exists, ofPred_forall]
    refine .iUnion fun m => .iInter fun q => .iInter fun q_pos => .iInter fun _ => ?_
    exact measurableSet_le measurable_const (measurable_past random_draws
      (stronglyMeasurable_advance sound covered next next_mem measurable_const
        fun _ => q_pos.le) key)
  have alone : MeasurableSet {ω | ∀ other ≠ key,
      past (draws ω) (atNext (draws ω) (state ω)) other < 0} := by
    simp only [ofPred_forall]
    exact .iInter fun other => .iInter fun _ =>
      measurableSet_lt (measurable_past random_draws next other) measurable_const
  have early : MeasurableSet {ω | (state ω).t + firstTime (draws ω) (state ω) < T} :=
    measurableSet_lt ((State.continuous_t.comp_stronglyMeasurable random).measurable.add
      (measurable_firstTime sound covered random_draws random mem)) measurable_const
  have lives : MeasurableSet
      {ω | ∀ name, marginOf (atNext (draws ω) (state ω)) name .death < 0} := by
    simp only [ofPred_forall, ← not_le]
    exact .iInter fun name =>
      (measurableSet_excess sound random_draws next next_mem name (.inl .death)).compl
  exact steep.inter (alone.inter (lives.inter early))

end State

variable {start : Ω → model.State} (random : StronglyMeasurable start)
  (mem : ∀ ω, start ω ∈ statesInRange limits) (early : ∀ ω, (start ω).t ≤ T)
include sound covered random_draws random mem early

/-- **It is measurable whether what is drawn for an event goes wrong at a step.** -/
theorem measurableSet_goesWrong (n : ℕ) (key : Key model) :
    MeasurableSet {ω | GoesWrong T n key (draws ω) (start ω)} := by
  have within (k) (ω) : afterSteps T (draws ω) (start ω) k ∈ statesInRange limits :=
    (steps_inRange sound covered (mem ω) (early ω) k).1
  have steps (k : ℕ) : StronglyMeasurable fun ω => afterSteps T (draws ω) (start ω) k := by
    induction k with
    | zero => exact random
    | succ k before =>
      simp only [afterSteps, Function.iterate_succ_apply']
      exact stronglyMeasurable_step sound covered random_draws before (within k) T
  have waits : MeasurableSet {ω | ∀ event, 0 < (draws ω event).1} := by
    simp only [ofPred_forall]
    exact .iInter fun event => measurableSet_lt measurable_const
      ((measurable_pi_apply event).comp random_draws).fst
  have quiet := measurableSet_isQuiet random_draws (steps n)
  have holds : MeasurableSet
      {ω | ∀ k < n, Holds T (draws ω) (afterSteps T (draws ω) (start ω) k) key} := by
    simp only [ofPred_forall]
    exact .iInter fun k => .iInter fun _ =>
      measurableSet_holds sound covered random_draws (steps k) (within k) key
  have next := stronglyMeasurable_atNext sound covered random_draws (steps n) (within n)
  exact waits.inter (quiet.inter (holds.inter
    ((measurableSet_isDueBy sound covered random_draws (steps n) (within n) T).inter
      ((measurableSet_le measurable_const (measurable_past random_draws next key)).inter
        (measurableSet_isClean sound covered random_draws (steps n) (within n) key).compl))))

end Random

/-! ### Each number drawn again -/

/-- With the same lengths a state is what it is. -/
theorem relength_self (state : model.State) : relength (fun _ _ D => D) state = state := rfl

section Redraw

variable (drawn : model.drawsLengths) (sound : model.isSound) (covered : model.isCovered)
include drawn sound covered

omit drawn sound covered in
/-- The twins of a wait. -/
private theorem twins_wait {draws draws' : Draws model.names.Chance} {key : Key model}
    (others : ∀ event ≠ key, draws' event = draws event) (own : (draws' key).2 = (draws key).2) :
    Twins key (fun _ _ D => D) draws draws' := by
  have numbers (event) : (draws' event).2 = (draws event).2 := by
    by_cases same : event = key
    exacts [same ▸ own, congrArg Prod.snd (others event same)]
  refine ⟨fun _ _ _ _ => rfl, fun event other => congrArg Prod.fst (others event other),
    fun name event => numbers _, fun name n _ _ => congrFun (numbers _) n,
    fun name _ second s l => ?_⟩
  exact congrArg (fun x : ℕ → unitInterval => (model.strain s).nextDivision (drawFor x second 3) l)
    (numbers (name, none))

/-- **No wait goes wrong**: whatever else is drawn, the wait of one event does with probability
zero. -/
private theorem wait_null {start : model.State} (simple : IsSimple limits start)
    (short : HasShortDaughters start) (n : ℕ) (name : Name) (event : model.names.Chance × ℕ)
    (draws : Draws model.names.Chance) (z : ℕ → unitInterval) :
    expMeasure 1 {w | GoesWrong T n (name, some event)
      (Function.update draws (name, some event) (w, z)) start} = 0 := by
  refine measure_goesWrong drawn sound covered (expMeasure 1)
    (fun w => (Function.update draws (name, some event) (w, z), start)) (fun _ => simple)
      (fun _ => short) (fun w₀ => ⟨fun _ _ _ D => D,
        fun w => ⟨twins_wait (fun other different => ?_) ?_, rfl⟩, fun state _ N null => ?_⟩) n
  · simp [Function.update_of_ne different]
  · simp
  · have same : {w : ℝ | threshold (Function.update draws (name, some event) (w, z))
        (relength (fun _ _ D => D) state) (name, some event) ∈ N} = N := by
      ext w
      simp [threshold]
    rw [same]
    exact withDensity_absolutelyContinuous _ _ null

omit sound covered in
/-- A length that is drawn again is in a set of measure zero with probability zero. -/
private theorem length_null {state : model.State} {name : Name}
    (awaits : Awaits state (name, none)) (draws : unitInterval → Draws model.names.Chance)
    (x₀ : unitInterval) {N : Set ℝ} (null : volume N = 0) :
    volume {x | threshold (draws x) (relength (drawnAgain name x₀ x) state) (name, none) ∈ N} =
      0 := by
  obtain ⟨cell, found, divides⟩ := awaits
  have found : look state name = some cell := found
  have value (x) : threshold (draws x) (relength (drawnAgain name x₀ x) state) (name, none) =
      cell.mark.divisionLength - drawnLength cell.mark.strain x₀ +
        drawnLength cell.mark.strain x := by
    simp only [threshold, look_relength, found, Option.map_some, Option.elim_some]
    exact ite_eq_left rfl
  simp only [value]
  exact volume_drawnLength drawn divides _ null

/-- **No daughter's length goes wrong.** -/
private theorem daughter_null {start : model.State} (simple : IsSimple limits start)
    (short : HasShortDaughters start)
    {parent : Name} (parent_ne : parent ≠ []) (second : Bool)
    (founders : ∀ i ∈ start.alive, ∃ n, i = [n]) (n : ℕ) (draws : Draws model.names.Chance)
    (w : ℝ) (z : ℕ → unitInterval) :
    volume {x | GoesWrong T n (parent.daughter second, none) (Function.update draws (parent, none)
      (w, Function.update z (6 + second.toNat + 1) x)) start} = 0 := by
  refine measure_goesWrong drawn sound covered volume
    (fun x => (Function.update draws (parent, none)
      (w, Function.update z (6 + second.toNat + 1) x), start)) (fun _ => simple)
      (fun _ => short) (fun x₀ => ⟨drawnAgain (parent.daughter second) x₀, fun x => ⟨?_, ?_⟩,
        fun state awaits N null => length_null drawn awaits _ x₀ null⟩) n
  · dsimp only
    refine ⟨fun name s D other => ite_eq_right fun same => other (by rw [same]),
      fun event _ => ?_, fun name event => ?_, fun name k k_ne k_ne' => ?_,
      fun name name_ne side s l => ?_⟩
    · by_cases own : event = (parent, none)
      · subst own
        simp
      · simp [Function.update_of_ne own]
    · have : ((name, some event) : Name × Option (model.names.Chance × ℕ)) ≠ (parent, none) := by
        simp
      rw [Function.update_of_ne this, Function.update_of_ne this]
    · by_cases own : name = parent
      · subst own
        simp only [Function.update_self]
        have : k ≠ 6 + second.toNat + 1 := by cases second <;> simp <;> omega
        rw [Function.update_of_ne this, Function.update_of_ne this]
      · have : ((name, none) : Name × Option (model.names.Chance × ℕ)) ≠ (parent, none) := by
          simpa using own
        rw [Function.update_of_ne this, Function.update_of_ne this]
    · by_cases own : name = parent
      · subst own
        simp only [Function.update_self, drawFor]
        by_cases sides : side = second
        · subst sides
          have : 2 * 3 + side.toNat + 1 = 6 + side.toNat + 1 := rfl
          rw [this, Function.update_self, Function.update_self]
          unfold drawnAgain
          rw [ite_eq_left rfl]
          exact nextDivision_again s x₀ x l
        · have index : 2 * 3 + side.toNat + 1 ≠ 6 + second.toNat + 1 := by
            cases side <;> cases second <;> simp at sides ⊢
          have names : Name.daughter name side ≠ Name.daughter name second := by
            cases side <;> cases second <;> simp [Name.daughter] at sides ⊢
          rw [Function.update_of_ne index, Function.update_of_ne index]
          exact (ite_eq_right names).symm
      · have : ((name, none) : Name × Option (model.names.Chance × ℕ)) ≠ (parent, none) := by
          simpa using own
        have names : Name.daughter name side ≠ Name.daughter parent second := fun same =>
          own (List.append_inj_left' same rfl)
        rw [Function.update_of_ne this, Function.update_of_ne this]
        exact (ite_eq_right names).symm
  · refine (relength_self start).symm.trans (relength_congr fun name alive s D => ?_)
    refine (ite_eq_right fun same => ?_).symm
    obtain ⟨m, rfl⟩ := founders name alive
    have := congrArg List.length same
    simp [Name.daughter, parent_ne] at this

/-- **No founder's length goes wrong.** -/
private theorem founder_null {u : ℕ → ℕ → unitInterval}
    (simple : ∀ v, IsSimple limits (model.founding (withFirst u v)))
    (short : ∀ v, HasShortDaughters (model.founding (withFirst u v))) (m n : ℕ)
    (draws : Draws model.names.Chance) (v : ℕ → unitInterval) :
    volume {x | GoesWrong T n ([m], none) draws
      (model.founding (withFirst u (Function.update v m x)))} = 0 := by
  refine measure_goesWrong drawn sound covered volume
    (fun x => (draws, model.founding (withFirst u (Function.update v m x)))) (fun _ => simple _)
      (fun _ => short _) (fun x₀ => ⟨drawnAgain [m] x₀, fun x => ⟨?_, founding_update u v m x₀ x⟩,
        fun state awaits N null => length_null drawn awaits _ x₀ null⟩) n
  refine ⟨fun name s D other => ite_eq_right fun same => other (by rw [same]), fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ => rfl, fun name name_ne side s l => ?_⟩
  refine (ite_eq_right fun same => ?_).symm
  have := congrArg List.length same
  simp [Name.daughter, name_ne] at this

/-- What goes wrong is drawn for a founder or a daughter. -/
private theorem named_of_goesWrong {draws : Draws model.names.Chance} {start : model.State}
    (simple : IsSimple limits start) (short : HasShortDaughters start) {n : ℕ} {key : Key model}
    (wrong : GoesWrong T n key draws start) : (∃ m, key.1 = [m]) ∨
      ∃ parent : Name, parent ≠ [] ∧ ∃ second, key.1 = parent.daughter second := by
  obtain ⟨wait_pos, quiet, -, due, reached, -⟩ := wrong
  have simple := (simple.after (T := T) drawn sound covered wait_pos short n).1
  have later := (atNext_facts drawn sound covered simple quiet due).2.2.1
  refine later.named key.1 ?_
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key <;> obtain ⟨cell, found, -⟩ := awaits_of_past reached <;>
    exact mem_of_look found

/-- **Almost surely nothing goes wrong**, whatever numbers `u` are drawn for the founders besides
their lengths. -/
theorem ae_not_goesWrong (u : ℕ → ℕ → unitInterval) (T_nonneg : 0 ≤ T) :
    ∀ᵐ v ∂Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval),
      ∀ᵐ draws ∂Draws.law (η := model.names.Chance), ∀ n key,
        ¬ GoesWrong T n key draws (model.founding (withFirst u v)) := by
  have probability : IsProbabilityMeasure (Draws.law (η := model.names.Chance)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => Draws.lawOfOne))
  have exponential := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨limits, inRange⟩ := exists_inRange_founding sound u
  have simple (v) := (isSimple_founding drawn sound (withFirst u v) (inRange v)).1
  have short (v) := (isSimple_founding drawn sound (withFirst u v) (inRange v)).2.1
  have random := (continuous_founding drawn u).stronglyMeasurable
  have all (n : ℕ) (key : Key model) :
      ∀ᵐ v ∂Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval),
        ∀ᵐ draws ∂Draws.law (η := model.names.Chance),
          ¬ GoesWrong T n key draws (model.founding (withFirst u v)) := by
    have measurable_draws (v) : MeasurableSet {draws : Draws model.names.Chance |
        GoesWrong T n key draws (model.founding (withFirst u v))} :=
      measurableSet_goesWrong sound covered measurable_id stronglyMeasurable_const
        (fun _ => inRange v) (fun _ => T_nonneg) n key
    by_cases named : (∃ m, key.1 = [m]) ∨
        ∃ parent : Name, parent ≠ [] ∧ ∃ second, key.1 = parent.daughter second
    swap
    · exact .of_forall fun v => .of_forall fun draws wrong =>
        named (named_of_goesWrong drawn sound covered (simple v) (short v) wrong)
    obtain ⟨name, _ | event⟩ := key
    · rcases named with ⟨m, rfl⟩ | ⟨parent, parent_ne, second, rfl⟩
      · -- the length of a founder
        refine (Measure.ae_ae_comm (p := fun v draws =>
          ¬ GoesWrong T n ([m], none) draws (model.founding (withFirst u v))) ?_).mpr
            (.of_forall fun draws => ?_)
        · exact (measurableSet_goesWrong sound covered measurable_snd
            (random.comp_measurable measurable_fst) (fun p => inRange p.1)
              (fun _ => T_nonneg) n ([m], none)).compl
        · refine measure_eq_zero_iff_ae_notMem.mp (infinitePi_eq_zero_of_update ?_ m fun v => ?_)
          · exact measurableSet_goesWrong sound covered measurable_const random inRange
              (fun _ => T_nonneg) n ([m], none)
          · exact founder_null drawn sound covered simple short m n draws v
      · -- the length of a daughter
        refine .of_forall fun v => measure_eq_zero_iff_ae_notMem.mp
          (infinitePi_eq_zero_of_update (measurable_draws v) (parent, none) fun draws => ?_)
        refine (Measure.measure_prod_null (measurable_update draws (measurable_draws v))).mpr
          (.of_forall fun w => ?_)
        refine infinitePi_eq_zero_of_update ?_ (6 + second.toNat + 1) fun z => ?_
        · exact measurable_prodMk_left (measurable_update draws (measurable_draws v))
        · refine daughter_null drawn sound covered (simple v) (short v) parent_ne second
            (fun i alive => ?_) n draws w z
          obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp alive
          exact ⟨m, rfl⟩
    · -- a wait
      refine .of_forall fun v => measure_eq_zero_iff_ae_notMem.mp
        (infinitePi_eq_zero_of_update (measurable_draws v) (name, some event) fun draws => ?_)
      have measurable := measurable_update (a := (name, some event)) draws (measurable_draws v)
      refine (Measure.prod_apply_symm measurable).trans ?_
      refine (lintegral_congr fun z => ?_).trans lintegral_zero
      exact wait_null drawn sound covered (simple v) (short v) n name event draws z
  have each := ae_all_iff.mpr fun n => ae_all_iff.mpr (all n)
  filter_upwards [each] with v each
  exact ae_all_iff.mpr fun n => ae_all_iff.mpr (each n)

omit sound covered in
/-- **Almost surely no founder is just as long as where it divides.** -/
theorem ae_past_ne_zero (u : ℕ → ℕ → unitInterval) :
    ∀ᵐ v ∂Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval),
      ∀ (draws : Draws model.names.Chance) name,
        past draws (model.founding (withFirst u v)) (name, none) ≠ 0 := by
  set draws₀ : Draws model.names.Chance := fun _ => (0, 0)
  have one (m : ℕ) : ∀ᵐ v ∂Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval),
      past draws₀ (model.founding (withFirst u v)) ([m], none) ≠ 0 := by
    refine measure_eq_zero_iff_ae_notMem.mp (infinitePi_eq_zero_of_update
      (E := {v | past draws₀ (model.founding (withFirst u v)) ([m], none) = 0}) ?_ m fun v => ?_)
    · exact measurableSet_eq_fun (measurable_past measurable_const
        (continuous_founding drawn u).stronglyMeasurable ([m], none)) measurable_const
    set x₀ : unitInterval := 0
    set state := model.founding (withFirst u (Function.update v m x₀)) with state_eq
    by_cases awaits : Awaits state ([m], none)
    · refine measure_mono_null (fun x zero => ?_) (length_null drawn awaits (fun _ => draws₀) x₀
        (measure_singleton (course state ([m], none))))
      change past draws₀ (model.founding (withFirst u (Function.update v m x))) _ = 0 at zero
      rw [founding_update u v m x₀ x, ← state_eq, past,
        ite_eq_left ((awaits_relength _).mpr awaits), course_relength] at zero
      exact (sub_eq_zero.mp zero).symm
    · refine measure_mono_null (fun x zero => ?_) measure_empty
      change past draws₀ (model.founding (withFirst u (Function.update v m x))) _ = 0 at zero
      rw [founding_update u v m x₀ x, ← state_eq, past,
        ite_eq_right (mt (awaits_relength _).mp awaits)] at zero
      norm_num at zero
  filter_upwards [ae_all_iff.mpr one] with v one draws name zero
  have awaits := awaits_of_past zero.ge
  obtain ⟨cell, found, -⟩ := awaits
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (mem_of_look found)
  exact one m zero

/-- **Almost all histories of founders whose lengths are drawn are clean if their deaths are**,
whatever other numbers `u` are drawn for the founders. -/
theorem ae_path (u : ℕ → ℕ → unitInterval) (T_pos : 0 < T) :
    ∀ᵐ v ∂Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval),
      ∀ outcome : Draws model.names.Chance → model.State,
        (∀ᵐ draws ∂Draws.law, model.coupled.Reaches draws (model.founding (withFirst u v)) T
          (outcome draws)) →
        ∀ᵐ draws ∂Draws.law, DiesCleanly T draws (model.founding (withFirst u v)) → ∃ N,
          Path draws T True (model.founding (withFirst u v)) N (outcome draws) := by
  obtain ⟨limits, inRange⟩ := exists_inRange_founding sound u
  filter_upwards [ae_not_goesWrong drawn sound covered u T_pos.le, ae_past_ne_zero drawn u]
    with v right off outcome reaches
  obtain ⟨simple, short, waits⟩ := isSimple_founding drawn sound (withFirst u v) (inRange v)
  filter_upwards [right, reaches, Draws.ae_isEndless] with draws right ⟨N, stretch, history, ends⟩
    endless deaths
  exact ⟨N, ends ▸ exists_path_of_not_goesWrong drawn sound covered endless.wait_pos simple short
    ⟨off draws, waits draws endless.wait_pos, fun name _ => deaths.starts name⟩ T_pos deaths
      (Path.of_isHistory sound covered (inRange v) history (clean := False) nofun) right⟩

end Redraw

end MicroSimulator.Model

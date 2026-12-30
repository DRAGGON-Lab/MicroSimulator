module

public import MicroSimulator.WellPosedness.Clean.Twins /- past, course, Awaits -/
public import MicroSimulator.WellPosedness.Continuity.NearPath /- tendsto_advance_inRange -/

/-!
# How far a cell has come is a smooth function of the time

Between events the length of a cell under its load changes at a rate without jumps, and so does how
long it has waited for a random event. Both are integrals of these rates, so they have them as
derivatives, `hasDerivAt_course`. How far a cell is past a level is continuous in the draws and the
state together, `continuous_past`.

An event that has come does not come again. The number that was drawn for it is spent, `IsSpent`:
the cell is gone, or has counted the event. It stays spent while time passes and through all later
events, `IsSpent.advance` and `IsSpent.leave`. And an event brings no other closer. What a cell is
past after it she was past before, by as much, unless she is a daughter who is born longer than
where she divides, `past_of_leave`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator

/-- **What is the integral of a continuous rate has that rate as its derivative.** -/
theorem Integrates.hasDerivAt {T t : ℝ} {f rate : ℝ → ℝ} (integrates : Integrates T f rate)
    (continuous : ContinuousOn rate (Icc 0 T)) (t_mem : t ∈ Ioo 0 T) :
    HasDerivAt f (rate t) t := by
  have near : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds t_mem.1 t_mem.2
  have integral := intervalIntegral.integral_hasDerivAt_right
    (integrates.integrable_of_mem ⟨t_mem.1.le, t_mem.2.le⟩)
    (continuous.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono
      (by rw [nhdsWithin_eq_nhds.mpr near]))
    (continuous.continuousAt near)
  refine (integral.const_add (f 0)).congr_of_eventuallyEq ?_
  filter_upwards [near] with s s_mem
  exact integrates.eq s s_mem

namespace Model

open Document

variable {model : Model} {limits : model.Limits} {draws : Draws model.names.Chance}
  {state : model.State}

/-! ### Between events -/

section Between

variable (sound : model.isSound) (covered : model.isCovered)
  (inRange : ∃ reach, InRange limits reach state) {t : ℝ} (t_nonneg : 0 ≤ t)
include sound covered inRange t_nonneg

/-- What is found after a time has the mark and the counts that it had. -/
theorem look_advance (name : Name) : (look state name = none ∧ look (advance state t) name = none) ∨
    ∃ cell cell', look state name = some cell ∧ look (advance state t) name = some cell' ∧
      cell'.mark = cell.mark ∧ cell'.chances = cell.chances := by
  obtain ⟨_, inRange⟩ := inRange
  by_cases here : name ∈ state.alive
  · have := advance_cell sound covered inRange t_nonneg ⟨name, here⟩
    exact .inr ⟨_, _, look_of_mem here, look_of_mem (state := advance state t) here, this.2.1,
      this.2.2⟩
  · exact .inl ⟨look_of_notMem here, look_of_notMem (state := advance state t) here⟩

/-- **The same events are awaited.** -/
theorem awaits_advance (key : Key model) : Awaits (advance state t) key ↔ Awaits state key := by
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key <;>
    rcases look_advance sound covered inRange t_nonneg name with
      ⟨found, found'⟩ | ⟨cell, cell', found, found', mark, chances⟩ <;>
    simp [Awaits, *]

/-- They come at the same levels. -/
theorem threshold_advance (key : Key model) :
    threshold draws (advance state t) key = threshold draws state key := by
  obtain ⟨name, _ | event⟩ := key
  · rcases look_advance sound covered inRange t_nonneg name with
      ⟨found, found'⟩ | ⟨cell, cell', found, found', mark, chances⟩ <;>
    simp [threshold, *]
  · rfl

/-- So a cell is past a level by how far she has come. -/
theorem past_advance {key : Key model} (awaits : Awaits state key) :
    past draws (advance state t) key =
      course (advance state t) key - threshold draws state key := by
  rw [past, ite_eq_left ((awaits_advance sound covered inRange t_nonneg key).mpr awaits),
    threshold_advance sound covered inRange t_nonneg]

end Between

/-- **How far a cell has come has a derivative** at each time after the start. -/
theorem hasDerivAt_course (sound : model.isSound) (covered : model.isCovered)
    (inRange : ∃ reach, InRange limits reach state) (key : Key model) {t : ℝ} (t_pos : 0 < t) :
    ∃ slope, HasDerivAt (fun s => course (advance state s) key) slope t := by
  obtain ⟨_, inRange⟩ := inRange
  have T_nonneg : 0 ≤ t + 1 := by linarith
  have solves := isSolution_solutionOf sound covered inRange T_nonneg
  have t_mem : t ∈ Ioo 0 (t + 1) := ⟨t_pos, by linarith⟩
  have near : ∀ᶠ s in 𝓝 t, s ∈ Icc 0 (t + 1) := Icc_mem_nhds t_mem.1 t_mem.2
  by_cases here : key.1 ∈ state.alive
  swap
  · refine ⟨0, (hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall fun s => ?_)⟩
    have gone : look (advance state s) key.1 = none :=
      look_of_notMem (state := advance state s) here
    obtain ⟨name, _ | ⟨sort, count⟩⟩ := key <;> simp only [course] <;> rw [gone] <;> rfl
  have found (s) : look (advance state s) key.1 = some ((advance state s).cell ⟨key.1, here⟩) :=
    look_of_mem (state := advance state s) here
  have cell_eq (s) (s_mem : s ∈ Icc 0 (t + 1)) :
      (advance state s).cell ⟨key.1, here⟩ = (solutionOf state (t + 1)).cell s ⟨key.1, here⟩ :=
    congrFun (advance_parts sound covered inRange solves s_mem).1 ⟨key.1, here⟩
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key
  · refine ⟨_, ((integrates_length T_nonneg solves ⟨name, here⟩).hasDerivAt
      (continuousOn_lengthening sound covered inRange T_nonneg solves ⟨name, here⟩)
        t_mem).congr_of_eventuallyEq (near.mono fun s s_mem => ?_)⟩
    simp only [course]
    rw [found s, cell_eq s s_mem]
    rfl
  · refine ⟨_, ((solves.waits ⟨name, here⟩ sort).hasDerivAt
      (continuousOn_hazard sound covered inRange T_nonneg solves ⟨name, here⟩ sort)
        t_mem).congr_of_eventuallyEq (near.mono fun s s_mem => ?_)⟩
    simp only [course]
    rw [found s, cell_eq s s_mem]
    rfl

section Near

variable {B : Type*} {l : Filter B} {f : B → model.names.Cell} {cell : model.names.Cell}
  (near : Tendsto f l (𝓝 cell))
include near

open Classical in
/-- How far a cell is past her length varies continuously with her. -/
private theorem tendsto_length : Tendsto (fun b =>
    if (model.strain (f b).mark.strain).divisionLength ≠ none then
      (f b).pressed.l - (f b).mark.divisionLength else -1) l
    (𝓝 (if (model.strain cell.mark.strain).divisionLength ≠ none then
      cell.pressed.l - cell.mark.divisionLength else -1)) := by
  have limit : Tendsto (fun b => if (model.strain cell.mark.strain).divisionLength ≠ none then
      (f b).pressed.l - (f b).mark.divisionLength else -1) l
      (𝓝 (if (model.strain cell.mark.strain).divisionLength ≠ none then
        cell.pressed.l - cell.mark.divisionLength else -1)) := by
    split_ifs
    exacts [near.cell_pressed_l.sub near.cell_mark.mark_divisionLength, tendsto_const_nhds]
  refine limit.congr' ?_
  filter_upwards [near.cell_mark.mark_strain] with b same
  rw [same]

/-- So does how far she is past a wait, which varies as it is drawn. -/
private theorem tendsto_wait {g : B → ℝ} {wait : ℝ} (drawn : Tendsto g l (𝓝 wait))
    (sort : model.names.Chance) (count : ℕ) : Tendsto (fun b =>
      if (f b).chances sort = count then (f b).waited sort - g b else -1) l
    (𝓝 (if cell.chances sort = count then cell.waited sort - wait else -1)) := by
  have limit : Tendsto (fun b => if cell.chances sort = count then
      (f b).waited sort - g b else -1) l
      (𝓝 (if cell.chances sort = count then cell.waited sort - wait else -1)) := by
    split_ifs
    exacts [(near.cell_waited sort).sub drawn, tendsto_const_nhds]
  refine limit.congr' ?_
  filter_upwards [near.cell_chances sort] with b same
  rw [same]

end Near

open Classical in
/-- How far a living cell is past her length. -/
private theorem past_length {name : Name} (here : name ∈ state.alive) :
    past draws state (name, none) =
      if (model.strain (state.cell ⟨name, here⟩).mark.strain).divisionLength ≠ none then
        (state.cell ⟨name, here⟩).pressed.l - (state.cell ⟨name, here⟩).mark.divisionLength
      else -1 := by
  simp [past, Awaits, course, threshold, look_of_mem here]

/-- How far she is past a wait. -/
theorem past_wait {name : Name} (here : name ∈ state.alive) (sort : model.names.Chance)
    (count : ℕ) : past draws state (name, some (sort, count)) =
      if (state.cell ⟨name, here⟩).chances sort = count then
        (state.cell ⟨name, here⟩).waited sort - (draws (name, some (sort, count))).1
      else -1 := by
  simp [past, Awaits, course, threshold, look_of_mem here]

/-- A cell that is not there is past nothing. -/
private theorem past_of_notMem {key : Key model} (gone : key.1 ∉ state.alive) :
    past draws state key = -1 := by
  refine ite_eq_right fun awaits => ?_
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key <;> obtain ⟨cell, found, -⟩ := awaits <;>
    exact gone (mem_of_look found)

/-- The cell found under a name comes near that of a state as its state does. -/
private theorem tendsto_found {name : Name} (here : name ∈ state.alive) :
    Tendsto (fun now : model.State => (look now name).getD (state.cell ⟨name, here⟩)) (𝓝 state)
      (𝓝 (state.cell ⟨name, here⟩)) := by
  rw [State.nhds_eq, tendsto_map'_iff]
  have cell : Tendsto (fun p : (state.alive → model.names.Cell) × ℝ ×
      (Fin model.names.signals → Lp ℝ 2 model.device.volume) => p.1 ⟨name, here⟩)
      (𝓝 (state.cell, state.t, state.c)) (𝓝 (state.cell ⟨name, here⟩)) :=
    ((continuous_apply _).comp continuous_fst).tendsto _
  refine cell.congr fun p => ?_
  have found : look (State.ofCells state.alive p) name = some (p.1 ⟨name, here⟩) :=
    look_of_mem (state := State.ofCells state.alive p) here
  exact (congrArg (Option.getD · (state.cell ⟨name, here⟩)) found).symm

/-- **How far a cell is past a level is continuous** in the draws and the state together. -/
theorem continuous_past (key : Key model) :
    Continuous fun p : Draws model.names.Chance × model.State => past p.1 p.2 key := by
  refine continuous_iff_continuousAt.mpr fun ⟨draws, state⟩ => ?_
  have states : Tendsto (fun p : Draws model.names.Chance × model.State => p.2)
      (𝓝 (draws, state)) (𝓝 state) := continuous_snd.tendsto _
  have alive := states.eventually (State.eventually_alive_eq state)
  change Tendsto _ _ (𝓝 (past draws state key))
  by_cases here : key.1 ∈ state.alive
  swap
  · rw [past_of_notMem here]
    exact tendsto_const_nhds.congr' (alive.mono fun p same => (past_of_notMem (same ▸ here)).symm)
  have cell := (tendsto_found here).comp states
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key <;> change name ∈ state.alive at here
  · rw [past_length here]
    refine (tendsto_length cell).congr' (alive.mono fun p same => ?_)
    beta_reduce
    rw [past_length (same ▸ here : name ∈ p.2.alive)]
    simp only [Function.comp, look_of_mem (same ▸ here : name ∈ p.2.alive), Option.getD_some]
  · rw [past_wait here]
    have wait : Tendsto (fun p : Draws model.names.Chance × model.State =>
        (p.1 (name, some (sort, count))).1) (𝓝 (draws, state))
        (𝓝 (draws (name, some (sort, count))).1) :=
      (((continuous_apply (name, some (sort, count))).comp continuous_fst).fst).tendsto _
    refine (tendsto_wait cell wait sort count).congr' (alive.mono fun p same => ?_)
    beta_reduce
    rw [past_wait (same ▸ here : name ∈ p.2.alive)]
    simp only [Function.comp, look_of_mem (same ▸ here : name ∈ p.2.alive), Option.getD_some]

/-- So it is along the time. -/
theorem continuousOn_past (sound : model.isSound) (covered : model.isCovered)
    (inRange : ∃ reach, InRange limits reach state) (key : Key model) :
    ContinuousOn (fun t => past draws (advance state t) key) (Ici 0) := by
  intro t t_nonneg
  have here : pure state ≤ 𝓝[statesInRange limits] state :=
    pure_le_nhdsWithin (show state ∈ statesInRange limits from inRange)
  have times : Tendsto (fun s => (state, s)) (𝓝[Ici 0] t)
      (𝓝[statesInRange limits] state ×ˢ 𝓝[Ici 0] t) :=
    (tendsto_const_pure.mono_right here).prodMk tendsto_id
  have near := (tendsto_advance_inRange sound covered inRange t_nonneg).mono_right
    nhdsWithin_le_nhds
  have states := near.comp times
  have fixed : Tendsto (fun _ : ℝ => draws) (𝓝[Ici 0] t) (𝓝 draws) := tendsto_const_nhds
  have both := fixed.prodMk_nhds states
  have along := ((continuous_past key).tendsto (draws, advance state t)).comp both
  exact along

/-! ### After an event -/

/-- How far a cell is past a level depends on her alone. -/
theorem past_congr {state' : model.State} {key : Key model}
    (same : look state key.1 = look state' key.1) :
    past draws state key = past draws state' key := by
  have parts : (Awaits state key ↔ Awaits state' key) ∧ course state key = course state' key ∧
      threshold draws state key = threshold draws state' key := by
    obtain ⟨name, _ | ⟨sort, count⟩⟩ := key <;> simp [Awaits, course, threshold, same]
  unfold past
  rw [parts.2.1, parts.2.2]
  by_cases awaits : Awaits state key
  · rw [ite_eq_left awaits, ite_eq_left (parts.1.mp awaits)]
  · rw [ite_eq_right awaits, ite_eq_right (mt parts.1.mpr awaits)]

/-- **What was drawn for an event is spent** once that event is over: the cell and all from whom she
descends are gone, or she has had more events of the sort. -/
def IsSpent (state : model.State) (key : Key model) : Prop :=
  (∀ i ∈ state.alive, ¬ i <+: key.1) ∨ ∃ sort count, key.2 = some (sort, count) ∧
    ∃ cell ∈ look state key.1, count < cell.chances sort

/-- It is not awaited any more. -/
theorem IsSpent.not_awaits {key : Key model} (spent : IsSpent state key) : ¬ Awaits state key := by
  obtain ⟨name, event⟩ := key
  intro awaits
  rcases spent with gone | ⟨sort, count, rfl, cell, found, more⟩
  · obtain _ | ⟨sort, count⟩ := event <;> obtain ⟨cell, found, -⟩ := awaits <;>
      exact gone name (mem_of_look found) List.prefix_rfl
  · obtain ⟨cell', found', rfl⟩ := awaits
    obtain rfl := Option.some.inj (found.symm.trans found')
    exact lt_irrefl _ more

/-- It stays spent while time passes. -/
theorem IsSpent.advance (sound : model.isSound) (covered : model.isCovered)
    (inRange : ∃ reach, InRange limits reach state) {t : ℝ} (t_nonneg : 0 ≤ t) {key : Key model}
    (spent : IsSpent state key) : IsSpent (Model.advance state t) key := by
  rcases spent with gone | ⟨sort, count, eq, cell, found, more⟩
  · exact .inl gone
  · rcases look_advance sound covered inRange t_nonneg key.1 with
      ⟨none, -⟩ | ⟨cell', next, found', next_found, -, chances⟩
    · exact absurd (found.symm.trans none) (by simp)
    · obtain rfl := Option.some.inj (found.symm.trans found')
      exact .inr ⟨sort, count, eq, next, next_found, by rwa [chances]⟩

section Leave

variable (drawn : model.drawsLengths) (simple : IsSimple limits state) {name : Name}
  (due : IsDueTo draws state name)

/-- The counts of a cell after a random event. -/
theorem chances_struckOf (i : state.alive) (sort other : model.names.Chance) :
    (struckOf draws state i sort).chances other =
      if other = sort then (state.cell i).chances sort + 1 else (state.cell i).chances other := by
  have struck := (model.isStruck_struck (state.cell i) sort
    (draws.ofChance i (state.cell i) sort)).chances_eq
  unfold struckOf
  rw [struck]
  exact Function.update_apply _ _ _ _

include drawn simple due

/-- **It stays spent through all events.** -/
theorem IsSpent.leave {key : Key model} (spent : IsSpent state key) :
    IsSpent (Model.leave draws state name) key := by
  classical
  rcases look_leave_cases drawn simple due with
    ⟨-, found⟩ | ⟨-, room, -, found⟩ | ⟨-, -, sort, -, -, found⟩
  · rcases spent with gone | ⟨sort, count, eq, cell, here, more⟩
    · refine .inl fun i alive before => ?_
      have here := (look_of_mem alive).symm.trans (found i)
      split_ifs at here
      exact gone i (mem_of_look here.symm) before
    by_cases own : key.1 = name
    · refine .inl fun i alive before => ?_
      have here := (look_of_mem alive).symm.trans (found i)
      split_ifs at here with other
      exact other (simple.apart i (mem_of_look here.symm) name due.mem (own ▸ before))
    · exact .inr ⟨sort, count, eq, cell, (found key.1).trans ((ite_eq_right own).trans here), more⟩
  · have old (gone : ∀ i ∈ state.alive, ¬ i <+: key.1) :
        ∀ i ∈ (Model.leave draws state name).alive, ¬ i <+: key.1 := by
      intro i alive before
      have here := (look_of_mem alive).symm.trans (found i)
      split_ifs at here with first second own
      · exact gone name due.mem ((first ▸ List.prefix_append name _ : name <+: i).trans before)
      · exact gone name due.mem ((second ▸ List.prefix_append name _ : name <+: i).trans before)
      · exact gone i (mem_of_look here.symm) before
    rcases spent with gone | ⟨sort, count, eq, cell, here, more⟩
    · exact .inl (old gone)
    by_cases own : key.1 = name
    · -- the cell has divided
      refine .inl fun i alive before => ?_
      have here := (look_of_mem alive).symm.trans (found i)
      rw [own] at before
      split_ifs at here with first second other
      · have := before.length_le
        simp [first, Name.daughter] at this
      · have := before.length_le
        simp [second, Name.daughter] at this
      · exact other (simple.apart i (mem_of_look here.symm) name due.mem before)
    · refine .inr ⟨sort, count, eq, cell, ?_, more⟩
      have fresh := simple.inRange.choose_spec.orderly.isFresh ⟨name, due.mem⟩
      have mem := mem_of_look here
      have other (second) : key.1 ≠ Name.daughter name second := fun same =>
        fresh second (same ▸ mem)
      rw [found, ite_eq_right (other false), ite_eq_right (other true), ite_eq_right own]
      exact here
  · rcases spent with gone | ⟨sort', count, eq, cell, here, more⟩
    · refine .inl fun i alive => ?_
      have here := (look_of_mem alive).symm.trans (found i)
      split_ifs at here with own
      exacts [gone i (own ▸ due.mem), gone i (mem_of_look here.symm)]
    by_cases own : key.1 = name
    · refine .inr ⟨sort', count, eq, _, (found key.1).trans (ite_eq_left own), ?_⟩
      have same : cell = state.cell ⟨name, due.mem⟩ :=
        Option.some.inj (here.symm.trans (own ▸ look_of_mem due.mem))
      rw [chances_struckOf]
      subst same
      split_ifs with sorts
      exacts [sorts ▸ more.trans (Nat.lt_succ_self _), more]
    · exact .inr ⟨sort', count, eq, cell, (found key.1).trans ((ite_eq_right own).trans here), more⟩

/-- **A cell that is as long as where she divides has spent her length**, whether she divides or
dies. -/
theorem isSpent_of_divides (reached : 0 ≤ past draws state (name, none)) :
    IsSpent (Model.leave draws state name) (name, none) := by
  classical
  rw [past_division drawn simple] at reached
  rcases look_leave_cases drawn simple due with ⟨-, found⟩ | ⟨-, room, -, found⟩ | ⟨-, before, -⟩
  · refine .inl fun i alive (before : i <+: name) => ?_
    have here := (look_of_mem alive).symm.trans (found i)
    split_ifs at here with other
    exact other (simple.apart i (mem_of_look here.symm) name due.mem before)
  swap
  · exact absurd reached (not_le.mpr before)
  refine .inl fun i alive (before : i <+: name) => ?_
  have here := (look_of_mem alive).symm.trans (found i)
  split_ifs at here with first second other
  · have := before.length_le
    simp [first, Name.daughter] at this
  · have := before.length_le
    simp [second, Name.daughter] at this
  · exact other (simple.apart i (mem_of_look here.symm) name due.mem before)

/-- **The event that comes is spent then**, where it is the only one and no death. -/
theorem isSpent_leave (lives : marginOf state name .death < 0) {key : Key model}
    (only : ∀ other, 0 ≤ past draws state other → other = key) :
    IsSpent (Model.leave draws state name) key := by
  classical
  rcases look_leave_cases drawn simple due with
    ⟨dies, -⟩ | ⟨-, room, reached, found⟩ | ⟨-, -, sort, -, reached, found⟩
  · exact absurd dies (not_le.mpr lives)
  · have reached := reached.trans_eq (past_division (draws := draws) drawn simple name).symm
    exact only _ reached ▸ isSpent_of_divides drawn simple due reached
  · obtain rfl := only (name, some (sort, (state.cell ⟨name, due.mem⟩).chances sort))
      (reached.trans_eq (past_chance ⟨name, due.mem⟩ sort).symm)
    refine .inr ⟨sort, _, rfl, _, (found name).trans (ite_eq_left rfl), ?_⟩
    rw [chances_struckOf, ite_eq_left rfl]
    exact Nat.lt_succ_self _

/-- **An event brings no level closer**: what a cell is past after it she was past before, by as
much. A daughter may be past the length at which she divides when she is born. She is not due to die
then. -/
theorem past_of_leave (wait_pos : ∀ event, 0 < (draws event).1)
    (short : HasShortDaughters state) {key : Key model}
    (after : 0 ≤ past draws (Model.leave draws state name) key) :
    past draws (Model.leave draws state name) key = past draws state key ∨
      (0 ≤ past draws state (name, none) ∧ key.2 = none ∧
        marginOf (Model.leave draws state name) key.1 .death < 0 ∧ ∃ second,
          past draws (Model.leave draws state name) key =
            (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughterLength
              (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) second -
            (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).nextDivision
              (drawFor (draws.ofDivision name) second 3)
              ((model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughterLength
                (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) second)) := by
  classical
  obtain ⟨other, event⟩ := key
  have congr (same : look (Model.leave draws state name) other = look state other) :
      past draws (Model.leave draws state name) (other, event) = past draws state (other, event) :=
    past_congr same
  have awaits := awaits_of_past after
  have value : past draws (Model.leave draws state name) (other, event) = _ := ite_eq_left awaits
  rw [value] at after
  rcases look_leave_cases drawn simple due with
    ⟨-, found⟩ | ⟨-, room, reached, found⟩ | ⟨-, -, sort, -, -, found⟩
  · have here := found other
    split_ifs at here
    · obtain _ | ⟨sort, count⟩ := event <;> simp [Awaits, here] at awaits
    · exact .inl (congr here)
  · have divides : ∃ length, (model.strain
        (state.cell ⟨name, due.mem⟩).mark.strain).divisionLength = some length := by
      refine Option.ne_none_iff_exists'.mp fun none => ?_
      rw [marginOf_divisionLength_none ⟨name, due.mem⟩ none] at reached
      linarith
    obtain ⟨length, divides⟩ := divides
    have daughter (second : Bool) (born : look (Model.leave draws state name) other = some
        ((model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughter
          (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) name room second)) :
        event = none ∧ marginOf (Model.leave draws state name) other .death < 0 ∧
          past draws (Model.leave draws state name) (other, event) =
            (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughterLength
              (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) second -
            (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).nextDivision
              (drawFor (draws.ofDivision name) second 3)
              ((model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughterLength
                (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) second) := by
      obtain _ | ⟨sort, count⟩ := event
      · have shorter := (daughter_short drawn simple ⟨name, due.mem⟩ divides
          (draws.ofDivision name) room second).1
        have length := (simple.inRange.choose_spec.orderly.pressed ⟨name, due.mem⟩)
        have long := (pressed_daughter (model.strain
          (state.cell ⟨name, due.mem⟩).mark.strain) (draws.ofDivision name) second (name := name)
            (room := room) length).1
        have D_eq := (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).divisionLength_daughter
          (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) name room second
        have here := mem_of_look born
        have cell_eq := Option.some.inj ((look_of_mem here).symm.trans born)
        simp only [course, threshold, born, Option.elim_some] at after
        have dies : (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).death = none := by
          by_contra some
          refine absurd (shorter ?_) (not_lt.mpr (sub_nonneg.mp after))
          by_cases adds : (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).addsLength
          · exact .inr adds
          · refine .inl ⟨short, ?_⟩
            simpa [Strain.mayBeLong, adds, Option.isSome_iff_ne_none] using some
        refine ⟨rfl, marginOf_death_of_none ⟨other, here⟩ ?_, value.trans ?_⟩
        · rw [cell_eq]
          exact dies
        · simp only [course, threshold, born, Option.elim_some]
          exact congrArg₂ (· - ·) long D_eq
      · have wait := wait_pos (other, some (sort, count))
        simp only [course, threshold, born, Option.elim_some] at after
        have zero : ((model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughter
          (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) name room second).waited sort = 0 :=
            rfl
        linarith
    have reached := reached.trans_eq (past_division (draws := draws) drawn simple name).symm
    have here := found other
    split_ifs at here with first second own
    · obtain ⟨no, lives, eq⟩ := daughter false here
      exact .inr ⟨reached, no, lives, false, eq⟩
    · obtain ⟨no, lives, eq⟩ := daughter true here
      exact .inr ⟨reached, no, lives, true, eq⟩
    · obtain _ | ⟨sort, count⟩ := event <;> simp [Awaits, here] at awaits
    · exact .inl (congr here)
  · have here := found other
    split_ifs at here with own
    swap
    · exact .inl (congr here)
    subst own
    left
    have old := look_of_mem due.mem
    obtain _ | ⟨sort', count⟩ := event
    · refine (value.trans ?_).trans (ite_eq_left ?_).symm
      · simp only [course, threshold, here, old, Option.elim_some]
        refine congrArg₂ (· - ·) ?_ (congrArg (·.divisionLength) (model.mark_struck _ sort _))
        cases sort <;> rfl
      · obtain ⟨cell, eq, divides⟩ := awaits
        obtain rfl := Option.some.inj (here.symm.trans eq)
        refine ⟨_, old, ?_⟩
        have strain := congrArg (·.strain) (model.mark_struck (state.cell ⟨other, due.mem⟩) sort
          (draws.ofChance other (state.cell ⟨other, due.mem⟩) sort))
        have fact := (drawsLengths_facts drawn).2 (state.cell ⟨other, due.mem⟩).mark.strain
        have stays : (model.markAfter (state.cell ⟨other, due.mem⟩).mark
            (state.cell ⟨other, due.mem⟩).pressed.place sort).strain =
              (state.cell ⟨other, due.mem⟩).mark.strain := by
          cases sort with
          | meet target => simp [markAfter, strainAfter, Strain.mayMeet, fact.transitions]
          | _ => rfl
        exact fun none => divides ((congrArg (fun s => (model.strain s).divisionLength)
          (strain.trans stays)).trans none)
    · obtain ⟨cell, eq, chances⟩ := awaits
      obtain rfl := Option.some.inj (here.symm.trans eq)
      have wait := wait_pos (other, some (sort', count))
      have waited := (model.isStruck_struck (state.cell ⟨other, due.mem⟩) sort
        (draws.ofChance other (state.cell ⟨other, due.mem⟩) sort)).waited_eq
      simp only [course, threshold, here, Option.elim_some, struckOf] at after
      rw [waited] at after
      change 0 ≤ Function.update (state.cell ⟨other, due.mem⟩).waited sort 0 sort' - _ at after
      rw [chances_struckOf] at chances
      by_cases sorts : sort' = sort
      · subst sorts
        rw [Function.update_self] at after
        linarith
      · rw [Function.update_of_ne sorts] at after
        rw [ite_eq_right sorts] at chances
        refine (value.trans ?_).trans (ite_eq_left ⟨_, old, chances⟩).symm
        simp only [course, threshold, here, old, Option.elim_some, struckOf]
        rw [waited]
        exact congrArg (· - _) (Function.update_of_ne sorts _ _)

end Leave

end Model

end MicroSimulator

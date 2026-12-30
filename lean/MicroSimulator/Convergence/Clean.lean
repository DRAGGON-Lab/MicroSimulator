module

public import MicroSimulator.Convergence.GridMethod /- everyValidModelIsComputedOnGrids -/
public import MicroSimulator.Convergence.Method /- everyLoneModelIsComputed -/
public import MicroSimulator.Convergence.Theorem /- IsCleanTo, of_strain -/
public import MicroSimulator.WellPosedness.Continuity.OnlyDivides /- crossesCleanly_of_length_pos -/

/-!
# Almost all histories of growing cells are clean

The theorems on convergence ask that almost all histories of a document be clean up to the time at
which a run ends. This module proves it of the documents whose cells only grow and divide,
`Model.onlyDivides`. Their cells cross the length at which they divide while they get longer, and no
two of them disturb each other. So a history of such a document can fail to be clean in one way
alone, which is that a cell divides at the very moment at which the history ends. A run that is a
little slow would then end with one cell fewer.

This cannot be excluded for every end. If the founders divide at a stated length and grow at a
constant rate, they divide at one moment for all draws. But it happens at few moments. Let `N(T)` be
the number of cells at the time `T`. Every event adds one cell, and a history up to `T` is also one
up to each earlier time, of no more events, `exists_isHistory_earlier`. So `N` never falls as `T`
grows. If a cell divides just at `T`, then `N` is `k` at `T` for some `k` and less than `k` at every
earlier time. For given draws and a given `k` there is only one such `T`. The events that `N` comes
to `k` just at `T`, one for each `T`, are therefore disjoint. Their probabilities add up to at most
one, so only countably many of them are positive. The numbers `k` are countable too. So for all `T`
but countably many, almost all histories up to `T` are clean, `Model.exists_countable_isCleanTo`.

With this the convergence of the method needs no word about histories, `growingCellsAreComputed`.
The document `Accepted.steady` is one of these, `steadyIsComputed`. The condition is a narrow one.
Mechanics is off, since cells that push on each other can stop growing just as they come to the
length at which they divide. And growth has to stay above a positive number, which a rate in
proportion to a nutrient does not.
-/

@[expose] public section

open MeasureTheory Set Topology

namespace MicroSimulator

namespace Model

open Document

variable {model : Model} {start : model.State} {draws : Draws model.names.Chance} {T T' : ℝ}
  {N : ℕ} {stretch : ℕ → model.Stretch}

/-- **A history is one up to every earlier time**, of at most as many events, and of fewer if the
last event falls at its end. -/
theorem exists_isHistory_earlier (history : model.coupled.IsHistory draws start T N stretch)
    (later : start.t ≤ T') (before : T' < T) : ∃ n ≤ N, (0 < N → (stretch N).length = 0 → n < N) ∧
      ∃ stretch', model.coupled.IsHistory draws start T' n stretch' := by
  classical
  have stop_t (j : ℕ) : (stretch j).stop.t = (stretch j).start.t + (stretch j).length := rfl
  have ends : (stretch N).start.t + (stretch N).length = T := history.ends
  have some : ∃ n, n ≤ N ∧ T' < (stretch n).start.t + (stretch n).length :=
    ⟨N, le_rfl, before.trans_eq ends.symm⟩
  obtain ⟨n, ⟨n_le, within⟩, least⟩ : ∃ n, (n ≤ N ∧
      T' < (stretch n).start.t + (stretch n).length) ∧
        ∀ m < n, ¬ (m ≤ N ∧ T' < (stretch m).start.t + (stretch m).length) :=
    ⟨Nat.find some, Nat.find_spec some, fun _ => Nat.find_min some⟩
  have begun : (stretch n).start.t ≤ T' := by
    cases n with
    | zero => rwa [history.starts]
    | succ m =>
      obtain ⟨i, -, eq⟩ := history.jumps m (by omega)
      have clock : (stretch (m + 1)).start.t = (stretch m).start.t + (stretch m).length := by
        rw [eq]
        exact after_t _ _ _
      rw [clock]
      by_contra! more
      exact least m (Nat.lt_succ_self m) ⟨by omega, more⟩
  refine ⟨n, n_le, fun _ none => lt_of_le_of_ne n_le fun same => ?_, ?_⟩
  · subst same
    linarith
  let cut : model.Stretch := { stretch n with length := T' - (stretch n).start.t }
  have earlier {j : ℕ} (lt : j < n) : Function.update stretch n cut j = stretch j :=
    Function.update_of_ne lt.ne _ _
  have last : Function.update stretch n cut n = cut := Function.update_self _ _ _
  have length_mem : cut.length ∈ Ico 0 (stretch n).length :=
    ⟨sub_nonneg.mpr begun, by change T' - _ < _; linarith⟩
  have starts_eq (j : ℕ) (j_le : j ≤ n) :
      (Function.update stretch n cut j).start = (stretch j).start := by
    rcases j_le.eq_or_lt with rfl | lt
    exacts [by rw [last], by rw [earlier lt]]
  refine ⟨Function.update stretch n cut, {
    starts := (starts_eq 0 (Nat.zero_le n)).trans history.starts
    length_nonneg := fun j j_le => ?_
    solves := fun j j_le => ?_
    jumps := fun j j_lt => ?_
    quiet := fun j j_le => ?_
    ends := ?_
    settled := ?_ }⟩
  · rcases j_le.eq_or_lt with rfl | lt
    exacts [by rw [last]; exact length_mem.1,
      by rw [earlier lt]; exact history.length_nonneg j (by omega)]
  · rcases j_le.eq_or_lt with rfl | lt
    · rw [last]
      exact (history.solves j n_le).mono ⟨length_mem.1, length_mem.2.le⟩
    · rw [earlier lt]
      exact history.solves j (by omega)
  · rw [earlier j_lt, starts_eq (j + 1) j_lt]
    exact history.jumps j (by omega)
  · rcases j_le.eq_or_lt with rfl | lt
    · rw [last]
      exact fun t t_mem => history.quiet j n_le t ⟨t_mem.1, t_mem.2.trans length_mem.2⟩
    · rw [earlier lt]
      exact history.quiet j (by omega)
  · rw [last]
    change (stretch n).start.t + (T' - (stretch n).start.t) = T'
    ring
  · rw [last]
    exact history.quiet n n_le _ length_mem

/-- How many cells there are is a measurable function of the state. -/
theorem measurable_card : Measurable fun state : model.State => state.alive.card := by
  refine (IsLocallyConstant.continuous ?_).measurable
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun state =>
    (State.eventually_alive_eq state).mono fun _ same => congrArg Finset.card same

section Sound

variable (sound : model.isSound) (covered : model.isCovered) (plain : model.onlyDivides)
include sound covered plain

/-- **Almost all histories of growing cells are clean**, for every time at which they may end but
countably many. -/
theorem exists_countable_isCleanTo (allowed : start ∈ model.starts)
    (unlinked : ∀ i up, (start.cell i).mark.links up = 0) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ T ≥ start.t, T ∉ S →
      ∀ outcome : Draws model.names.Chance → model.State,
        (∀ᵐ draws ∂Draws.law, model.coupled.Reaches draws start T (outcome draws)) →
          model.IsCleanTo start T outcome := by
  obtain ⟨limits, inRange⟩ := IsStart.exists_inRange sound allowed
  have simple : IsPlain start := ⟨unlinked, allowed.waited_eq⟩
  have probability : IsProbabilityMeasure (Draws.law (η := model.names.Chance)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => Draws.lawOfOne))
  let count (T : ℝ) (draws : Draws model.names.Chance) : ℕ := (outcome T draws start).alive.card
  have good : ∀ᵐ draws ∂Draws.law (η := model.names.Chance), (∀ event, 0 < (draws event).1) ∧
      ∀ T ≥ start.t, ∃ N stretch, model.coupled.IsHistory draws start T N stretch := by
    filter_upwards [Draws.ae_isEndless, existsUnique_reaches sound covered start allowed]
      with draws endless one
    refine ⟨endless.wait_pos, fun T later => ?_⟩
    obtain ⟨_, N, stretch, history, -⟩ := (one T later).exists
    exact ⟨N, stretch, history⟩
  -- the cells count the events
  have count_eq {draws : Draws model.names.Chance} (wait_pos : ∀ event, 0 < (draws event).1)
      {T : ℝ} {N : ℕ} {stretch : ℕ → model.Stretch}
      (history : model.coupled.IsHistory draws start T N stretch) :
      count T draws = start.alive.card + N := by
    have ends := outcome_eq sound covered inRange
      (Path.of_isHistory sound covered inRange history (clean := False) nofun)
    change (outcome T draws start).alive.card = _
    rw [ends]
    exact (isPlain_stretch plain wait_pos simple inRange history N le_rfl).2.2
  have fewer {draws : Draws model.names.Chance} (wait_pos : ∀ event, 0 < (draws event).1)
      {T T' : ℝ} (later : start.t ≤ T') (before : T' < T) {N : ℕ} {stretch : ℕ → model.Stretch}
      (history : model.coupled.IsHistory draws start T N stretch) :
      count T' draws ≤ count T draws ∧
        (0 < N → (stretch N).length = 0 → count T' draws < count T draws) := by
    obtain ⟨n, n_le, n_lt, _, history'⟩ := exists_isHistory_earlier history later before
    rw [count_eq wait_pos history, count_eq wait_pos history']
    exact ⟨by omega, fun some none => by have := n_lt some none; omega⟩
  -- an event that falls at the time `T` and leaves `k` cells
  let falls (k : ℕ) (T : Ici start.t) : Set (Draws model.names.Chance) :=
    {draws | count T draws = k ∧
      ∀ m : ℕ, start.t ≤ T - 1 / ((m : ℝ) + 1) → count (T - 1 / ((m : ℝ) + 1)) draws < k}
  have measurable {T : ℝ} (later : start.t ≤ T) : Measurable (count T) :=
    measurable_card.comp (stronglyMeasurable_outcome sound covered inRange later).measurable
  have measurable_falls (k) (T) : MeasurableSet (falls k T) := by
    refine (measurable T.2 (measurableSet_singleton k)).inter ?_
    refine (MeasurableSet.iInter fun m => ?_).congr (ofPred_forall _).symm
    by_cases later : start.t ≤ T - 1 / ((m : ℝ) + 1)
    · simp only [later, true_imp_iff]
      exact measurable later (measurableSet_Iio (a := k))
    · simp only [later, false_imp_iff, ofPred_true, MeasurableSet.univ]
  have disjoint (k) : Pairwise (Function.onFun (AEDisjoint Draws.law) (falls k)) := by
    have ordered {T T' : Ici start.t} (lt : T < T') :
        AEDisjoint Draws.law (falls k T) (falls k T') := by
      refine measure_mono_null (fun draws both => ?_) (ae_iff.mp good)
      rintro ⟨wait_pos, all⟩
      obtain ⟨m, m_lt⟩ := exists_nat_one_div_lt (sub_pos.mpr (Subtype.coe_lt_coe.mpr lt))
      have after : (T : ℝ) < T' - 1 / ((m : ℝ) + 1) := by linarith
      have T_ge : start.t ≤ T := T.2
      have less := both.2.2 m (T_ge.trans after.le)
      obtain ⟨N, stretch, history⟩ := all _ (T_ge.trans after.le)
      have := (fewer wait_pos T_ge after history).1
      rw [both.1.1] at this
      omega
    intro T T' different
    rcases different.lt_or_gt with lt | gt
    exacts [ordered lt, (ordered gt).symm]
  refine ⟨⋃ k, Subtype.val '' {T | 0 < Draws.law (falls k T)}, countable_iUnion fun k =>
    (Measure.countable_meas_pos_of_disjoint_iUnion₀
      (fun T => (measurable_falls k T).nullMeasurableSet) (disjoint k)).image _, ?_⟩
  intro T later rare outcome reaches
  have never : ∀ᵐ draws ∂Draws.law, ∀ k, draws ∉ falls k ⟨T, later⟩ := by
    refine ae_all_iff.mpr fun k => measure_eq_zero_iff_ae_notMem.mp ?_
    by_contra some
    exact rare (mem_iUnion.mpr ⟨k, ⟨T, later⟩, pos_iff_ne_zero.mpr some, rfl⟩)
  filter_upwards [good, never, reaches] with draws ⟨wait_pos, all⟩ never ⟨N, stretch, history, ends⟩
  refine ⟨N, stretch, history, crossesCleanly_of_length_pos plain sound covered wait_pos simple
    inRange history fun some => ?_, ends⟩
  refine (history.length_nonneg N le_rfl).lt_of_ne fun none => never _ ⟨rfl, fun m later' => ?_⟩
  exact (fewer wait_pos later' (sub_lt_self _ (by positivity)) history).2 some none.symm

end Sound

/-- **What approaches the clean histories of all sound documents approaches those of a valid one
whose cells only grow and divide**, for every end but countably many and any cap that is large
enough. No history has to be known to be clean. -/
theorem exists_countable_of_validates
    {Approach : (model : Model) → model.State → ℝ →
      (Draws model.names.Chance → model.State) → Prop}
    (approach : ∀ model : Model, model.isSound → model.isCovered →
      ∀ {start : model.State}, start ∈ model.starts → ∀ {T : ℝ}
        {outcome : Draws model.names.Chance → model.State}, model.IsCleanTo start T outcome →
          Approach model start T outcome)
    (valid : model.validates) (plain : model.resolved.bounded.onlyDivides)
    {start : model.resolved.State} (allowed : start ∈ model.resolved.starts)
    (unlinked : ∀ i up, (start.cell i).mark.links up = 0) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ T ≥ start.t, T ∉ S →
      ∀ outcome : Draws model.resolved.names.Chance → model.resolved.State,
        (∀ᵐ draws ∂Draws.law, model.resolved.coupled.Reaches draws start T (outcome draws)) →
          ∃ cap₀, ∀ cap ≥ cap₀, Approach (model.resolved.within cap) start T outcome := by
  obtain ⟨sound, covered⟩ := isSound_of_validates valid
  generalize model.resolved = model at *
  cases divides : model.dividesInTime with
  | false =>
    rw [bounded, within_eq_self _ divides] at sound plain
    obtain ⟨S, countable, clean⟩ :=
      exists_countable_isCleanTo sound covered plain allowed unlinked
    exact ⟨S, countable, fun T later rare outcome reaches => ⟨0, fun cap _ =>
      of_strain (Approach := Approach) (by simp [Model.within, divides])
        (approach _ sound covered allowed (clean T later rare outcome reaches))⟩⟩
  | true =>
    have plain (cap) : (model.capped cap).onlyDivides := by
      rw [← within_eq_capped cap divides, onlyDivides_within]
      exact plain
    have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
    rw [bounded, within_eq_capped _ divides] at sound
    have sound (cap) : (model.capped cap).isSound := (isSound_capped cap 0).trans sound
    have allowed (cap) : start ∈ (model.capped cap).starts := (starts_capped cap).symm ▸ allowed
    have shares := exists_share_le (sound 0)
    obtain ⟨Λ₀, ceilings⟩ := exists_isCeiling divides shares
    obtain ⟨Λ, short, ceiling, -, cap₀, le⟩ := exists_isShort ceilings start
    choose S countable clean using fun cap => exists_countable_isCleanTo (sound cap)
      ((isCovered_capped cap).trans covered) (plain cap) (allowed cap) unlinked
    refine ⟨⋃ cap, S cap, countable_iUnion countable, fun T later rare outcome reaches =>
      ⟨cap₀, fun cap cap_ge => ?_⟩⟩
    have le : Λ + 1 ≤ cap := le.trans (by exact_mod_cast cap_ge)
    refine of_strain (Approach := Approach) (strain := (model.capped cap).strain)
      (by simp only [Model.within, divides]; rfl) (approach (model.capped cap) (sound cap)
        ((isCovered_capped cap).trans covered) (allowed cap) ?_)
    refine clean cap T later (fun mem => rare (mem_iUnion.mpr ⟨cap, mem⟩)) outcome ?_
    exact reaches.mono fun draws reaches =>
      (reaches_capped divides ceiling (by linarith) short).mpr reaches

/-- The founders of a document have no links. -/
theorem unlinked_founding (u : ℕ → ℕ → unitInterval) (i : (model.founding u).alive) (up : Bool) :
    ((model.founding u).cell i).mark.links up = 0 :=
  rfl

end Model

/-- **The method computes every valid model whose cells only grow and divide.** For every end but
countably many, and every cap that is large enough, all runs approach the state that the model
reaches, and so do the states in which the method ends, with no signals or on grids. That almost all
histories are clean is proved here and not assumed. -/
theorem growingCellsAreComputed (model : Model) (valid : model.validates)
    (plain : model.resolved.bounded.onlyDivides) :
    ∀ start ∈ model.resolved.starts, (∀ i up, (start.cell i).mark.links up = 0) →
      ∃ S : Set ℝ, S.Countable ∧ ∀ T ≥ start.t, T ∉ S →
        ∀ outcome : Draws model.resolved.names.Chance → model.resolved.State,
          (∀ᵐ draws ∂Draws.law, model.resolved.coupled.Reaches draws start T (outcome draws)) →
            ∃ cap₀, ∀ cap ≥ cap₀, (model.resolved.within cap).RunsApproach start T outcome ∧
              (model.resolved.isLone → (model.resolved.within cap).StepsApproach start T outcome) ∧
              (¬ model.resolved.isLone →
                (model.resolved.within cap).GridStepsApproach start T outcome) :=
  fun _ allowed unlinked => Model.exists_countable_of_validates
    (Approach := fun model start T outcome => model.RunsApproach start T outcome ∧
      (model.isLone → model.StepsApproach start T outcome) ∧
      (¬ model.isLone → model.GridStepsApproach start T outcome))
    (fun _ sound covered _ allowed _ _ clean =>
      ⟨Model.runsApproach_of_isSound sound covered allowed clean,
        fun lone => Model.stepsApproach_of_isSound sound covered lone allowed clean,
        fun crowd => Model.gridStepsApproach_of_isSound sound covered crowd allowed clean⟩)
    valid plain allowed unlinked

/-- **The method on grids computes the colony of `steady`** from its founders, whose cells take up a
nutrient and count each other by a signal. Only countably many ends are left out. -/
theorem steadyIsComputed (u : ℕ → ℕ → unitInterval) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ T ≥ 0, T ∉ S →
      ∀ outcome : Draws Accepted.steady.resolved.names.Chance → Accepted.steady.resolved.State,
        (∀ᵐ draws ∂Draws.law, Accepted.steady.resolved.coupled.Reaches draws
          (Accepted.steady.resolved.founding u) T (outcome draws)) →
            ∃ cap₀, ∀ cap ≥ cap₀, (Accepted.steady.resolved.within cap).GridStepsApproach
              (Accepted.steady.resolved.founding u) T outcome := by
  have valid := Accepted.validates_steady
  have plain : Accepted.steady.resolved.bounded.onlyDivides := by decide +kernel
  have crowd : ¬ Accepted.steady.resolved.isLone := by decide +kernel
  have allowed : Accepted.steady.resolved.founding u ∈ Accepted.steady.resolved.starts := by
    have divides : Accepted.steady.resolved.dividesInTime = true := by decide +kernel
    have sound := (Model.isSound_of_validates valid).1
    rw [Model.bounded, Model.within_eq_capped _ divides] at sound
    exact Model.starts_capped (model := Accepted.steady.resolved) 0 ▸
      Model.isStart_founding sound u
  obtain ⟨S, countable, approach⟩ := growingCellsAreComputed _ valid plain _ allowed
    (Model.unlinked_founding u)
  refine ⟨S, countable, fun T later rare outcome reaches => ?_⟩
  obtain ⟨cap₀, near⟩ := approach T later rare outcome reaches
  exact ⟨cap₀, fun cap cap_ge => (near cap cap_ge).2.2 crowd⟩

end MicroSimulator

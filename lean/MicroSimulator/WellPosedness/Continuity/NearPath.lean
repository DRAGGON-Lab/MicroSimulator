module

public import MicroSimulator.WellPosedness.Continuity.Path /- Path, Path.of_due -/

/-!
# Near starts have near ends

A clean path depends continuously on its start. From a near start no event is due long before the
first one of the path, since a margin that is negative stays so for near states, and one is due soon
after, since the path would at once be past its cause. So the first event comes at nearly the same
time, to one of the cells that are due on the path, for the same cause, and what it leaves is near
what it leaves there. Whichever cell that is, the rest of the clean path leads to the same end. So
every path from a near start ends near the end of the clean one. The proof is by induction on the
number of events, `Path.eventually_near`.
-/

@[expose] public section

open Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {start : model.State}

/-- **States in range that are near a state, with times that are near a time and not before it.** -/
noncomputable def nearby (limits : model.Limits) (start : model.State) (T : ℝ) :
    Filter (model.State × ℝ) :=
  (𝓝[statesInRange limits] start ×ˢ 𝓝 T) ⊓ 𝓟 {p | p.1.t ≤ p.2}

/-- **What holds near each time of an interval** holds nearby for all of it, and a little longer. -/
theorem exists_eventually_Icc {E : Type*} {l : Filter E} {P : E → ℝ → Prop} {t : ℝ}
    (t_nonneg : 0 ≤ t) (each : ∀ s ∈ Icc 0 t, ∀ᶠ p in l ×ˢ 𝓝[Ici 0] s, P p.1 p.2) :
    ∃ η > 0, ∀ᶠ x in l, ∀ s ∈ Icc 0 (t + η), P x s := by
  have whole : ∀ᶠ x in l, ∀ s ∈ Icc 0 t, P x s := by
    refine isCompact_Icc.induction_on (p := fun times => ∀ᶠ x in l, ∀ s ∈ times, P x s) (by simp)
      ?_ ?_ fun s s_mem => ?_
    · exact fun _ _ part all => all.mono fun _ all s s_mem => all s (part s_mem)
    · intro _ _ one two
      filter_upwards [one, two] with x one two s s_mem
      exact s_mem.elim (one s) (two s)
    · obtain ⟨_, near, _, times, both⟩ := eventually_prod_iff.mp (each s s_mem)
      exact ⟨_, nhdsWithin_mono s Icc_subset_Ici_self times,
        near.mono fun _ here _ time => both here time⟩
  obtain ⟨_, near, times, soon, both⟩ := eventually_prod_iff.mp (each t ⟨t_nonneg, le_rfl⟩)
  obtain ⟨η, η_pos, inside⟩ := Metric.mem_nhdsWithin_iff.mp soon
  refine ⟨η / 2, half_pos η_pos, ?_⟩
  filter_upwards [whole, near] with x whole here s s_mem
  rcases le_or_gt s t with before | after
  · exact whole s ⟨s_mem.1, before⟩
  · refine both here (inside ⟨?_, s_mem.1⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [s_mem.2]

section Times

variable (sound : model.isSound) (covered : model.coversDevice)
  (inRange : ∃ reach, InRange limits reach start) {draws : Draws model.names.Chance}
include sound covered inRange

/-! ### Where nothing is due -/

/-- Where no event is due to a cell, none is due to it nearby, for near draws. -/
theorem eventually_not_due_to {name : Name} (quiet : ¬ IsDueTo draws start name) :
    ∀ᶠ p in 𝓝 draws ×ˢ 𝓝[statesInRange limits] start, ¬ IsDueTo p.1 p.2 name := by
  obtain ⟨_, inRange⟩ := inRange
  have each : ∀ᶠ p in 𝓝 draws ×ˢ 𝓝[statesInRange limits] start,
      ∀ cause, excessOf p.1 p.2 name cause < 0 :=
    eventually_all.mpr fun cause => (tendsto_excessOf sound covered inRange draws name
      cause).eventually_lt_const (not_le.mp fun past => quiet ⟨cause, past⟩)
  exact each.mono fun _ each ⟨cause, past⟩ => not_lt.mpr past (each cause)

/-- **Where no event is due, none is due nearby**, for near draws. -/
theorem eventually_not_due (quiet : ∀ name, ¬ IsDueTo draws start name) :
    ∀ᶠ p in 𝓝 draws ×ˢ 𝓝[statesInRange limits] start, ∀ name, ¬ IsDueTo p.1 p.2 name := by
  have each : ∀ᶠ p in 𝓝 draws ×ˢ 𝓝[statesInRange limits] start,
      ∀ i : start.alive, ¬ IsDueTo p.1 p.2 i :=
    eventually_all.mpr fun i => eventually_not_due_to sound covered inRange (quiet i)
  filter_upwards [each, tendsto_snd.eventually
    (nhdsWithin_le_nhds (State.eventually_alive_eq start))] with p each same name due
  exact each ⟨name, same ▸ due.mem⟩ due

/-- To advance leads near states after near times to states in range that are near. -/
theorem tendsto_advance_inRange {t : ℝ} (t_nonneg : 0 ≤ t) :
    Tendsto (fun p : model.State × ℝ => advance p.1 p.2)
      (𝓝[statesInRange limits] start ×ˢ 𝓝[Ici 0] t)
        (𝓝[statesInRange limits] (advance start t)) := by
  obtain ⟨_, inRange⟩ := inRange
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_advance sound covered inRange t_nonneg, ?_⟩
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p ⟨⟨_, within⟩, later⟩
  exact within.advance sound covered later

/-- Where no event is due after a time, none is due from near states after near times, for near
draws. -/
theorem eventually_quiet_at {t : ℝ} (t_nonneg : 0 ≤ t)
    (quiet : ∀ name, ¬ IsDueTo draws (advance start t) name) :
    ∀ᶠ p in (𝓝 draws ×ˢ 𝓝[statesInRange limits] start) ×ˢ 𝓝[Ici 0] t,
      ∀ name, ¬ IsDueTo p.1.1 (advance p.1.2 p.2) name := by
  have within : ∃ reach, InRange limits reach (advance start t) := by
    obtain ⟨_, inRange⟩ := inRange
    exact inRange.advance sound covered t_nonneg
  have near : Tendsto (fun p : (Draws model.names.Chance × model.State) × ℝ =>
      (p.1.1, advance p.1.2 p.2))
      ((𝓝 draws ×ˢ 𝓝[statesInRange limits] start) ×ˢ 𝓝[Ici 0] t)
        (𝓝 draws ×ˢ 𝓝[statesInRange limits] (advance start t)) :=
    (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_advance_inRange sound covered inRange
      t_nonneg).comp ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd))
  exact near.eventually (eventually_not_due sound covered within quiet)

/-- **Where no event is due for a time, none is due from near states for a little longer**, for near
draws. -/
theorem exists_quiet {t : ℝ} (t_nonneg : 0 ≤ t)
    (quiet : ∀ s ∈ Icc 0 t, ∀ name, ¬ IsDueTo draws (advance start s) name) :
    ∃ η > 0, ∀ᶠ p in 𝓝 draws ×ˢ 𝓝[statesInRange limits] start,
      ∀ s ∈ Icc 0 (t + η), ∀ name, ¬ IsDueTo p.1 (advance p.2 s) name :=
  exists_eventually_Icc t_nonneg
    (P := fun (p : Draws model.names.Chance × model.State) s =>
      ∀ name, ¬ IsDueTo p.1 (advance p.2 s) name)
    fun s s_mem => eventually_quiet_at sound covered inRange s_mem.1 (quiet s s_mem)

omit sound covered inRange in
/-- What holds nearby for near draws holds nearby for the draws themselves. -/
theorem eventually_of_draws {P : Draws model.names.Chance × model.State → Prop}
    {l : Filter model.State}
    (near : ∀ᶠ p in 𝓝 draws ×ˢ l, P p) : ∀ᶠ state in l, P (draws, state) :=
  (tendsto_const_nhds.prodMk tendsto_id).eventually near

/-! ### The first time at which an event is due -/

/-- **Where an event is due there is a first time** at which one is. -/
theorem exists_first {T : ℝ} (some : ∃ t ∈ Icc 0 T, ∃ name, IsDueTo draws (advance start t) name) :
    ∃ t ∈ Icc 0 T, (∃ name, IsDueTo draws (advance start t) name) ∧
      ∀ s ∈ Ico 0 t, ∀ name, ¬ IsDueTo draws (advance start s) name := by
  have within : start ∈ statesInRange limits := inRange
  have closed : IsClosed {t ∈ Icc 0 T | ∃ name, IsDueTo draws (advance start t) name} := by
    refine isClosed_iff_frequently.mpr fun t often => ?_
    have t_mem : t ∈ Icc 0 T := isClosed_Icc.mem_of_frequently_of_tendsto
      (often.mono fun _ due => due.1) tendsto_id
    refine ⟨t_mem, ?_⟩
    by_contra none
    push Not at none
    have times : Tendsto (fun s => ((draws, start), s)) (𝓝[Ici 0] t)
        ((𝓝 draws ×ˢ 𝓝[statesInRange limits] start) ×ˢ 𝓝[Ici 0] t) :=
      (tendsto_const_nhds.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin within))).prodMk
        tendsto_id
    have quiet := times.eventually (eventually_quiet_at sound covered inRange t_mem.1 none)
    refine often ((eventually_nhdsWithin_iff.mp quiet).mono fun s quiet due => ?_)
    obtain ⟨name, due'⟩ := due.2
    exact quiet due.1.1 name due'
  obtain ⟨t, ⟨t_mem, due⟩, first⟩ :=
    (isCompact_Icc.of_isClosed_subset closed (sep_subset _ _)).exists_isLeast some
  exact ⟨t, t_mem, due, fun s s_mem name due =>
    not_lt.mpr (first ⟨⟨s_mem.1, s_mem.2.le.trans t_mem.2⟩, name, due⟩) s_mem.2⟩

/-- **The first event from a near start comes at nearly the same time**, where the state in which
events are due passes them. -/
theorem eventually_first {t : ℝ} (t_nonneg : 0 ≤ t)
    (quiet : ∀ s ∈ Ico 0 t, ∀ name, ¬ IsDueTo draws (advance start s) name) {name : Name}
    (due : IsDueTo draws (advance start t) name) (passes : Passes draws (advance start t)) {η : ℝ}
    (η_pos : 0 < η) :
    ∀ᶠ state in 𝓝[statesInRange limits] start, ∃ s, 0 ≤ s ∧ |s - t| < η ∧
      (∃ name, IsDueTo draws (advance state s) name) ∧
        ∀ r ∈ Ico 0 s, ∀ name, ¬ IsDueTo draws (advance state r) name := by
  -- nothing is due much earlier
  have early : ∀ᶠ state in 𝓝[statesInRange limits] start,
      ∀ s ∈ Icc 0 (t - η / 2), ∀ name, ¬ IsDueTo draws (advance state s) name := by
    rcases lt_or_ge (t - η / 2) 0 with before | after
    · exact .of_forall fun _ s s_mem => absurd (s_mem.1.trans s_mem.2) (not_le.mpr before)
    · obtain ⟨ρ, ρ_pos, quiet⟩ := exists_quiet sound covered inRange after
        fun s s_mem => quiet s ⟨s_mem.1, by linarith [s_mem.2]⟩
      exact (eventually_of_draws quiet).mono fun _ quiet s s_mem =>
        quiet s ⟨s_mem.1, by linarith [s_mem.2]⟩
  -- the cell is past its cause a little later
  obtain ⟨cause, _, _, δ, δ_pos, past⟩ := passes name due
  set h := min (η / 2) δ with h_eq
  have h_pos : 0 < h := lt_min (half_pos η_pos) δ_pos
  have h_le : h ≤ η / 2 := min_le_left _ _
  have late : ∀ᶠ state in 𝓝[statesInRange limits] start,
      0 < excessOf draws (advance state (t + h)) name cause := by
    have later : 0 ≤ t + h := by linarith
    have there := past h ⟨h_pos, min_le_right _ _⟩
    obtain ⟨_, within⟩ := inRange
    rw [advance_advance sound covered within t_nonneg h_pos.le] at there
    obtain ⟨_, within'⟩ := within.advance sound covered later
    have fixed : Tendsto (fun state : model.State => (state, t + h))
        (𝓝[statesInRange limits] start)
          (𝓝[statesInRange limits] start ×ˢ 𝓝[Ici 0] (t + h)) :=
      tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds, .of_forall fun _ => later⟩)
    exact ((tendsto_excessOf sound covered within' draws name cause).comp
      (tendsto_const_nhds.prodMk ((tendsto_advance_inRange sound covered ⟨_, within⟩
        later).comp fixed))).eventually_const_lt there
  filter_upwards [early, late, self_mem_nhdsWithin] with state early late within
  obtain ⟨s, s_mem, due, first⟩ := exists_first sound covered within (T := t + h)
    ⟨t + h, ⟨by linarith, le_rfl⟩, name, cause, late.le⟩
  refine ⟨s, s_mem.1, abs_lt.mpr ⟨?_, by linarith [s_mem.2]⟩, due, first⟩
  by_contra before
  obtain ⟨name, due⟩ := due
  exact early s ⟨s_mem.1, by linarith⟩ name due

end Times

/-! ### Ends -/

section Paths

variable (sound : model.isSound) (covered : model.coversDevice) {draws : Draws model.names.Chance}
  {T : ℝ}
include sound covered

/-- Where no event comes, every path from a near start ends near. -/
private theorem eventually_near_rest (inRange : ∃ reach, InRange limits reach start)
    (later : start.t ≤ T)
    (quiet : ∀ t ∈ Icc 0 (T - start.t), ∀ name, ¬ IsDueTo draws (advance start t) name)
    {U : Set model.State} (U_mem : U ∈ 𝓝 (advance start (T - start.t))) :
    ∀ᶠ p in nearby limits start T, ∀ m stop, Path draws p.2 False p.1 m stop → stop ∈ U := by
  have rest_nonneg : 0 ≤ T - start.t := by linarith
  obtain ⟨η, η_pos, quiet⟩ := exists_quiet sound covered inRange rest_nonneg quiet
  obtain ⟨_, within⟩ := inRange
  have state : Tendsto Prod.fst (nearby limits start T) (𝓝[statesInRange limits] start) :=
    tendsto_fst.mono_left inf_le_left
  have time : Tendsto (fun p : model.State × ℝ => p.2 - p.1.t) (nearby limits start T)
      (𝓝 (T - start.t)) :=
    (tendsto_snd.mono_left inf_le_left).sub
      ((State.continuous_t.tendsto start).comp (state.mono_right nhdsWithin_le_nhds))
  have after : ∀ᶠ p in nearby limits start T, p.1.t ≤ p.2 :=
    mem_inf_of_right (mem_principal_self _)
  have rests : Tendsto (fun p : model.State × ℝ => p.2 - p.1.t) (nearby limits start T)
      (𝓝[Ici 0] (T - start.t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨time, after.mono fun _ after => sub_nonneg.mpr after⟩
  filter_upwards [state.eventually (eventually_of_draws quiet), after,
    time.eventually_lt_const (lt_add_of_pos_right _ η_pos),
    ((tendsto_advance sound covered within rest_nonneg).comp (state.prodMk rests)) U_mem]
    with p quiet after short inside
  intro m stop path
  cases path with
  | rest => exact inside
  | event t_nonneg _ due _ _ rest =>
    have before := rest.le
    rw [leave_t, advance_t] at before
    exact absurd due (quiet _ ⟨t_nonneg, by linarith⟩ _)

/-- **Near starts have near ends**: from a near start, and up to a near time, every path ends near
the end of a clean one. -/
theorem Path.eventually_near {n : ℕ} {stop : model.State}
    (inRange : ∃ reach, InRange limits reach start) (path : Path draws T True start n stop)
    {U : Set model.State} (U_mem : U ∈ 𝓝 stop) :
    ∀ᶠ p in nearby limits start T, ∀ m stop, Path draws p.2 False p.1 m stop → stop ∈ U := by
  induction n generalizing start with
  | zero =>
    cases path with
    | rest later quiet => exact eventually_near_rest sound covered inRange later quiet U_mem
  | succ n step =>
    cases path with
    | @event _ _ t name _ t_nonneg quiet due _ passes after =>
    obtain ⟨passes, before⟩ := passes trivial
    have here : Passes draws (advance start t) := (passes _ .none).1
    have within : ∃ reach, InRange limits reach (advance start t) := by
      obtain ⟨_, inRange⟩ := inRange
      exact inRange.advance sound covered t_nonneg
    have whole := Path.now sound covered within due ⟨passes, before⟩ after
    -- whichever cell comes first, a near state leaves one whose paths end near
    have leaves : ∀ᶠ p in 𝓝[statesInRange limits] (advance start t) ×ˢ 𝓝 T,
        ∀ i : (advance start t).alive, IsDueTo draws p.1 i → p.1.t ≤ p.2 →
          ∀ m stop, Path draws p.2 False (leave draws p.1 i) m stop → stop ∈ U := by
      refine eventually_all.mpr fun i => ?_
      by_cases due : IsDueTo draws (advance start t) i
      · obtain ⟨m, same, rest⟩ := whole.of_due sound covered within due
        obtain rfl : n = m := Nat.succ.inj same
        obtain ⟨cause, one, decided, _⟩ := here i due
        obtain ⟨reach, within⟩ := within
        have near := step (within.leave due) rest
        have left : Tendsto (fun state => leave draws state i)
            (𝓝[statesInRange limits ∩ {state | IsDueTo draws state i}] (advance start t))
              (𝓝[statesInRange limits] (leave draws (advance start t) i)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨tendsto_leave sound covered within draws due one (decided _ rfl), by
            filter_upwards [self_mem_nhdsWithin] with state ⟨⟨reach, within⟩, due⟩
            exact (within.leave due)⟩
        obtain ⟨_, states, _, times, both⟩ := eventually_prod_iff.mp
          ((left.prodMap (tendsto_id (x := 𝓝 T))).eventually (eventually_inf_principal.mp near))
        rw [nhdsWithin_inter', eventually_inf_principal] at states
        filter_upwards [states.prod_mk times] with p ⟨state, time⟩ due later
        exact both (state due) time ((leave_t draws).trans_le later)
      · exact (tendsto_fst.eventually (eventually_of_draws
          (eventually_not_due_to sound covered within due))).mono
          fun _ not_due due => absurd due not_due
    have good : ∀ᶠ p in 𝓝[statesInRange limits] (advance start t) ×ˢ 𝓝 T, p.1.t < p.2 ∧
        ∀ name, IsDueTo draws p.1 name →
          ∀ m stop, Path draws p.2 False (leave draws p.1 name) m stop → stop ∈ U := by
      have clock : Tendsto (fun state : model.State => state.t)
          (𝓝[statesInRange limits] (advance start t)) (𝓝 (start.t + t)) :=
        (State.continuous_t.tendsto (advance start t)).mono_left nhdsWithin_le_nhds
      filter_upwards [leaves, (clock.comp tendsto_fst).eventually_lt tendsto_snd before,
        tendsto_fst.eventually (nhdsWithin_le_nhds (State.eventually_alive_eq (advance start t)))]
        with p leaves before same
      exact ⟨before, fun name due => leaves ⟨name, same ▸ due.mem⟩ due before.le⟩
    obtain ⟨_, pairs, _, times, both⟩ := eventually_prod_iff.mp
      (((tendsto_advance_inRange sound covered inRange t_nonneg).prodMap
        (tendsto_id (x := 𝓝 T))).eventually good)
    obtain ⟨_, states, _, soon, pair⟩ := eventually_prod_iff.mp pairs
    obtain ⟨η, η_pos, inside⟩ := Metric.mem_nhdsWithin_iff.mp soon
    have first := eventually_first sound covered inRange t_nonneg quiet due here η_pos
    refine Filter.Eventually.filter_mono inf_le_left ?_
    filter_upwards [(states.and first).prod_mk times] with p ⟨⟨state, first⟩, time⟩
    obtain ⟨s, s_nonneg, near, ⟨name, due⟩, quiet⟩ := first
    obtain ⟨before, rest⟩ := both (pair state (inside ⟨near, s_nonneg⟩)) time
    change p.1.t + s < p.2 at before
    intro m stop path
    cases path with
    | rest _ quiet' => exact absurd due (quiet' s ⟨s_nonneg, by linarith⟩ name)
    | @event _ _ s' name' _ s'_nonneg quiet' due' _ _ after =>
      obtain rfl : s = s' := by
        rcases lt_trichotomy s s' with before | same | after
        · exact absurd due (quiet' s ⟨s_nonneg, before⟩ name)
        · exact same
        · exact absurd due' (quiet s' ⟨s'_nonneg, after⟩ name')
      exact rest name' due' _ _ after

end Paths

end MicroSimulator.Model

module

public import MicroSimulator.Convergence.Leg /- Leg -/

/-!
# Runs through events

A run looks for events only where a step begins. It finds one by the numbers of its cells and by
what they hear, applies it, and goes on with the colony that it leaves, `Runs`. Such runs converge
to the history of the document through any number of events, `Runs.eventually_near`, if the history
is a clean `Path`: no event comes on an edge, a cell reaches one cause at a time and is past it at
once, and what is due at the same instant to several cells does not disturb the others. With small
enough errors the run takes as many events as the history, and ends with cells of the same names,
whose numbers are near, and with concentrations near the signals, `Runs.exists_near`.

Several cells may reach their causes at one instant. A run may then take their events in any order,
some of them a step later than others. This changes nothing at the end, since every order of a clean
path leads there, `Path.of_due`. So the proof goes by the number of events. The first one of a run
comes at nearly the right time, to one of the cells that are due, and what it leaves is near what it
leaves in the history.

The draws of the run are those of the history. A random event happens in both once the integral of
its rate reaches a drawn number.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {start : model.State}

/-- **A stretch of a run passes no event**: until shortly before its end no cell is past a cause by
more than the errors. An event may so be taken a little after it is due. -/
def Leg.IsQuiet (leg : Leg model) (draws : Draws model.names.Chance) : Prop :=
  ∀ n ≤ leg.record.N, n * leg.first.Δt + leg.first.d < leg.time → ∀ i cause,
    leg.excess draws n i cause < leg.first.d

/-- **Runs from a moment to another at the time `T`, through a number of events**, for given draws.
Between two events a run is a stretch that passes none. It takes an event of a cause that a cell has
reached, but for the errors, and goes on from what the event leaves. -/
inductive Runs (limits : model.Limits) (draws : Draws model.names.Chance) (axis : ℕ → Fin 3)
    (H G R α D₁ T : ℝ) : Moment model → ℕ → Moment model → Prop
  /-- the run ends at the time `T`, but for the errors -/
  | rest {leg : Leg model} (sounds : leg.IsSound limits axis H G R α D₁) (quiet : leg.IsQuiet draws)
    (ends : |leg.last.state.t - T| ≤ leg.first.d) :
    Runs limits draws axis H G R α D₁ T leg.first 0 leg.last
  /-- the run takes an event -/
  | event {leg : Leg model} {stop : Moment model} {n : ℕ}
    (sounds : leg.IsSound limits axis H G R α D₁) (quiet : leg.IsQuiet draws)
    (i : leg.first.state.alive) (cause : model.Condition ⊕ model.names.Chance)
    (due : -leg.first.d ≤ leg.excess draws leg.record.N i cause)
    (room : ∀ kind : model.Condition, cause = .inl kind → kind.Divides →
      2 * (leg.cell i).rest.r ≤ (leg.cell i).pressed.l)
    (range : (leg.last.leaving draws i cause).state ∈ statesInRange limits)
    (after : Runs limits draws axis H G R α D₁ T (leg.last.leaving draws i cause) n stop) :
    Runs limits draws axis H G R α D₁ T leg.first (n + 1) stop

variable {draws : Draws model.names.Chance} {axis : ℕ → Fin 3} {H G R α D₁ T : ℝ}

/-- A stretch does not go back in time. -/
theorem Leg.IsSound.time_nonneg {leg : Leg model} (sounds : leg.IsSound limits axis H G R α D₁) :
    0 ≤ leg.time :=
  mul_nonneg (Nat.cast_nonneg _) sounds.run.Δt_pos.le

/-- An event at the end of a stretch takes no time. -/
theorem Leg.t_leaving (leg : Leg model) (draws : Draws model.names.Chance)
    (i : leg.first.state.alive) (cause : model.Condition ⊕ model.names.Chance) :
    (leg.last.leaving draws i cause).state.t = leg.first.state.t + leg.time :=
  t_leaveFor draws leg.last.state i cause

/-- A run does not begin after it ends. -/
theorem Runs.le {now stop : Moment model} {n : ℕ}
    (runs : Runs limits draws axis H G R α D₁ T now n stop) : now.state.t ≤ T + now.d := by
  induction runs with
  | @rest leg sounds _ ends =>
    have := sounds.time_nonneg
    have late : leg.first.state.t + leg.time - T ≤ leg.first.d := (abs_le.mp ends).2
    linarith
  | @event leg _ _ sounds _ i cause _ _ _ _ after =>
    have := sounds.time_nonneg
    have late := (leg.t_leaving draws i cause).symm.trans_le after
    change leg.first.state.t + leg.time ≤ T + leg.first.d at late
    linarith

/-- What stays negative on a compact set stays away from zero. -/
private theorem eventually_le_neg {K : Set ℝ} (compact : IsCompact K) {f : ℝ → ℝ}
    (continuous : ContinuousOn f K) (negative : ∀ s ∈ K, f s < 0) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ s ∈ K, f s ≤ -(2 * γ) := by
  rcases K.eq_empty_or_nonempty with rfl | some
  · exact .of_forall fun _ _ mem => absurd mem (notMem_empty _)
  obtain ⟨s₀, s₀_mem, highest⟩ := compact.exists_isMaxOn some continuous
  have low := negative s₀ s₀_mem
  filter_upwards [Ioo_mem_nhdsGT (show 0 < -f s₀ / 2 by linarith)] with γ γ_mem s s_mem
  have : f s ≤ f s₀ := highest s_mem
  linarith [γ_mem.2]

/-- From one state, the states after near times are near and in range. -/
private theorem tendsto_advance_of_time (sound : model.isSound) (covered : model.isCovered)
    (inRange : ∃ reach, InRange limits reach start) {s : ℝ} (s_nonneg : 0 ≤ s) :
    Tendsto (fun s => advance start s) (𝓝[Ici 0] s)
      (𝓝[statesInRange limits] (advance start s)) := by
  have here : pure start ≤ 𝓝[statesInRange limits] start :=
    pure_le_nhdsWithin (show start ∈ statesInRange limits from inRange)
  have times : Tendsto (fun s => (start, s)) (𝓝[Ici 0] s)
      (𝓝[statesInRange limits] start ×ˢ 𝓝[Ici 0] s) :=
    (tendsto_const_pure.mono_right here).prodMk tendsto_id
  have near := tendsto_advance_inRange sound covered inRange s_nonneg
  exact near.comp times

/-- How far a cell is past a cause has no jump along a solution. -/
private theorem continuousOn_excessOf (sound : model.isSound) (covered : model.isCovered)
    (inRange : ∃ reach, InRange limits reach start) (name : Name)
    (cause : model.Condition ⊕ model.names.Chance) :
    ContinuousOn (fun s => excessOf draws (advance start s) name cause) (Ici 0) := by
  intro s s_nonneg
  have later : ∃ reach, InRange limits reach (advance start s) := by
    obtain ⟨_, within⟩ := inRange
    exact within.advance sound covered s_nonneg
  obtain ⟨_, later⟩ := later
  have near := tendsto_advance_of_time sound covered inRange s_nonneg
  have fixed : Tendsto (fun _ : ℝ => draws) (𝓝[Ici 0] s) (𝓝 draws) := tendsto_const_nhds
  have states := fixed.prodMk near
  have along := (tendsto_excessOf sound later draws name cause).comp states
  exact along

/-- What a path of a document ends in is in the range of the check. -/
theorem Path.inRange (sound : model.isSound) (covered : model.isCovered) {clean : Prop} {n : ℕ}
    {stop : model.State} (inRange : ∃ reach, InRange limits reach start)
    (path : Path draws T clean start n stop) : ∃ reach, InRange limits reach stop := by
  induction path with
  | rest later _ =>
    obtain ⟨_, within⟩ := inRange
    exact within.advance sound covered (sub_nonneg.mpr later)
  | event t_nonneg _ due _ _ _ step =>
    obtain ⟨_, within⟩ := inRange
    obtain ⟨_, within⟩ := within.advance sound covered t_nonneg
    exact step (within.leave due)

section Ends

variable {a b : ℝ} (plain : model.IsPlain axis a b) (H_pos : 0 < H) (α_pos : 0 < α) (T_lt : T < b)
include plain H_pos α_pos T_lt

/-- Where no event comes, runs from near moments take none and end near. -/
private theorem eventually_rest (inRange : ∃ reach, InRange limits reach start)
    (starts : a ≤ start.t) (later : start.t ≤ T)
    (quiet : ∀ t ∈ Icc 0 (T - start.t), ∀ name, ¬ IsDueTo draws (advance start t) name) :
    ∀ᶠ R in atTop, ∀ V ∈ Moment.near limits (advance start (T - start.t)),
      ∀ᶠ now in Moment.near limits start, a ≤ now.state.t → ∀ m stop,
        Runs limits draws axis H G R α D₁ T now m stop → m = 0 ∧ stop ∈ V := by
  have sound := plain.sound
  have covered := plain.covered
  have rest_nonneg : 0 ≤ T - start.t := by linarith
  obtain ⟨η, η_pos, quiet⟩ := exists_quiet sound covered inRange rest_nonneg quiet
  have quiet := (eventually_of_draws quiet).self_of_nhdsWithin inRange
  obtain ⟨reach, within⟩ := inRange
  set S := T - start.t
  let κ : ℝ := min η ((b - T) / 2)
  have room : 0 < b - T := by linarith
  have κ_pos : 0 < κ := by positivity
  have κ_le : κ ≤ (b - T) / 2 := min_le_right _ _
  have low : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (i : start.alive) cause, ∀ s ∈ Icc 0 (S + κ),
      excessOf draws (advance start s) i cause ≤ -(2 * γ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun cause => eventually_le_neg isCompact_Icc
      ((continuousOn_excessOf sound covered ⟨_, within⟩ i cause).mono Icc_subset_Ici_self)
      fun s s_mem => not_le.mp fun past => quiet s ⟨s_mem.1, s_mem.2.trans
        (add_le_add_right (min_le_left _ _) _)⟩ i ⟨cause, past⟩
  obtain ⟨γ, low, γ_pos⟩ := (low.and self_mem_nhdsWithin).exists
  obtain ⟨R₀, near⟩ := Leg.exists_near plain within (T := S + κ) (by positivity) starts
    (by simp only [S]; linarith) draws (G := G) (D₁ := D₁) H_pos α_pos
  filter_upwards [eventually_ge_atTop R₀] with R R_ge V V_mem
  obtain ⟨margins, lands⟩ := near R R_ge
  obtain ⟨ρ, ρ_pos, lands⟩ := lands S ⟨rest_nonneg, by linarith⟩ V V_mem
  have δ_pos : 0 < min γ (min ρ κ / 2) := by positivity
  filter_upwards [margins γ γ_pos, lands, Moment.eventually_d_lt δ_pos,
    Moment.eventually_clock within δ_pos] with now margins lands ⟨_, d_lt⟩ clock after m stop runs
  obtain ⟨alive, margins⟩ := margins after
  have small := min_le_right γ (min ρ κ / 2)
  have to_ρ := min_le_left ρ κ
  have to_κ := min_le_right ρ κ
  have to_γ := min_le_left γ (min ρ κ / 2)
  obtain ⟨early, late⟩ := abs_lt.mp clock
  cases runs with
  | @rest leg sounds _ ends =>
    obtain ⟨before, behind⟩ := abs_le.mp ends
    change -leg.first.d ≤ leg.first.state.t + leg.time - T at before
    change leg.first.state.t + leg.time - T ≤ leg.first.d at behind
    refine ⟨rfl, lands after leg rfl sounds ?_ (abs_lt.mpr ⟨?_, ?_⟩)⟩ <;>
      simp only [S] <;> linarith
  | @event leg _ _ sounds _ i cause due _ _ rest =>
    exfalso
    have ends := (leg.t_leaving draws i cause).symm.trans_le rest.le
    change leg.first.state.t + leg.time ≤ T + leg.first.d at ends
    have lasts : leg.time ≤ S + κ := by
      simp only [S]
      linarith
    have off := (abs_le.mp (margins leg rfl sounds _ le_rfl lasts i cause)).2
    have negative := low ⟨i, alive ▸ i.2⟩ cause leg.time ⟨sounds.time_nonneg, lasts⟩
    change leg.excess draws leg.record.N i cause -
      excessOf draws (advance start leg.time) i cause ≤ γ at off
    linarith

/-- **A run finds the first event** at nearly the time at which it comes, if the state in which it
is due passes its events. A stretch that passes no event does not last until the time `T`, and where
one is due at its end, it ends near that state, for a cause that the cell has reached there. -/
private theorem exists_first_near (inRange : ∃ reach, InRange limits reach start)
    (starts : a ≤ start.t) {t : ℝ} (t_nonneg : 0 ≤ t)
    (quiet : ∀ s ∈ Ico 0 t, ∀ name, ¬ IsDueTo draws (advance start s) name) {name : Name}
    (due : IsDueTo draws (advance start t) name) (passes : Passes draws (advance start t))
    (before : start.t + t < T) :
    ∃ R₀, ∀ R ≥ R₀, ∀ V ∈ Moment.near limits (advance start t),
      ∀ᶠ now in Moment.near limits start, a ≤ now.state.t → now.state.alive = start.alive ∧
        ∀ leg : Leg model, leg.first = now → leg.IsSound limits axis H G R α D₁ →
          leg.IsQuiet draws → ¬ |leg.last.state.t - T| ≤ leg.first.d ∧
            ∀ i cause, -leg.first.d ≤ leg.excess draws leg.record.N i cause →
              leg.last ∈ V ∧ 0 ≤ excessOf draws (advance start t) i cause := by
  have sound := plain.sound
  have covered := plain.covered
  obtain ⟨cause₀, _, _, δ, δ_pos, past⟩ := passes name due
  let i₀ : start.alive := ⟨name, due.mem⟩
  let h : ℝ := min δ ((T - start.t - t) / 2)
  have gap : 0 < T - start.t - t := by linarith
  have h_pos : 0 < h := by positivity
  have h_le : h ≤ (T - start.t - t) / 2 := min_le_right _ _
  have continuous (i : start.alive) (cause) :=
    continuousOn_excessOf (draws := draws) sound covered inRange i cause
  obtain ⟨reach, within⟩ := inRange
  obtain ⟨R₀, near⟩ := Leg.exists_near plain within (T := t + h) (by positivity) starts
    (by linarith) draws (G := G) (D₁ := D₁) H_pos α_pos
  refine ⟨R₀, fun R R_ge V V_mem => ?_⟩
  obtain ⟨margins, lands⟩ := near R R_ge
  obtain ⟨ρ, ρ_pos, lands⟩ := lands t ⟨t_nonneg, by linarith⟩ V V_mem
  -- what is not due then is not due shortly before or after
  have still : ∀ᶠ s in 𝓝[Ici 0] t, ∀ (i : start.alive) cause,
      excessOf draws (advance start t) i cause < 0 →
        excessOf draws (advance start s) i cause < 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun cause => ?_
    by_cases negative : excessOf draws (advance start t) i cause < 0
    · exact ((continuous i cause t t_nonneg).tendsto.eventually_lt_const negative).mono
        fun _ less _ => less
    · exact .of_forall fun _ less => absurd less negative
  obtain ⟨ρ', ρ'_pos, still⟩ := Metric.mem_nhdsWithin_iff.mp still
  let κ : ℝ := min h (min ρ ρ') / 4
  have κ_pos : 0 < κ := by positivity
  have κ_h : 4 * κ ≤ h := by
    have := min_le_left h (min ρ ρ')
    simp only [κ]
    linarith
  have κ_ρ : 4 * κ ≤ ρ := by
    have := (min_le_right h (min ρ ρ')).trans (min_le_left _ _)
    simp only [κ]
    linarith
  have κ_ρ' : 4 * κ ≤ ρ' := by
    have := (min_le_right h (min ρ ρ')).trans (min_le_right _ _)
    simp only [κ]
    linarith
  have early : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (i : start.alive) cause, ∀ s ∈ Icc 0 (t - κ),
      excessOf draws (advance start s) i cause ≤ -(2 * γ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun cause => eventually_le_neg isCompact_Icc
      ((continuous i cause).mono Icc_subset_Ici_self) fun s s_mem => not_le.mp fun past =>
        quiet s ⟨s_mem.1, by linarith [s_mem.2]⟩ i ⟨cause, past⟩
  have others : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (i : start.alive) cause,
      excessOf draws (advance start t) i cause < 0 → ∀ s ∈ Icc (max 0 (t - 3 * κ)) (t + 3 * κ),
        excessOf draws (advance start s) i cause ≤ -(2 * γ) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun cause => ?_
    by_cases negative : excessOf draws (advance start t) i cause < 0
    · refine (eventually_le_neg (K := Icc (max 0 (t - 3 * κ)) (t + 3 * κ)) isCompact_Icc
        ((continuous i cause).mono fun s s_mem => (le_max_left _ _).trans s_mem.1)
          fun s s_mem => ?_).mono fun _ low _ => low
      have low := (le_max_right _ _).trans s_mem.1
      refine still ⟨?_, (le_max_left _ _).trans s_mem.1⟩ i cause negative
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [s_mem.2]
    · exact .of_forall fun _ less => absurd less negative
  have rises : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (t + κ) (t + 2 * κ),
      -excessOf draws (advance start s) name cause₀ ≤ -(2 * γ) := by
    refine eventually_le_neg isCompact_Icc ((continuous i₀ cause₀).neg.mono fun s s_mem =>
      (by linarith [s_mem.1] : (0 : ℝ) ≤ s)) fun s s_mem => neg_neg_iff_pos.mpr ?_
    have later := past (s - t) ⟨by linarith [s_mem.1], by
      linarith [s_mem.2, min_le_left δ ((T - start.t - t) / 2)]⟩
    rwa [advance_advance sound covered within t_nonneg (by linarith [s_mem.1]),
      add_sub_cancel] at later
  obtain ⟨γ, ⟨early, others, rises⟩, γ_pos⟩ :=
    ((early.and (others.and rises)).and self_mem_nhdsWithin).exists
  have γ_pos : 0 < γ := γ_pos
  filter_upwards [margins γ γ_pos, lands, Moment.eventually_d_lt (lt_min γ_pos κ_pos),
    Moment.eventually_clock within κ_pos] with now margins lands ⟨_, d_lt⟩ clock after
  obtain ⟨alive, margins⟩ := margins after
  refine ⟨alive, fun leg first_eq sounds passes => ?_⟩
  subst first_eq
  have d_γ := d_lt.trans_le (min_le_left _ _)
  have d_κ := d_lt.trans_le (min_le_right _ _)
  have time_nonneg := sounds.time_nonneg
  have Δt_pos := sounds.run.Δt_pos
  -- the run does not go on for long after the event is due
  have short : leg.time < t + 3 * κ := by
    by_contra! long
    let n := ⌈(t + κ) / leg.first.Δt⌉₊
    have n_ge : t + κ ≤ n * leg.first.Δt := (div_le_iff₀ Δt_pos).mp (Nat.le_ceil _)
    have n_lt : n * leg.first.Δt < t + κ + leg.first.Δt := by
      have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity :
        0 ≤ (t + κ) / leg.first.Δt)) Δt_pos
      rwa [add_mul, one_mul, div_mul_cancel₀ _ Δt_pos.ne'] at this
    have step := sounds.run.Δt_le
    have n_le : n ≤ leg.record.N := by
      by_contra! more
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr more.le) Δt_pos.le
      change leg.time ≤ n * leg.first.Δt at this
      linarith
    let j : leg.first.state.alive := ⟨name, alive ▸ due.mem⟩
    have less := passes n n_le (by linarith) j cause₀
    have off := (abs_le.mp (margins leg rfl sounds n n_le (by linarith) j cause₀)).1
    have := rises _ ⟨n_ge, by linarith⟩
    linarith
  obtain ⟨clock₁, clock₂⟩ := abs_lt.mp clock
  refine ⟨fun ends => ?_, fun i cause due => ?_⟩
  · have := (abs_le.mp ends).1
    change -leg.first.d ≤ leg.first.state.t + leg.time - T at this
    linarith
  · have lasts : leg.time ≤ t + h := by linarith
    have off := (abs_le.mp (margins leg rfl sounds _ le_rfl lasts i cause)).2
    change leg.excess draws leg.record.N i cause -
      excessOf draws (advance start leg.time) i cause ≤ γ at off
    let j : start.alive := ⟨i, alive ▸ i.2⟩
    have late : t - κ < leg.time := by
      by_contra! soon
      have := early j cause leg.time ⟨time_nonneg, soon⟩
      linarith
    refine ⟨lands after leg rfl sounds lasts (abs_lt.mpr ⟨by linarith, by linarith⟩), ?_⟩
    by_contra! negative
    have := others j cause negative leg.time ⟨max_le time_nonneg (by linarith), short.le⟩
    linarith

/-- **Runs through events converge to a clean history.** Whatever holds near the end of a clean path
of the document holds of the ends of its runs, if they start from near moments: with fine grids,
short steps, and small errors, and from cells, concentrations, and clocks that are a little off.
They pass as many events. What the cells make of a reading greater than some `R` does not matter,
since none is. -/
theorem Runs.eventually_near {n : ℕ} {stop : model.State}
    (inRange : ∃ reach, InRange limits reach start) (starts : a ≤ start.t)
    (path : Path draws T True start n stop) :
    ∀ᶠ R in atTop, ∀ V ∈ Moment.near limits stop, ∀ᶠ now in Moment.near limits start,
      a ≤ now.state.t → ∀ m stop', Runs limits draws axis H G R α D₁ T now m stop' →
        m = n ∧ stop' ∈ V := by
  have sound := plain.sound
  have covered := plain.covered
  induction n generalizing start with
  | zero =>
    cases path with
    | rest later quiet => exact eventually_rest plain H_pos α_pos T_lt inRange starts later quiet
  | succ n step =>
    cases path with
    | @event _ _ t name _ t_nonneg quiet due _ passes after =>
    obtain ⟨passes, before⟩ := passes trivial
    have here : Passes draws (advance start t) := (passes _ .none).1
    have within : ∃ reach, InRange limits reach (advance start t) := by
      obtain ⟨_, inRange⟩ := inRange
      exact inRange.advance sound covered t_nonneg
    have whole := Path.now sound covered within due ⟨passes, before⟩ after
    -- whichever cell comes first, runs from near what its event leaves end near
    have rests : ∀ᶠ R in atTop, ∀ i : (advance start t).alive, IsDueTo draws (advance start t) i →
        ∀ V ∈ Moment.near limits stop,
          ∀ᶠ now in Moment.near limits (leave draws (advance start t) i),
          a ≤ now.state.t → ∀ m stop', Runs limits draws axis H G R α D₁ T now m stop' →
            m = n ∧ stop' ∈ V := by
      refine eventually_all.mpr fun i => ?_
      by_cases due : IsDueTo draws (advance start t) i
      · obtain ⟨m, same, rest⟩ := whole.of_due sound covered within due
        obtain rfl : n = m := Nat.succ.inj same
        obtain ⟨_, within⟩ := within
        refine (step (within.leave due) ?_ rest).mono fun R near _ => near
        rw [leave_t]
        exact starts.trans (le_add_of_nonneg_right t_nonneg)
      · exact .of_forall fun _ now => absurd now due
    obtain ⟨R₀, first⟩ := exists_first_near plain H_pos α_pos T_lt inRange starts t_nonneg quiet due
      here before (G := G) (D₁ := D₁)
    filter_upwards [rests, eventually_ge_atTop R₀] with R rests R_ge V V_mem
    -- so do those that take an event near the state in which it is due
    have good : ∀ᶠ now in Moment.near limits (advance start t),
        ∀ (i : (advance start t).alive) (cause : model.Condition ⊕ model.names.Chance),
          0 ≤ excessOf draws (advance start t) i cause → ∀ here : ↑i ∈ now.state.alive,
            (∀ kind : model.Condition, cause = .inl kind → kind.Divides →
              2 * (now.state.cell ⟨i, here⟩).rest.r ≤ (now.state.cell ⟨i, here⟩).pressed.l) →
            (now.leaving draws ⟨i, here⟩ cause).state ∈ statesInRange limits →
              a ≤ (now.leaving draws ⟨i, here⟩ cause).state.t → ∀ m stop',
                Runs limits draws axis H G R α D₁ T (now.leaving draws ⟨i, here⟩ cause) m stop' →
                  m = n ∧ stop' ∈ V := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun cause => ?_
      by_cases past : 0 ≤ excessOf draws (advance start t) i cause
      · have due : IsDueTo draws (advance start t) i := ⟨cause, past⟩
        obtain ⟨cause', one, decided, _⟩ := here i due
        obtain rfl := one cause past
        have only (other) (different : other ≠ cause) :
            excessOf draws (advance start t) i other < 0 :=
          not_le.mp fun past => different (one other past)
        obtain ⟨_, within⟩ := within
        have near := rests i due V V_mem
        rw [leave_eq_leaveFor draws past only] at near
        exact (Moment.eventually_leaving draws within i (decided i rfl) past only near).mono
          fun now into _ here room range => into here room range
      · exact .of_forall fun _ now => absurd now past
    filter_upwards [first R R_ge _ good] with now first after m stop' runs
    obtain ⟨alive, first⟩ := first after
    cases runs with
    | @rest leg sounds passes ends => exact absurd ends (first leg rfl sounds passes).1
    | @event leg _ m sounds passes i cause due room range rest =>
      obtain ⟨near, past⟩ := (first leg rfl sounds passes).2 i cause due
      have there := near ⟨i, alive ▸ i.2⟩ cause past i.2 room range
        ((after.trans (le_add_of_nonneg_right sounds.time_nonneg)).trans_eq
          (leg.t_leaving draws i cause).symm) m stop' rest
      exact ⟨congrArg (· + 1) there.1, there.2⟩

/-- **A run of the document through events ends near its solution.** Take a clean path of `n` events
and a run from its first state, whose concentrations begin near the signals by amount. If the errors
are small enough, the run takes `n` events too. It ends with cells of the same names, whose numbers
are within `ε` of those at the end of the path, and with concentrations that are within `ε` of the
signals by amount. -/
theorem Runs.exists_near {n : ℕ} {stop : model.State}
    (inRange : ∃ reach, InRange limits reach start) (starts : a ≤ start.t)
    (path : Path draws T True start n stop) :
    ∃ R₀, ∀ R ≥ R₀, ∀ ε > 0, ∃ d₀ > 0, ∀ {now stop' : Moment model} {m : ℕ}, now.state = start →
      0 < now.d → now.d ≤ d₀ → |now.off start.c| ≤ d₀ →
        Runs limits draws axis H G R α D₁ T now m stop' → m = n ∧ stop'.state.alive = stop.alive ∧
          (∀ name (here : name ∈ stop'.state.alive) (there : name ∈ stop.alive) number,
            |numbersOf stop'.state.cell (⟨name, here⟩, number) -
              numbersOf stop.cell (⟨name, there⟩, number)| ≤ ε) ∧ |stop'.off stop.c| ≤ ε := by
  obtain ⟨R₀, near⟩ := eventually_atTop.mp
    (Runs.eventually_near plain H_pos α_pos T_lt (G := G) (D₁ := D₁) inRange starts path)
  refine ⟨R₀, fun R R_ge ε ε_pos => ?_⟩
  obtain ⟨_, ended⟩ := path.inRange plain.sound plain.covered inRange
  have close : ∀ᶠ now in Moment.near limits stop, now.state.alive = stop.alive ∧
      (∀ name (here : name ∈ now.state.alive) (there : name ∈ stop.alive) number,
        |numbersOf now.state.cell (⟨name, here⟩, number) -
          numbersOf stop.cell (⟨name, there⟩, number)| ≤ ε) ∧ |now.off stop.c| ≤ ε := by
    filter_upwards [Moment.eventually_exists_alike ended (ended.mono (by linarith))
      (P := fun _ => True) (.of_forall fun _ => trivial) ε_pos, Moment.eventually_off_lt ε_pos]
      with now ⟨alike, same, _, _, _, numbers, _⟩ off
    refine ⟨by rw [same], ?_, off.le⟩
    rw [same]
    exact fun name here there number => (norm_le_pi_norm _ (⟨name, there⟩, number)).trans numbers
  obtain ⟨d₀, d₀_pos, holds⟩ := Moment.exists_of_near inRange (near R R_ge _ close)
  exact ⟨d₀, d₀_pos, fun same d_pos d_le off runs =>
    holds same d_pos d_le off (starts.trans_eq (congrArg State.t same).symm) _ _ runs⟩

end Ends

end MicroSimulator.Model

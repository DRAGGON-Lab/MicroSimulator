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

The step after an event is the first of the new colony. Its flow and its medium are still those of
the cells before, so what a stretch leaves has to be bounded alike on every grid, `Record.Leaves`,
and `Leg.exists_near` proves that it is.

The draws of the run are those of the history. A random event happens in both once the integral of
its rate reaches a drawn number.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {start : model.State}

/-- **A stretch of a run passes no event**: after its first moment and until shortly before its end
no cell is past a cause by more than the errors. An event may so be taken a little after it is due,
and a cell that is due where the stretch begins may wait for the next step. -/
def Leg.IsQuiet (leg : Leg model) (draws : Draws model.names.Chance) : Prop :=
  ∀ n > 0, n ≤ leg.record.N → n * leg.first.Δt + leg.first.d < leg.time → ∀ i cause,
    leg.excess draws n i cause < leg.first.d

/-- **Runs from a moment to another at the time `T`, by their stretches**, for given draws. Between
two events a run is a stretch that passes none. It takes an event of a cause that a cell has
reached, but for the errors, and goes on from what the event leaves. What the next stretch has from
before it is that of this one: the flow and the medium in its first step are those of the cells
before the event. So it has every bound `G'` that this one leaves. What the first stretch has from
before it is of a size of at most `G`. -/
inductive Runs (limits : model.Limits) (draws : Draws model.names.Chance)
    (lag : ℕ) (H R α D₁ T : ℝ) : ℝ → Moment model → List (Leg model) → Moment model → Prop
  /-- the run ends at the time `T`, but for the errors -/
  | rest {G : ℝ} {leg : Leg model} (sounds : leg.IsSound limits lag H G R α D₁)
    (quiet : leg.IsQuiet draws) (ends : |leg.last.state.t - T| ≤ leg.first.d) :
    Runs limits draws lag H R α D₁ T G leg.first [leg] leg.last
  /-- the run takes an event, and not after the end -/
  | event {G : ℝ} {leg : Leg model} {stop : Moment model} {others : List (Leg model)}
    (sounds : leg.IsSound limits lag H G R α D₁) (quiet : leg.IsQuiet draws)
    (i : leg.first.state.alive) (cause : model.Condition ⊕ model.names.Chance)
    (due : -leg.first.d ≤ leg.excess draws leg.record.N i cause)
    (room : ∀ kind : model.Condition, cause = .inl kind → kind.Divides →
      2 * (leg.cell i).rest.r ≤ (leg.cell i).pressed.l)
    (early : leg.last.state.t ≤ T + leg.first.d)
    (after : ∀ G' ≥ G, (¬ model.isLone → leg.record.Leaves leg.first.o leg.first.d G') →
      Runs limits draws lag H R α D₁ T G' (leg.last.leaving draws i cause) others stop) :
    Runs limits draws lag H R α D₁ T G leg.first (leg :: others) stop

variable {draws : Draws model.names.Chance} {lag : ℕ} {H G R α D₁ T : ℝ}

/-- A stretch does not go back in time. -/
theorem Leg.IsSound.time_nonneg {leg : Leg model} (sounds : leg.IsSound limits lag H G R α D₁) :
    0 ≤ leg.time :=
  mul_nonneg (Nat.cast_nonneg _) sounds.run.Δt_pos.le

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

variable (sound : model.isSound) (covered : model.isCovered) (H_pos : 0 < H) (α_pos : 0 < α)
include sound covered H_pos α_pos

/-- **Where no event comes, a stretch of a run finds none**: at its end no cell is near a cause. It
ends near the solution if it ends at the time `T`, and it is calm. -/
theorem Leg.exists_rest_near (inRange : ∃ reach, InRange limits reach start)
    (later : start.t ≤ T)
    (quiet : ∀ t ∈ Icc 0 (T - start.t), ∀ name, ¬ IsDueTo draws (advance start t) name) :
    ∃ R₀ B, ∀ R ≥ R₀, ∀ V ∈ Moment.near limits (advance start (T - start.t)),
      ∀ᶠ now in Moment.near limits start, ∀ leg : Leg model, leg.first = now →
        leg.IsSound limits lag H G R α D₁ → leg.last.state.t ≤ T + leg.first.d →
          (∀ i cause, leg.excess draws leg.record.N i cause < -leg.first.d) ∧
            (|leg.last.state.t - T| ≤ leg.first.d → leg.last ∈ V) ∧ leg.record.IsCalm B := by
  have rest_nonneg : 0 ≤ T - start.t := by linarith
  obtain ⟨η, η_pos, quiet⟩ := exists_quiet sound covered inRange rest_nonneg quiet
  have quiet := (eventually_of_draws quiet).self_of_nhdsWithin inRange
  obtain ⟨reach, within⟩ := inRange
  set S := T - start.t
  have low : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (i : start.alive) cause, ∀ s ∈ Icc 0 (S + η),
      excessOf draws (advance start s) i cause ≤ -(2 * γ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun cause => eventually_le_neg isCompact_Icc
      ((continuousOn_excessOf sound covered ⟨_, within⟩ i cause).mono Icc_subset_Ici_self)
      fun s s_mem => not_le.mp fun past => quiet s s_mem i ⟨cause, past⟩
  obtain ⟨γ, low, γ_pos⟩ := (low.and self_mem_nhdsWithin).exists
  obtain ⟨R₀, B, near⟩ := Leg.exists_near sound covered within (T := S + η) (by positivity) draws
    (lag := lag) (G := G) (D₁ := D₁) H_pos α_pos
  refine ⟨R₀, B, fun R R_ge V V_mem => ?_⟩
  obtain ⟨fits, margins, lands⟩ := near R R_ge
  obtain ⟨ρ, ρ_pos, lands⟩ := lands S ⟨rest_nonneg, by linarith⟩ V V_mem
  have δ_pos : 0 < min γ (min ρ η / 2) := by positivity
  filter_upwards [fits, margins γ γ_pos, lands, Moment.eventually_d_lt δ_pos,
    Moment.eventually_clock within δ_pos]
    with now fits margins lands ⟨_, d_lt⟩ clock leg first_eq sounds ends
  subst first_eq
  obtain ⟨alive, margins⟩ := margins
  have small := min_le_right γ (min ρ η / 2)
  have to_ρ := min_le_left ρ η
  have to_η := min_le_right ρ η
  have to_γ := min_le_left γ (min ρ η / 2)
  obtain ⟨early, late⟩ := abs_lt.mp clock
  change leg.first.state.t + leg.time ≤ T + leg.first.d at ends
  have lasts : leg.time ≤ S + η := by
    simp only [S]
    linarith
  refine ⟨fun i cause => ?_, fun ends => ?_, (fits leg rfl sounds lasts).1⟩
  · have off := (abs_le.mp (margins leg rfl sounds _ le_rfl lasts i cause)).2
    have negative := low ⟨i, alive ▸ i.2⟩ cause leg.time ⟨sounds.time_nonneg, lasts⟩
    change leg.excess draws leg.record.N i cause -
      excessOf draws (advance start leg.time) i cause ≤ γ at off
    linarith
  · have before := (abs_le.mp ends).1
    change -leg.first.d ≤ leg.first.state.t + leg.time - T at before
    refine lands leg rfl sounds lasts (abs_lt.mpr ⟨?_, ?_⟩) <;> simp only [S] <;> linarith

/-- Where no event comes, runs from near moments take none, end near, and are calm. -/
private theorem eventually_rest (inRange : ∃ reach, InRange limits reach start)
    (later : start.t ≤ T)
    (quiet : ∀ t ∈ Icc 0 (T - start.t), ∀ name, ¬ IsDueTo draws (advance start t) name) :
    ∃ B, ∀ᶠ R in atTop, ∀ V ∈ Moment.near limits (advance start (T - start.t)),
      ∀ᶠ now in Moment.near limits start, ∀ legs stop,
        Runs limits draws lag H R α D₁ T G now legs stop → legs.length = 1 ∧ stop ∈ V ∧
          ∀ leg ∈ legs, leg.record.IsCalm B := by
  obtain ⟨R₀, B, near⟩ := Leg.exists_rest_near sound covered H_pos α_pos inRange later quiet
    (lag := lag) (G := G) (D₁ := D₁)
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R R_ge V V_mem
  filter_upwards [near R R_ge V V_mem] with now near legs stop runs
  cases runs with
  | @rest _ leg sounds _ ends =>
    obtain ⟨-, lands, calm⟩ := near leg rfl sounds (by linarith [(abs_le.mp ends).2])
    exact ⟨rfl, lands ends, fun other mem => List.mem_singleton.mp mem ▸ calm⟩
  | @event _ leg _ _ sounds _ i cause due _ ended _ =>
    exact absurd due (not_le.mpr ((near leg rfl sounds ended).1 i cause))

/-- **A run finds the first event** at nearly the time at which it comes, if the state in which it
is due passes its events. A stretch that passes no event does not last until the time `T`, and where
one is due at its end, it ends near that state, for a cause that the cell has reached there. Its
size and what it leaves have a bound. -/
theorem Leg.exists_first_near (inRange : ∃ reach, InRange limits reach start)
    {t : ℝ} (t_nonneg : 0 ≤ t)
    (quiet : ∀ s ∈ Ico 0 t, ∀ name, ¬ IsDueTo draws (advance start s) name) {name : Name}
    (due : IsDueTo draws (advance start t) name) (passes : Passes draws (advance start t))
    (before : start.t + t < T) :
    ∃ R₀ G', ∀ R ≥ R₀, ∀ V ∈ Moment.near limits (advance start t),
      ∀ᶠ now in Moment.near limits start, now.state.alive = start.alive ∧
        ∀ leg : Leg model, leg.first = now → leg.IsSound limits lag H G R α D₁ →
          leg.IsQuiet draws → ¬ |leg.last.state.t - T| ≤ leg.first.d ∧
            ∀ i cause, -leg.first.d ≤ leg.excess draws leg.record.N i cause →
              leg.last ∈ V ∧ 0 ≤ excessOf draws (advance start t) i cause ∧
                leg.record.IsCalm G' ∧
                  (¬ model.isLone → leg.record.Leaves leg.first.o leg.first.d G') := by
  obtain ⟨cause₀, _, _, δ, δ_pos, past⟩ := passes name due
  let i₀ : start.alive := ⟨name, due.mem⟩
  let h : ℝ := min δ ((T - start.t - t) / 2)
  have gap : 0 < T - start.t - t := by linarith
  have h_pos : 0 < h := by positivity
  have h_le : h ≤ (T - start.t - t) / 2 := min_le_right _ _
  have continuous (i : start.alive) (cause) :=
    continuousOn_excessOf (draws := draws) sound covered inRange i cause
  obtain ⟨reach, within⟩ := inRange
  obtain ⟨R₀, G', near⟩ := Leg.exists_near sound covered within (T := t + h) (by positivity) draws
    (lag := lag) (G := G) (D₁ := D₁) H_pos α_pos
  refine ⟨R₀, G', fun R R_ge V V_mem => ?_⟩
  obtain ⟨leaves, margins, lands⟩ := near R R_ge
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
  filter_upwards [leaves, margins γ γ_pos, lands, Moment.eventually_d_lt (lt_min γ_pos κ_pos),
    Moment.eventually_clock within κ_pos] with now leaves margins lands ⟨_, d_lt⟩ clock
  obtain ⟨alive, margins⟩ := margins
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
    have less := passes n (Nat.ceil_pos.mpr (by positivity)) n_le (by linarith) j cause₀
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
    refine ⟨lands leg rfl sounds lasts (abs_lt.mpr ⟨by linarith, by linarith⟩), ?_,
      leaves leg rfl sounds lasts⟩
    by_contra! negative
    have := others j cause negative leg.time ⟨max_le time_nonneg (by linarith), short.le⟩
    linarith

/-- **Runs through events converge to a clean history.** Whatever holds near the end of a clean path
of the document holds of the ends of its runs, if they start from near moments: with fine grids,
short steps, and small errors, and from cells, concentrations, and clocks that are a little off.
They pass as many events. What the cells make of a reading greater than some `R` does not matter,
since none is. All of them are calm at one level `B`. -/
theorem Runs.eventually_near {n : ℕ} {stop : model.State}
    (inRange : ∃ reach, InRange limits reach start)
    (path : Path draws T True start n stop) :
    ∀ G, ∃ B, ∀ᶠ R in atTop, ∀ V ∈ Moment.near limits stop, ∀ᶠ now in Moment.near limits start,
      ∀ legs stop', Runs limits draws lag H R α D₁ T G now legs stop' →
        legs.length = n + 1 ∧ stop' ∈ V ∧
          ∀ leg ∈ legs, leg.record.IsCalm B := by
  intro G
  induction n generalizing start G with
  | zero =>
    cases path with
    | rest later quiet => exact eventually_rest sound covered H_pos α_pos inRange later quiet
  | succ n step =>
    cases path with
    | @event _ _ t name _ t_nonneg quiet due _ passes after =>
    obtain ⟨passes, before⟩ := passes trivial
    have here : Passes draws (advance start t) := (passes _ .none).1
    have within : ∃ reach, InRange limits reach (advance start t) := by
      obtain ⟨_, inRange⟩ := inRange
      exact inRange.advance sound covered t_nonneg
    have whole := Path.now sound covered within due ⟨passes, before⟩ after
    obtain ⟨R₀, G', first⟩ := Leg.exists_first_near sound covered H_pos α_pos inRange t_nonneg quiet
      due here before (lag := lag) (G := G) (D₁ := D₁)
    -- whichever cell comes first, runs from near what its event leaves end near
    have rests : ∃ B, ∀ᶠ R in atTop, ∀ i : (advance start t).alive,
        IsDueTo draws (advance start t) i → ∀ V ∈ Moment.near limits stop,
          ∀ᶠ now in Moment.near limits (leave draws (advance start t) i),
          ∀ legs stop', Runs limits draws lag H R α D₁ T (max G G') now legs stop' →
            legs.length = n + 1 ∧ stop' ∈ V ∧
              ∀ leg ∈ legs, leg.record.IsCalm B := by
      have each (i : (advance start t).alive) : ∃ B, ∀ᶠ R in atTop,
          IsDueTo draws (advance start t) i → ∀ V ∈ Moment.near limits stop,
            ∀ᶠ now in Moment.near limits (leave draws (advance start t) i),
            ∀ legs stop', Runs limits draws lag H R α D₁ T (max G G') now legs stop' →
              legs.length = n + 1 ∧ stop' ∈ V ∧
                ∀ leg ∈ legs, leg.record.IsCalm B := by
        by_cases due : IsDueTo draws (advance start t) i
        · obtain ⟨m, same, rest⟩ := whole.of_due sound covered within due
          obtain rfl : n = m := Nat.succ.inj same
          obtain ⟨_, within⟩ := within
          obtain ⟨B, near⟩ := step (within.leave due) rest (max G G')
          exact ⟨B, near.mono fun R near _ => near⟩
        · exact ⟨0, .of_forall fun _ now => absurd now due⟩
      choose B each using each
      refine ⟨∑ i, |B i|, (eventually_all.mpr each).mono fun R each i due V V_mem => ?_⟩
      refine (each i due V V_mem).mono fun now near legs stop' runs => ?_
      obtain ⟨count, ends, fits⟩ := near legs stop' runs
      exact ⟨count, ends, fun leg mem => (fits leg mem).mono ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)))⟩
    obtain ⟨B, rests⟩ := rests
    refine ⟨max G' B, ?_⟩
    filter_upwards [rests, eventually_ge_atTop R₀] with R rests R_ge V V_mem
    -- so do those that take an event near the state in which it is due
    have good : ∀ᶠ now in Moment.near limits (advance start t),
        ∀ (i : (advance start t).alive) (cause : model.Condition ⊕ model.names.Chance),
          0 ≤ excessOf draws (advance start t) i cause → ∀ here : ↑i ∈ now.state.alive,
            (∀ kind : model.Condition, cause = .inl kind → kind.Divides →
              2 * (now.state.cell ⟨i, here⟩).rest.r ≤ (now.state.cell ⟨i, here⟩).pressed.l) →
              ∀ legs stop', Runs limits draws lag H R α D₁ T (max G G')
                (now.leaving draws ⟨i, here⟩ cause) legs stop' → legs.length = n + 1 ∧ stop' ∈ V ∧
                  ∀ leg ∈ legs, leg.record.IsCalm B := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun cause => ?_
      by_cases past : 0 ≤ excessOf draws (advance start t) i cause
      · have due : IsDueTo draws (advance start t) i := ⟨cause, past⟩
        obtain ⟨cause', one, decided, _⟩ := here i due
        obtain rfl := one cause past
        have only (other) (different : other ≠ cause) :
            excessOf draws (advance start t) i other < 0 :=
          not_le.mp fun past => different (one other past)
        obtain ⟨_, within⟩ := within
        obtain ⟨_, left⟩ := within.leave due
        have near := rests i due V V_mem
        rw [leave_eq_leaveFor draws past only] at near
        exact (Moment.eventually_leaving draws within i (decided i rfl) past only near).mono
          fun now into _ here room => into here room
      · exact .of_forall fun _ now => absurd now past
    filter_upwards [first R R_ge _ good] with now first legs stop' runs
    obtain ⟨alive, first⟩ := first
    cases runs with
    | @rest _ leg sounds passes ends => exact absurd ends (first leg rfl sounds passes).1
    | @event _ leg _ others sounds passes i cause due room _ rest =>
      obtain ⟨near, past, fits, leaves⟩ := (first leg rfl sounds passes).2 i cause due
      have there := near ⟨i, alive ▸ i.2⟩ cause past i.2 room others stop' (rest _ (le_max_left _ _)
        fun among => (leaves among).mono (le_max_right _ _))
      refine ⟨congrArg (· + 1) there.1, there.2.1, fun other mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fits.mono (le_max_left _ _)
      · exact (there.2.2 other mem).mono (le_max_right _ _)

/-- **A run of the document through events ends near its solution.** Take a clean path of `n` events
and a run from its first state, whose concentrations begin near the signals by amount. If the errors
are small enough, the run takes `n` events too. It ends with cells of the same names, whose numbers
are within `ε` of those at the end of the path, and with concentrations that are within `ε` of the
signals by amount. -/
theorem Runs.exists_near {n : ℕ} {stop : model.State}
    (inRange : ∃ reach, InRange limits reach start)
    (path : Path draws T True start n stop) :
    ∃ R₀, ∀ R ≥ R₀, ∀ ε > 0, ∃ d₀ > 0, ∀ {now stop' : Moment model} {legs}, now.state = start →
      0 < now.d → now.d ≤ d₀ → |now.off start.c| ≤ d₀ →
        Runs limits draws lag H R α D₁ T G now legs stop' →
          legs.length = n + 1 ∧ stop'.state.alive = stop.alive ∧
          (∀ name (here : name ∈ stop'.state.alive) (there : name ∈ stop.alive) number,
            |numbersOf stop'.state.cell (⟨name, here⟩, number) -
              numbersOf stop.cell (⟨name, there⟩, number)| ≤ ε) ∧ |stop'.off stop.c| ≤ ε := by
  obtain ⟨_, near⟩ :=
    Runs.eventually_near sound covered H_pos α_pos (lag := lag) (D₁ := D₁) inRange path G
  obtain ⟨R₀, near⟩ := eventually_atTop.mp near
  refine ⟨R₀, fun R R_ge ε ε_pos => ?_⟩
  obtain ⟨_, ended⟩ := path.inRange sound covered inRange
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
    (holds same d_pos d_le off _ _ runs).imp id And.left⟩

end Ends

end MicroSimulator.Model

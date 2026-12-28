module

public import MicroSimulator.Convergence.Record /- Record -/
public import MicroSimulator.Convergence.SameRadii /- HasRadii -/
public import MicroSimulator.WellPosedness.Continuity.NearLeave /- tendsto_leaveFor -/

/-!
# The moments of a run

An event replaces the colony of a run by another, with other cells, so a run through events cannot
be held against one course of numbers. This module says what it is for a run to be near a state of
the model at one moment, in a way that events respect. A `Moment` of a run has a grid, the length of
a step, a size of the errors, a colony, and concentrations on the grid. The moments *near* a state
are a filter, `Moment.near`. In them the errors are small, the cells have the names and the radii of
those in the state and nearly their numbers and marks, the clock is nearly right, and the
concentrations are near the signals by amount.

An event of a given cause carries the moments near a state to those near what the event leaves of
it, `Moment.eventually_leaving`, if it is not on an edge and the cell has reached no other cause.
The radii have to be the same because the weights by which a cell reads a grid follow them. A cell
keeps its radius while it lives, daughters have that of their parent, and what is shed has that of
its strain, so they stay the same through every event, `Alike.HasRadii.leaveFor`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {reach : ℝ} {start : model.State}

/-! ### Radii -/

/-- **Two colonies have the same radii** if each cell that lives in both is as thick in the one as
in the other. -/
def SameRadii (state state' : model.State) : Prop :=
  ∀ name (here : name ∈ state.alive) (here' : name ∈ state'.alive),
    (state.cell ⟨name, here⟩).rest.r = (state'.cell ⟨name, here'⟩).rest.r

/-- A random event leaves a cell as thick as it is. -/
theorem r_struck (cell : model.names.Cell) (sort : model.names.Chance) (u : ℕ → unitInterval) :
    (model.struck cell sort u).rest.r = cell.rest.r := by
  cases sort <;> rfl

/-- A change of its mark leaves a cell as thick as it is. -/
theorem r_change {state : model.State} (i : state.alive) (mark : Mark model.names)
    (j : state.alive) : ((state.change i mark).cell j).rest.r = (state.cell j).rest.r := by
  by_cases own : j = i
  · subst own
    rw [State.cell_change_self]
  · rw [State.cell_change_of_ne _ _ _ own]

/-- After a random event every cell that was there is as thick as before, and one that is shed is as
thick as its strain states. -/
theorem r_chanceOf (draws : Draws model.names.Chance) {state : model.State} (i : state.alive)
    (sort : model.names.Chance) (j : (chanceOf draws state i sort).alive) :
    (∀ here : ↑j ∈ state.alive,
      ((chanceOf draws state i sort).cell j).rest.r = (state.cell ⟨j, here⟩).rest.r) ∧
    (↑j ∉ state.alive → ∃ m, sort = .shed m ∧
      ((chanceOf draws state i sort).cell j).rest.r = ((model.strain m).radius : ℚ)) := by
  have struck (j : state.alive) : ((state.strike i (struckOf draws state i sort)).cell j).rest.r =
      (state.cell j).rest.r := by
    by_cases own : j = i
    · subst own
      rw [State.cell_strike_self]
      exact r_struck _ _ _
    · rw [State.cell_strike_of_ne _ _ _ own]
  have round : ∀ born, bornOf draws state i sort = some born → ∃ m, sort = .shed m ∧
      born.rest.r = ((model.strain m).radius : ℚ) := by
    intro born born_eq
    unfold bornOf shedBy at born_eq
    cases sort with
    | shed m =>
      refine ⟨m, rfl, ?_⟩
      simp only at born_eq
      split_ifs at born_eq
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp born_eq
      exact r_particleRod model m x
    | _ => simp at born_eq
  unfold chanceOf at j ⊢
  revert j
  generalize bornOf draws state i sort = shed at round
  cases shed with
  | none => exact fun j => ⟨fun _ => struck j, fun gone => absurd j.2 gone⟩
  | some born =>
    refine fun j => ⟨fun here => ?_, fun new => ?_⟩
    · exact (congrArg (fun cell : model.names.Cell => cell.rest.r)
        (State.cell_shed_of_mem _ _ _ j here)).trans (struck ⟨j, here⟩)
    · obtain ⟨m, sort_eq, r_eq⟩ := round born rfl
      exact ⟨m, sort_eq, (congrArg (fun cell : model.names.Cell => cell.rest.r)
        (State.cell_shed_of_notMem _ _ _ j new).1).trans r_eq⟩

/-- **Colonies of the same radii have the same after an event** for the same cause, if the cell has
the room in both where it divides. -/
theorem Alike.HasRadii.leaveFor (draws : Draws model.names.Chance)
    {alike : Alike limits reach start} (same : alike.HasRadii) (i : start.alive)
    {cause : model.Condition ⊕ model.names.Chance}
    (rooms : ∀ kind : model.Condition, cause = .inl kind → kind.Divides →
      2 * (alike.cell i).rest.r ≤ (alike.cell i).pressed.l ∧
        2 * (start.cell i).rest.r ≤ (start.cell i).pressed.l) :
    SameRadii (Model.leaveFor draws alike.state i cause) (Model.leaveFor draws start i cause) := by
  intro name here here'
  cases cause with
  | inr sort =>
    have one := r_chanceOf draws (state := alike.state) i sort ⟨name, here⟩
    have two := r_chanceOf draws (state := start) i sort ⟨name, here'⟩
    by_cases before : name ∈ start.alive
    · exact (one.1 before).trans ((same ⟨name, before⟩).trans (two.1 before).symm)
    · obtain ⟨m, sort_eq, r_eq⟩ := one.2 before
      obtain ⟨m', sort_eq', r_eq'⟩ := two.2 before
      obtain rfl : m = m' := by simpa using sort_eq.symm.trans sort_eq'
      exact r_eq.trans r_eq'.symm
  | inl kind =>
    by_cases divides : kind.Divides
    · obtain ⟨room, room'⟩ := rooms kind rfl divides
      revert here here'
      rw [leaveFor_of_divides (state := alike.state) (i := i) draws divides room,
        leaveFor_of_divides draws divides room']
      intro here here'
      simp only [State.divide]
      split_ifs
      · exact same i
      · exact same i
      · exact same _
      · exact same i
    · by_cases dies : kind = .death
      · subst dies
        exact same _
      · revert here here'
        rw [leaveFor_of_changes (state := alike.state) (i := i) draws divides dies,
          leaveFor_of_changes draws divides dies]
        intro here here'
        have one := r_change (state := alike.state) i
          (model.changedMark (alike.cell i).mark (· = kind)) ⟨name, here⟩
        have two := r_change i (model.changedMark (start.cell i).mark (· = kind)) ⟨name, here'⟩
        exact one.trans ((same ⟨name, here⟩).trans two.symm)

/-! ### What the concentrations of a state do not touch -/

/-- A state in range stays so at another time and with other signals that have bounds. -/
theorem InRange.of_signals {state : model.State} (within : InRange limits reach state) (t : ℝ)
    {c : Fin model.names.signals → Lp ℝ 2 model.device.volume} (c_nonneg : ∀ k, 0 ≤ c k)
    (c_bounded : ∀ k, c k ∈ boundedFields model.device.volume) :
    InRange limits reach { state with t := t, c := c } where
  orderly := ⟨within.orderly.thick, within.orderly.pressed, within.orderly.waited_nonneg,
    within.orderly.apart⟩
  least_radius := within.least_radius
  greatest_radius := within.greatest_radius
  unpressed := within.unpressed
  species_nonneg := within.species_nonneg
  c_nonneg := c_nonneg
  c_bounded := c_bounded
  mark_mem := within.mark_mem
  place_le := within.place_le
  divisionLength_le := within.divisionLength_le
  anchor_le := within.anchor_le
  links_le := within.links_le
  biomass_le := within.biomass_le

/-- An event changes no signal, and what it leaves of the cells does not depend on them. -/
theorem leaveFor_of_signals (draws : Draws model.names.Chance) (state : model.State)
    (c : Fin model.names.signals → Lp ℝ 2 model.device.volume) (i : state.alive)
    (cause : model.Condition ⊕ model.names.Chance) :
    leaveFor draws { state with c := c } i cause =
      { leaveFor draws state i cause with c := c } := by
  cases cause with
  | inr sort =>
    change chanceOf _ _ _ _ = { chanceOf _ _ _ _ with c := c }
    unfold chanceOf
    change (bornOf draws state i sort).elim _ _ = _
    cases bornOf draws state i sort <;> rfl
  | inl kind =>
    by_cases dies : kind = .death
    · subst dies
      rfl
    by_cases divides : kind.Divides ∧ 2 * (state.cell i).rest.r ≤ (state.cell i).pressed.l
    · rw [leaveFor_of_divides (state := state) draws divides.1 divides.2]
      exact leaveFor_of_divides (state := { state with c := c }) (i := i) draws divides.1 divides.2
    · have stays (state' : model.State) (i' : state'.alive) (not : ¬ (kind.Divides ∧
          2 * (state'.cell i').rest.r ≤ (state'.cell i').pressed.l)) :
          leaveFor draws state' i' (.inl kind) =
            state'.change i' (model.changedMark (state'.cell i').mark (· = kind)) := by
        cases kind with
        | death => exact absurd rfl dies
        | _ => exact dite_eq_right not
      rw [stays state i divides]
      exact stays { state with c := c } i divides

/-- The signals of a state stay through an event. -/
theorem c_leaveFor (draws : Draws model.names.Chance) (state : model.State) (i : state.alive)
    (cause : model.Condition ⊕ model.names.Chance) :
    (leaveFor draws state i cause).c = state.c :=
  (congrArg State.c (leaveFor_of_signals draws state state.c i cause) :)

/-- An event takes no time. -/
theorem t_leaveFor (draws : Draws model.names.Chance) (state : model.State) (i : state.alive)
    (cause : model.Condition ⊕ model.names.Chance) :
    (leaveFor draws state i cause).t = state.t := by
  cases cause with
  | inr sort =>
    change (chanceOf draws state i sort).t = _
    unfold chanceOf
    cases bornOf draws state i sort <;> rfl
  | inl kind =>
    cases kind with
    | death => rfl
    | _ =>
      unfold leaveFor
      dsimp only
      split_ifs <;> rfl

/-! ### Moments -/

/-- **A moment of a run**: its grid, the length of its steps and how small its errors are, and the
colony and the concentrations that it has. Of the concentrations in the state nothing is meant,
since a run has its own. -/
structure Moment (model : Model) where
  /-- the grid -/
  g : FluidGrid ℝ
  /-- where it begins -/
  o : ℝ³
  /-- what lies behind the sides of its sites -/
  behind : g.FluidSite → Direction → Behind g.FluidSite ℕ
  /-- how small the errors are -/
  d : ℝ
  /-- the length of a step -/
  Δt : ℝ
  /-- the colony -/
  state : model.State
  /-- the concentrations -/
  c : Fin model.names.signals → g.FluidSite → ℝ
  /-- the levels in the reservoirs -/
  b : Fin model.names.signals → ℕ → ℝ

namespace Moment

/-- **How far the concentrations are from fields**, by amount. -/
noncomputable def off (now : Moment model)
    (c : Fin model.names.signals → Lp ℝ 2 model.device.volume) : ℝ :=
  ∑ k, now.g.off model.device now.o (now.c k) (now.b k) (c k)

/-- **The moment after an event.** -/
noncomputable def leaving (draws : Draws model.names.Chance) (now : Moment model)
    (i : now.state.alive) (cause : model.Condition ⊕ model.names.Chance) : Moment model :=
  { now with state := leaveFor draws now.state i cause }

/-- **The moments near a state**: those of runs with small errors whose cells have the names, nearly
the numbers, and the radii of those in the state, and whose concentrations are near its signals. -/
noncomputable def near (limits : model.Limits) (start : model.State) : Filter (Moment model) :=
  comap d (𝓝[>] 0) ⊓ (comap (fun now => { now.state with c := start.c })
    (𝓝[statesInRange limits] start) ⊓ (comap (off · start.c) (𝓝 0) ⊓
      𝓟 {now | SameRadii now.state start ∧ now.state ∈ statesInRange limits}))

/-- The colonies are in the range of the check. -/
theorem eventually_inRange : ∀ᶠ now in near limits start, now.state ∈ statesInRange limits := by
  have le : near limits start ≤
      𝓟 {now | SameRadii now.state start ∧ now.state ∈ statesInRange limits} :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  exact Filter.Eventually.mono (le (mem_principal_self _)) fun _ both => both.2

/-- The errors are small. -/
theorem eventually_d_lt {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ now in near limits start, 0 < now.d ∧ now.d < δ :=
  (tendsto_comap.mono_left inf_le_left).eventually (Ioo_mem_nhdsGT δ_pos)

/-- The concentrations are near. -/
theorem eventually_off_lt {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ now in near limits start, |now.off start.c| < δ := by
  have le : near limits start ≤ comap (off · start.c) (𝓝 0) :=
    inf_le_right.trans (inf_le_right.trans inf_le_left)
  have small := (tendsto_comap.mono_left le).eventually (Metric.ball_mem_nhds (0 : ℝ) δ_pos)
  exact small.mono fun now less => by simpa [Real.dist_eq] using less

/-- The cells have the radii of those in the state. -/
theorem eventually_sameRadii : ∀ᶠ now in near limits start, SameRadii now.state start := by
  have le : near limits start ≤
      𝓟 {now | SameRadii now.state start ∧ now.state ∈ statesInRange limits} :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  have both : ∀ᶠ now in near limits start, SameRadii now.state start ∧
      now.state ∈ statesInRange limits := le (mem_principal_self _)
  exact both.mono fun _ both => both.1

/-- **The colonies of near moments are alike**, and what holds of such colonies near the state holds
of them, whatever signals they carry. -/
theorem eventually_alike (inRange : InRange limits reach start)
    {P : Alike limits (reach + 1) start → Prop}
    (holds : ∀ᶠ alike in Alike.nearState limits (reach + 1) start, P alike) :
    ∀ᶠ now in near limits start, ∃ alike : Alike limits (reach + 1) start, P alike ∧
      alike.c = start.c ∧ alike.HasRadii ∧ now.state = { alike.state with c := now.state.c } := by
  have le : near limits start ≤ comap (fun now => { now.state with c := start.c })
      (𝓝[statesInRange limits] start) := inf_le_right.trans inf_le_left
  have le' : near limits start ≤
      𝓟 {now | SameRadii now.state start ∧ now.state ∈ statesInRange limits} :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  have image : Alike.state '' {alike | P alike} ∈ 𝓝[statesInRange limits] start :=
    Alike.nhdsWithin_le inRange (image_mem_map holds)
  filter_upwards [(tendsto_comap.mono_left le).eventually image, le' (mem_principal_self _)]
    with now ⟨alike, holds, same⟩ ⟨radii, _⟩
  rcases now with ⟨g, o, behind, d, Δt, ⟨t, alive, cell, c⟩, c', b⟩
  obtain ⟨rfl, rfl, cells, signals⟩ := State.mk.inj same
  obtain rfl := eq_of_heq cells
  exact ⟨alike, holds, signals, fun i => radii i i.2 i.2, rfl⟩

/-- The clock is near. -/
theorem eventually_clock (inRange : InRange limits reach start) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ now in near limits start, |now.state.t - start.t| < δ := by
  have clock := (Alike.tendsto_parts (limits := limits) (reach := reach + 1) (start := start)
    le_rfl).snd_nhds.fst_nhds
  filter_upwards [eventually_alike inRange (Metric.tendsto_nhds.mp clock δ δ_pos)]
    with now ⟨alike, less, _, _, same⟩
  rw [same]
  exact less

/-- **The colony of a near moment is one alike**, signals and all. Its cells have the radii of those
in the state, and have had as many random events, its clock and its numbers are near, and it has
whatever property near colonies alike have. -/
theorem eventually_exists_alike (inRange : InRange limits reach start)
    (wider : InRange limits (reach + 1) start) {P : Alike limits (reach + 1) start → Prop}
    (holds : ∀ᶠ alike in 𝓝 (Alike.self wider), P alike) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ now in near limits start, ∃ alike : Alike limits (reach + 1) start,
      now.state = alike.state ∧ P alike ∧ alike.HasRadii ∧ |alike.t - start.t| ≤ δ ∧
        ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ δ ∧
          ∀ i sort, (alike.cell i).chances sort = (start.cell i).chances sort := by
  obtain ⟨W, W_mem, inside⟩ := mem_nhds_induced _ _ _ |>.mp holds
  have parts := Alike.tendsto_parts (limits := limits) (reach := reach + 1) (start := start) le_rfl
  have close : ∀ᶠ alike in Alike.nearState limits (reach + 1) start,
      alike.coordinates ∈ W ∧ |alike.t - start.t| ≤ δ ∧
        ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ δ ∧
          ∀ i sort, (alike.cell i).chances sort = (start.cell i).chances sort := by
    have self := Alike.tendsto_self (F := Alike.nearState limits (reach + 1) start) le_rfl wider
    rw [nhds_induced, tendsto_comap_iff] at self
    filter_upwards [self W_mem, Metric.tendsto_nhds.mp parts.snd_nhds.fst_nhds δ δ_pos,
      Metric.tendsto_nhds.mp (Alike.tendsto_numbersOf (limits := limits) (reach := reach + 1)
        (start := start) le_rfl) δ δ_pos,
      eventually_all.mpr fun i => eventually_all.mpr
        ((Alike.tendsto_cell (limits := limits) (reach := reach + 1) le_rfl i).cell_chances)]
      with alike here clock numbers chances
    exact ⟨here, (Real.dist_eq _ _).symm.trans_le clock.le,
      (dist_eq_norm _ _).symm.trans_le numbers.le, chances⟩
  have le' : near limits start ≤
      𝓟 {now | SameRadii now.state start ∧ now.state ∈ statesInRange limits} :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  filter_upwards [eventually_alike inRange close, le' (mem_principal_self _)]
    with now ⟨alike, ⟨here, clock, numbers, chances⟩, _, radii, same⟩ ⟨_, _, within⟩
  let own : Alike limits (reach + 1) start :=
    ⟨alike.t, alike.cell, now.state.c, alike.strain_eq, alike.kept_eq,
      alike.inRange.of_signals _ within.c_nonneg within.c_bounded⟩
  exact ⟨own, same, inside (show own.coordinates ∈ W from here), radii, clock, numbers, chances⟩

/-- **Moments come near a state** if their errors get small, their colonies come near, have the
radii of its cells and are in range, and their concentrations come near its signals. -/
theorem tendsto_near {B : Type*} {l : Filter B} {f : B → Moment model}
    (small : Tendsto (fun b => (f b).d) l (𝓝[>] 0))
    (states : Tendsto (fun b => { (f b).state with c := start.c }) l (𝓝 start))
    (radii : ∀ᶠ b in l, SameRadii (f b).state start)
    (range : ∀ᶠ b in l, (f b).state ∈ statesInRange limits) (signals_nonneg : ∀ k, 0 ≤ start.c k)
    (signals_bounded : ∀ k, start.c k ∈ boundedFields model.device.volume)
    (signals : Tendsto (fun b => (f b).off start.c) l (𝓝 0)) : Tendsto f l (near limits start) := by
  exact tendsto_inf.mpr ⟨tendsto_comap_iff.mpr small, tendsto_inf.mpr ⟨tendsto_comap_iff.mpr
    (tendsto_nhdsWithin_iff.mpr ⟨states, range.mono fun b ⟨reach, within⟩ =>
      ⟨reach, within.of_signals _ signals_nonneg signals_bounded⟩⟩),
      tendsto_inf.mpr ⟨tendsto_comap_iff.mpr signals, tendsto_principal.mpr (radii.and range)⟩⟩⟩

/-- **The same moment by a clock that is further on.** -/
noncomputable def later (now : Moment model) (τ : ℝ) : Moment model :=
  { now with state := { now.state with t := now.state.t + τ } }

/-- **A clock that is further on by no more than the errors** leaves near moments near. -/
theorem eventually_later (inRange : InRange limits reach start) {V : Set (Moment model)}
    (V_mem : V ∈ near limits start) :
    ∀ᶠ now in near limits start, ∀ τ ∈ Icc 0 now.d, now.later τ ∈ V := by
  classical
  let l : Filter (Moment model × ℝ) :=
    comap Prod.fst (near limits start) ⊓ 𝓟 {p | p.2 ∈ Icc 0 p.1.d}
  suffices tendsto : Tendsto (fun p : Moment model × ℝ => p.1.later p.2) l (near limits start) by
    obtain ⟨W, W_mem, inside⟩ := mem_comap.mp (mem_inf_principal.mp (tendsto V_mem))
    exact mem_of_superset W_mem fun now now_mem τ τ_mem => inside (a := (now, τ)) now_mem τ_mem
  have first : Tendsto Prod.fst l (near limits start) := tendsto_comap.mono_left inf_le_left
  have short : ∀ᶠ p in l, p.2 ∈ Icc 0 p.1.d := mem_inf_of_right (mem_principal_self _)
  have radii_range : ∀ᶠ now in near limits start,
      SameRadii now.state start ∧ now.state ∈ statesInRange limits :=
    (inf_le_right.trans (inf_le_right.trans inf_le_right) : near limits start ≤ _)
      (mem_principal_self _)
  have alikes {P : Alike limits (reach + 1) start → Prop}
      (holds : ∀ᶠ alike in Alike.nearState limits (reach + 1) start, P alike) :=
    first.eventually (eventually_alike inRange holds)
  have small : Tendsto d (near limits start) (𝓝[>] 0) := tendsto_comap.mono_left inf_le_left
  have small : Tendsto (fun p : Moment model × ℝ => p.1.d) l (𝓝[>] 0) := small.comp first
  have signals : Tendsto (fun now => now.off start.c) (near limits start) (𝓝 0) :=
    tendsto_comap.mono_left (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have signals : Tendsto (fun p : Moment model × ℝ => p.1.off start.c) l (𝓝 0) :=
    signals.comp first
  let cell (i : start.alive) (p : Moment model × ℝ) : model.names.Cell :=
    if here : ↑i ∈ p.1.state.alive then p.1.state.cell ⟨i, here⟩ else start.cell i
  refine tendsto_near small ?_
    (first.eventually (radii_range.mono fun _ both => both.1))
    ((first.eventually radii_range).mono fun p ⟨_, reach, within⟩ =>
      ⟨reach, within.of_signals _ within.c_nonneg within.c_bounded⟩)
    inRange.c_nonneg inRange.c_bounded signals
  refine State.tendsto_of_names ?_ cell (fun i W W_mem => ?_)
    (fun i => .of_forall fun p here => ?_) ?_ tendsto_const_nhds
  · filter_upwards [alikes (P := fun _ => True) (.of_forall fun _ => trivial)]
      with p ⟨alike, _, _, _, same⟩
    change p.1.state.alive = _
    rw [same]
  · have near := Alike.tendsto_cell (limits := limits) (reach := reach + 1) le_rfl i
    refine mem_map.mpr ?_
    filter_upwards [alikes (near W_mem)] with p ⟨alike, inside, _, _, same⟩
    obtain ⟨⟨g, o, behind, d, Δt, state, c, b⟩, τ⟩ := p
    dsimp only at same
    obtain ⟨c', rfl⟩ : ∃ c', state = { alike.state with c := c' } := ⟨_, same⟩
    rw [mem_preimage, show cell i _ = alike.cell i from dite_eq_left i.2]
    exact inside
  · change ↑i ∈ p.1.state.alive at here
    have same : cell i p = p.1.state.cell ⟨i, here⟩ := dite_eq_left here
    exact same.symm
  · refine Metric.tendsto_nhds.mpr fun ε ε_pos => ?_
    filter_upwards [short, first.eventually (eventually_clock inRange (half_pos ε_pos)),
      first.eventually (eventually_d_lt (half_pos ε_pos))] with p ⟨τ_nonneg, τ_le⟩ clock ⟨_, d_lt⟩
    obtain ⟨one, two⟩ := abs_lt.mp clock
    change |p.1.state.t + p.2 - start.t| < ε
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **What holds near a state holds of the moments in it** whose errors are small enough and whose
concentrations are near enough to its signals. -/
theorem exists_of_near (inRange : ∃ reach, InRange limits reach start) {P : Moment model → Prop}
    (holds : ∀ᶠ now in near limits start, P now) :
    ∃ δ > 0, ∀ {now : Moment model}, now.state = start → 0 < now.d → now.d ≤ δ →
      |now.off start.c| ≤ δ → P now := by
  obtain ⟨A, A_mem, B, B_mem, inside⟩ := mem_inf_iff_superset.mp holds
  obtain ⟨C, C_mem, D, D_mem, inside'⟩ := mem_inf_iff_superset.mp B_mem
  obtain ⟨E, E_mem, F, F_mem, inside''⟩ := mem_inf_iff_superset.mp D_mem
  obtain ⟨A', A'_mem, A_le⟩ := mem_comap.mp A_mem
  obtain ⟨C', C'_mem, C_le⟩ := mem_comap.mp C_mem
  obtain ⟨E', E'_mem, E_le⟩ := mem_comap.mp E_mem
  obtain ⟨δ, δ_pos, small⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp A'_mem
  obtain ⟨δ', δ'_pos, close⟩ := Metric.mem_nhds_iff.mp E'_mem
  have δ_pos : 0 < δ := δ_pos
  refine ⟨min δ (δ' / 2), by positivity, fun {now} same d_pos d_le off => ?_⟩
  refine inside ⟨A_le (small ⟨d_pos, d_le.trans (min_le_left _ _)⟩), inside' ⟨C_le ?_,
    inside'' ⟨E_le (close ?_), F_mem ⟨?_, ?_⟩⟩⟩⟩
  · rw [mem_preimage, same]
    exact mem_of_mem_nhdsWithin inRange C'_mem
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith [off.trans (min_le_right δ (δ' / 2))]
  · rw [same]
    exact fun _ _ _ => rfl
  · rw [same]
    exact inRange

/-- **An event carries near moments to near ones**, if it is not on an edge and the cell is due for
one cause alone. A cell that divides needs the room. -/
theorem eventually_leaving (draws : Draws model.names.Chance) (inRange : InRange limits reach start)
    (i : start.alive) {cause : model.Condition ⊕ model.names.Chance}
    (decided : ¬ IsOnEdge draws start i cause) (past : 0 ≤ excessOf draws start i cause)
    (only : ∀ other ≠ cause, excessOf draws start i other < 0) {V : Set (Moment model)}
    (V_mem : V ∈ near limits (leaveFor draws start i cause)) :
    ∀ᶠ now in near limits start, ∀ here : ↑i ∈ now.state.alive,
      (∀ kind : model.Condition, cause = .inl kind → kind.Divides →
        2 * (now.state.cell ⟨i, here⟩).rest.r ≤ (now.state.cell ⟨i, here⟩).pressed.l) →
      now.leaving draws ⟨i, here⟩ cause ∈ V := by
  classical
  let room (state : model.State) (here : ↑i ∈ state.alive) : Prop :=
    ∀ kind : model.Condition, cause = .inl kind → kind.Divides →
      2 * (state.cell ⟨i, here⟩).rest.r ≤ (state.cell ⟨i, here⟩).pressed.l
  let ready : Set (Moment model) := {now | ∃ here : ↑i ∈ now.state.alive, room now.state here ∧
    (now.leaving draws ⟨i, here⟩ cause).state ∈ statesInRange limits}
  let f (now : Moment model) : Moment model :=
    if here : ↑i ∈ now.state.alive then now.leaving draws ⟨i, here⟩ cause else now
  have room' : room start i.2 := fun kind same divides =>
    room_of_margin divides (by subst same; exact past)
  have c_eq := c_leaveFor draws start i cause
  suffices tendsto : Tendsto f (near limits start ⊓ 𝓟 ready)
      (near limits (leaveFor draws start i cause)) by
    filter_upwards [eventually_inf_principal.mp (tendsto V_mem), eventually_inRange]
      with now into ⟨_, range⟩ here room
    have inside : f now ∈ V := into ⟨here, room, range.leaveFor draws _ cause⟩
    rwa [show f now = _ from dite_eq_left here] at inside
  have left : near limits start ⊓ 𝓟 ready ≤ near limits start := inf_le_left
  have ready_mem : ∀ᶠ now in near limits start ⊓ 𝓟 ready, now ∈ ready :=
    mem_inf_of_right (mem_principal_self _)
  refine tendsto_near ?_ ?_ ?_ ?_ (fun k => c_eq ▸ inRange.c_nonneg k)
    (fun k => c_eq ▸ inRange.c_bounded k) ?_
  · refine Tendsto.congr' (ready_mem.mono fun now ⟨here, _⟩ => ?_)
      (tendsto_comap.mono_left (left.trans inf_le_left))
    exact (congrArg d (show f now = _ from dite_eq_left here)).symm
  · intro W W_mem
    let F := Alike.nearState limits (reach + 1) start ⊓
      𝓟 {alike | room alike.state i.2}
    have leaves : Tendsto (fun alike => leaveFor draws alike.state i cause) F
        (𝓝 (leaveFor draws start i cause)) :=
      tendsto_leaveFor draws inf_le_left i decided past only fun kind same divides =>
        mem_inf_of_right (mem_principal.mpr fun alike roomy => roomy kind same divides)
    have alikes :=
      (eventually_alike inRange (eventually_inf_principal.mp (leaves W_mem))).filter_mono
      left
    refine mem_map.mpr ?_
    filter_upwards [alikes, ready_mem] with now ⟨alike, into, signals, _, same⟩ ⟨here, roomy, _⟩
    rw [mem_preimage, show f now = _ from dite_eq_left here, c_eq, ← signals]
    rcases now with ⟨g, o, behind, d, Δt, state, c, b⟩
    dsimp only at same here roomy ⊢
    obtain ⟨c', rfl⟩ : ∃ c', state = { alike.state with c := c' } := ⟨_, same⟩
    have inside : leaveFor draws alike.state i cause ∈ W := into roomy
    change { leaveFor draws { alike.state with c := c' } i cause with c := alike.c } ∈ W
    rw [leaveFor_of_signals draws alike.state c' i cause]
    have own := c_leaveFor draws alike.state i cause
    change (leaveFor draws alike.state i cause).c = alike.c at own
    rw [← own]
    exact inside
  · have alikes := (eventually_alike inRange (P := fun _ => True)
      (.of_forall fun _ => trivial)).filter_mono left
    filter_upwards [alikes, ready_mem] with now ⟨alike, _, _, radii, same⟩ ⟨here, roomy, _⟩
    rw [show f now = _ from dite_eq_left here]
    rcases now with ⟨g, o, behind, d, Δt, state, c, b⟩
    dsimp only at same here roomy ⊢
    obtain ⟨c', rfl⟩ : ∃ c', state = { alike.state with c := c' } := ⟨_, same⟩
    change SameRadii (leaveFor draws { alike.state with c := c' } i cause) _
    rw [leaveFor_of_signals draws alike.state c' i cause]
    exact radii.leaveFor draws i fun kind same divides =>
      ⟨roomy kind same divides, room' kind same divides⟩
  · exact ready_mem.mono fun now ⟨here, _, range⟩ => by
      rwa [show f now = _ from dite_eq_left here]
  · refine Tendsto.congr' (ready_mem.mono fun now ⟨here, _⟩ => ?_)
      (tendsto_comap.mono_left (left.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))
    change _ = (f now).off _
    rw [show f now = _ from dite_eq_left here, c_eq]
    rfl

end Moment

end MicroSimulator.Model

module

public import MicroSimulator.WellPosedness.Boundedness.Levels /- exists_level_le -/
public import Mathlib.Combinatorics.Enumerative.DoubleCounting /- card_le_card_of_forall_… -/

/-!
# How many particles a colony sheds

A colony that sheds matrix grows by it: each particle has a biomass, and the reach of the colony
grows in proportion, `Model.reachAfter`. So the number of particles needs a bound, and this file
finds one in terms of what `Model.production` says of the colony, `Model.exists_shed_le`.

Only the cells of some lines shed, and nothing that is shed does. By `Lineage` such a cell has at
most `M` divisions behind it, so these cells have finitely many names. How long a cell has waited
to shed is carried along its line: it rises between events with the rate at which the cell sheds,
an event ends a wait, and a daughter begins anew. So `Model.exists_level_le` bounds it by a multiple
of what the run has made of the reach. By the strong law of large numbers a cell that has shed `n`
particles has waited for at least `c n - E`, and `n` is bounded with the wait.

It remains that no event is counted twice. An event is known by the name of its cell, its sort, and
how many of that sort the cell has had before. A cell has had one more of them afterwards, and once
it is gone no other cell gets its name, `Model.HasHad`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} {limits : model.Limits} {draws : Draws model.names.Chance}

/-! ### An event happens once -/

/-- **The cell with a name has had its random event** of a sort and a number: if it lives it has had
more of them, and if a living cell is the one from which it descends, this is through what that one
has shed. -/
def HasHad (state : model.State) (name : Name) (sort : model.names.Chance) (count : ℕ) : Prop :=
  ∀ i : state.alive, (name = i → count < (state.cell i).chances sort) ∧
    ∀ k rest, name = (i : Name) ++ k :: rest → ∃ sort', ∃ count' < (state.cell i).chances sort',
      k = Name.shedNumber (Encodable.encode sort') count'

/-- **What an event does to the names**: a cell is there from before and has had no fewer random
events, or its name is that of the cell of the event with one number more, which none of the
particles has that this one had shed. -/
theorem names_after {now : model.Posture} {r₀ : ℝ} (orderly : now.IsOrderly r₀) {i : now.alive}
    (due : model.events.IsDue draws now i) (j : (model.events.after draws now i).alive) :
    (∃ alive : ↑j ∈ now.alive, ∀ sort, (now.cell ⟨j, alive⟩).chances sort ≤
        ((model.events.after draws now i).cell j).chances sort) ∨
      ∃ k, (j : Name) = (i : Name) ++ [k] ∧ ∀ sort, ∀ count < (now.cell i).chances sort,
        k ≠ Name.shedNumber (Encodable.encode sort) count := by
  revert j
  rcases after_cases due with ⟨_, after_eq⟩ | ⟨_, sort, _, after_eq⟩ <;> rw [after_eq]
  · intro j
    rcases jump_cases (orderly.pressed i) (draws.ofDivision i) j with
      ⟨alive, same⟩ | ⟨own, same⟩ | ⟨second, daughter⟩
    · exact .inl ⟨alive, fun _ => by rw [same]⟩
    · have alive : ↑j ∈ now.alive := by
        rw [own]
        exact i.2
      refine .inl ⟨alive, fun _ => ?_⟩
      have eq : (⟨j, alive⟩ : now.alive) = i := Subtype.ext own
      rw [same, eq]
    · exact .inr ⟨second.toNat, daughter.name_eq, fun _ _ _ => Name.toNat_ne_shedNumber _ _ _⟩
  · have struck := model.isStruck_struck (now.cell i) sort (draws.ofChance i (now.cell i) sort)
    have strikes := State.chances_le_strike (state := now.toState) struck
    rcases model.chance_cases now i sort (draws.ofChance i (now.cell i) sort) with
      eq | ⟨m, x, _, _, eq⟩ <;> rw [eq]
    · exact fun j => .inl ⟨j.2, strikes j⟩
    · intro j
      by_cases before : ↑j ∈ now.alive
      · refine .inl ⟨before, fun other => ?_⟩
        rw [now.toState.cell_shed_of_mem i _ j before]
        exact strikes ⟨j, before⟩ other
      · refine .inr ⟨_, (now.toState.cell_shed_of_notMem i _ j before).2,
          fun other count less same => ?_⟩
        obtain ⟨sort_eq, count_eq⟩ := Name.shedNumber_inj.mp same
        cases Encodable.encode_injective sort_eq
        omega

/-- What a cell has had, it has had after an event too. -/
theorem HasHad.after {now : model.Posture} {r₀ : ℝ} (orderly : now.IsOrderly r₀) {i : now.alive}
    (due : model.events.IsDue draws now i) {name : Name} {sort : model.names.Chance} {count : ℕ}
    (had : HasHad now.toState name sort count) :
    HasHad (model.events.after draws now i) name sort count := by
  intro j
  rcases names_after orderly due j with ⟨alive, more⟩ | ⟨k, name_eq, new⟩
  · refine ⟨fun own => ((had ⟨j, alive⟩).1 own).trans_le (more sort), fun k rest descends => ?_⟩
    obtain ⟨sort', count', less, same⟩ := (had ⟨j, alive⟩).2 k rest descends
    exact ⟨sort', count', less.trans_le (more sort'), same⟩
  · refine ⟨fun own => ?_, fun k' rest descends => ?_⟩
    · obtain ⟨sort', count', less, same⟩ := (had i).2 k [] (own.trans name_eq)
      exact absurd same (new sort' count' less)
    · obtain ⟨sort', count', less, same⟩ := (had i).2 k (k' :: rest) (by
        rw [descends, name_eq, List.append_assoc]
        rfl)
      exact absurd same (new sort' count' less)

/-- **After its random event a cell has had it.** -/
theorem hasHad_chance {now : model.Posture} {r₀ : ℝ} (orderly : now.IsOrderly r₀) {i : now.alive}
    (due : model.events.IsDue draws now i) {sort : model.names.Chance}
    (more : ∀ j : (model.events.after draws now i).alive, (j : Name) = i →
      (now.cell i).chances sort < ((model.events.after draws now i).cell j).chances sort) :
    HasHad (model.events.after draws now i) i sort ((now.cell i).chances sort) := by
  intro j
  refine ⟨fun own => more j own.symm, fun k rest descends => ?_⟩
  rcases names_after orderly due j with ⟨alive, fewer⟩ | ⟨k', name_eq, _⟩
  · obtain ⟨sort', count', less, same⟩ := orderly.apart ⟨j, alive⟩ i k rest descends
    exact ⟨sort', count', less.trans_le (fewer sort'), same⟩
  · have := congrArg List.length (name_eq ▸ descends)
    simp at this

variable {start : model.State} {N : ℕ} {stretch : ℕ → model.Stretch} {reach : ℝ}

/-- What a cell has had, it has had at the end of a stretch if it had at its start. -/
theorem HasHad.stop {stretch : model.Stretch} (length_nonneg : 0 ≤ stretch.length)
    (solves : model.coupled.IsSolution stretch.length stretch.start stretch.motion) {name : Name}
    {sort : model.names.Chance} {count : ℕ} (had : HasHad stretch.start name sort count) :
    HasHad stretch.stop name sort count := by
  intro (i : stretch.start.alive)
  have same : (stretch.stop.cell i).chances = (stretch.start.cell i).chances :=
    solves.chances _ ⟨length_nonneg, le_rfl⟩ i
  rw [same]
  exact had i

/-- **What a cell has had, it has had for the rest of a run.** -/
theorem HasHad.run (sound : model.isSound) (run : model.coupled.IsJoined draws start N stretch)
    (inRange : InRange limits reach start) {name : Name} {sort : model.names.Chance} {count : ℕ}
    {j k : ℕ} (le : j ≤ k) (k_le : k ≤ N) (had : HasHad (stretch j).start name sort count) :
    HasHad (stretch k).stop name sort count := by
  induction k, le using Nat.le_induction with
  | base => exact had.stop (run.length_nonneg _ k_le) (run.solves _ k_le)
  | succ k _ ih =>
    have k_le' := (Nat.lt_of_succ_le k_le).le
    refine HasHad.stop (run.length_nonneg _ k_le) (run.solves _ k_le) ?_
    obtain ⟨i, next, start_eq⟩ := run.jumps k (Nat.lt_of_succ_le k_le)
    rw [start_eq]
    exact (ih k_le').after (inRange_run_at sound run inRange k_le'
      ⟨run.length_nonneg k k_le', le_rfl⟩).orderly next.1

/-! ### What adds biomass at an event -/

/-- **Only a cell that sheds adds biomass at an event.** It adds that of one particle, its wait was
over, and it has had the event afterwards. -/
theorem shed_of_biomass_lt {now : model.Posture} (within : InRange limits reach now.toState)
    {i : now.alive} (due : model.events.IsDue draws now i)
    (more : now.biomass < (model.events.after draws now i).biomass) :
    ∃ m, model.shedsNow (now.cell i).mark.strain ∧
      draws.waitsBefore i (.shed m) ((now.cell i).chances (.shed m) + 1) ≤
        draws.waitsBefore i (.shed m) ((now.cell i).chances (.shed m)) +
          (now.cell i).waited (.shed m) ∧
      HasHad (model.events.after draws now i) i (.shed m) ((now.cell i).chances (.shed m)) ∧
      (model.events.after draws now i).biomass ≤
        now.biomass + 2 * Real.pi * |limits.thickest| ^ 3 := by
  have orderly := within.orderly
  rcases after_cases due with ⟨_, after_eq⟩ | ⟨_, sort, long, after_eq⟩
  · rw [after_eq] at more
    exact absurd (jump_biomass_le orderly i _) (not_le.mpr more)
  have struck := model.isStruck_struck (now.cell i) sort (draws.ofChance i (now.cell i) sort)
  cases sheds : model.shedBy (now.cell i) sort (draws.ofChance i (now.cell i) sort) with
  | none =>
    rw [after_eq, Model.chance, sheds] at more
    exact absurd (State.biomass_strike struck).le (not_le.mpr more)
  | some born =>
    obtain ⟨m, x, rfl, states, _, rfl⟩ := model.exists_of_shedBy sheds
    have new := orderly.shed_notMem i (.shed m)
    have shed_eq := after_eq
    rw [Model.chance, sheds] at shed_eq
    change _ = now.toState.shed i _ _ _ at shed_eq
    refine ⟨m, decide_eq_true ⟨m, states⟩, Draws.waitsBefore_succ_le long,
      hasHad_chance orderly due ?_, ?_⟩
    · rw [shed_eq]
      intro j own
      have before : ↑j ∈ now.alive := by
        rw [own]
        exact i.2
      have eq : (⟨j, before⟩ : now.alive) = i := Subtype.ext own
      have cell_eq := (now.toState.cell_shed_of_mem i (model.struck (now.cell i) (.shed m)
        (draws.ofChance i (now.cell i) (.shed m))) (born := model.particle m x
          (draws.ofChance i (now.cell i) (.shed m))) j before).trans
            ((congrArg _ eq).trans (now.toState.cell_strike_self i _))
      rw [cell_eq, struck.chances_eq]
      simp [Cell.struck]
    · rw [shed_eq, State.biomass_shed struck new]
      refine add_le_add le_rfl ?_
      have thick := limits.radius_le_thickest m
      have r_pos : (0 : ℝ) < ((model.strain m).radius : ℚ) :=
        Rat.cast_pos.mpr (model.strain m).radius.2
      change (model.particleRod m x).B ≤ _
      unfold Rod.B
      rw [model.l_particleRod, model.r_particleRod]
      have cube := pow_le_pow_left₀ r_pos.le thick 3
      nlinarith [Real.pi_pos]

/-! ### The particles of a run -/

/-- **The cells that shed have finitely many names, and what they shed is bounded** by a start and a
multiple of what the run has made of its reach. -/
theorem exists_shed_le (sound : model.isSound) (covered : model.coversDevice)
    (endless : draws.IsEndless) (inRange : InRange limits reach start) (T : ℝ) (K : ℝ) :
    ∃ (family : Finset Name) (A C : ℝ), 0 ≤ A ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (stretch : ℕ → model.Stretch), model.coupled.IsJoined draws start N stretch →
        beginning (fun j => (stretch j).length) (N + 1) ≤ T →
        (∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ w ∈ model.feeders .colony,
          w ∉ model.loop .colony → piece limits reach stretch j t w ≤ K) →
        (∀ j ≤ N, ∀ i : (stretch j).stop.alive,
          model.shedsNow ((stretch j).stop.cell i).mark.strain → (i : Name) ∈ family) ∧
        ∀ j ≤ N, shedOver stretch j ≤ A + C * madeOf limits reach stretch .colony j 0 := by
  classical
  obtain ⟨c, c_pos, fast⟩ := endless.exists_le
  choose E events_le using fast
  choose C' C'_nonneg waits using fun m => exists_waited_shed_le limits sound covered m K
  obtain ⟨M, below⟩ := exists_level_le (draws := draws) sound covered inRange T .colony K
    (fun n => model.sheds n) (fun n _ t t_mem => List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨n, List.mem_finRange n,
        List.mem_map_of_mem (f := (· + of .colony)) t_mem⟩)))
    (fun s other becomes => by rw [sheds_of_becomes sound becomes])
  set cells : Set Name := range fun i : start.alive => (i : Name)
  have family_finite : (⋃ m ∈ Finset.range (M + 1), descendants cells m).Finite :=
    (Finset.range (M + 1)).finite_toSet.biUnion
      fun m _ => finite_descendants (finite_range _) m
  set family := family_finite.toFinset
  -- how long a cell has waited, as a level
  let level (m : Fin model.names.strains) (name : Name) (cell : model.names.Cell) : ℝ :=
    draws.waitsBefore name (.shed m) (cell.chances (.shed m)) + cell.waited (.shed m)
  have waitsBefore_nonneg (name) (sort : model.names.Chance) (n) :
      0 ≤ draws.waitsBefore name sort n :=
    Finset.sum_nonneg fun _ _ => (endless.wait_pos _).le
  have carries m : Carries limits draws cells M (fun n => model.sheds n) (level m) 1 0 := by
    refine ⟨le_rfl, le_rfl, fun _ _ _ _ => le_rfl, ?_, ?_, ?_⟩
    · intro _ now within i daughter _ name is_daughter _
      have zero : level m name daughter = 0 := by
        simp [level, is_daughter.chances_eq, is_daughter.waited_eq, Draws.waitsBefore]
      rw [zero, one_mul, add_zero]
      exact add_nonneg (waitsBefore_nonneg _ _ _) (within.orderly.waited_nonneg i _)
    · intro _ now within i daughter _ name is_daughter _
      have zero : level m name daughter = 0 := by
        simp [level, is_daughter.chances_eq, is_daughter.waited_eq, Draws.waitsBefore]
      rw [zero]
      exact add_nonneg (waitsBefore_nonneg _ _ _) (within.orderly.waited_nonneg i _)
    · intro _ now _ i sort u long
      have struck := model.isStruck_struck (now.cell i) sort u
      simp only [level, struck.chances_eq, struck.waited_eq, Cell.struck]
      by_cases same : (.shed m : model.names.Chance) = sort
      · subst same
        rwa [Function.update_self, Function.update_self, add_zero]
      · rw [Function.update_of_ne same, Function.update_of_ne same]
  have begins m : BeginsBelow (fun n => model.sheds n) (level m) 0 := fun _ other sheds => by
    have matrix := matrix_of_shedding sound sheds
    simp only [isMatrix, Bool.and_eq_true] at matrix
    refine ⟨by simpa using matrix.1.1.1.1, fun name x u => le_of_eq ?_⟩
    simp [level, particle, foundedCell, Draws.waitsBefore]
  set A₁ := ∑ m, ∑ i : start.alive, |level m i (start.cell i)|
  set C₁ := ∑ m, C' m
  have A₁_nonneg : 0 ≤ A₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have C₁_nonneg : 0 ≤ C₁ := Finset.sum_nonneg fun m _ => C'_nonneg m
  set V := ∑ name ∈ family, ∑ m, |E name (.shed m)|
  have V_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B₁ := 2 * Real.pi * |limits.thickest| ^ 3
  have B₁_nonneg : 0 ≤ B₁ := by positivity
  set S : ℝ := family.card * model.names.strains
  have S_nonneg : 0 ≤ S := by positivity
  refine ⟨family, S * ((A₁ + V) / c + 1) * B₁, S * (C₁ / c) * B₁, by positivity, by positivity,
    fun N stretch run short outside => ?_⟩
  have all m := below (level m) A₁ (C' m) 1 0 A₁_nonneg (C'_nonneg m)
    (fun i => (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun i : start.alive => |level m i (start.cell i)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum
          (f := fun m => ∑ i : start.alive, |level m i (start.cell i)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ m))))
    (fun s other sheds => (begins m s other sheds).imp_right fun low name x u =>
      (low name x u).trans A₁_nonneg)
    (fun T reach start motion solves inRange within t t_mem i => by
      have waits := waits m T reach start motion solves inRange within t t_mem i
      simp only [level]
      rw [solves.chances t t_mem i]
      linarith)
    (carries m) N stretch run short outside
  have last {j} (j_le : j ≤ N) : (stretch j).length ∈ Icc 0 (stretch j).length :=
    ⟨run.length_nonneg j j_le, le_rfl⟩
  have named : ∀ j ≤ N, ∀ i : (stretch j).stop.alive,
      model.shedsNow ((stretch j).stop.cell i).mark.strain → (i : Name) ∈ family := by
    intro j j_le i sheds
    have m : Fin model.names.strains := ((stretch j).stop.cell i).mark.strain
    obtain ⟨n, n_le, line⟩ := (all m j j_le _ (last j_le) i).1 (sheds_of_shedsNow sound sheds)
    exact family_finite.mem_toFinset.mpr
      (mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le n_le)) line)
  refine ⟨named, fun j j_le => ?_⟩
  set R := madeOf limits reach stretch .colony j 0
  have R_nonneg : 0 ≤ R :=
    madeOf_nonneg sound run inRange .colony j_le ⟨le_rfl, run.length_nonneg j j_le⟩
  set X := (A₁ + C₁ * R + V) / c
  have X_nonneg : 0 ≤ X := by positivity
  -- each event that adds biomass is known by a name, a strain, and a number
  let adds (k : ℕ) : Prop := (stretch k).stop.biomass < (stretch (k + 1)).start.biomass
  have events : ∀ k, k < j → adds k → ∃ key : Name × Fin model.names.strains × ℕ,
      key ∈ family ×ˢ Finset.univ ×ˢ Finset.range ⌈X⌉₊ ∧
      HasHad (stretch (k + 1)).start key.1 (.shed key.2.1) key.2.2 ∧
      (∃ i : (stretch k).stop.alive, key.1 = i ∧
        key.2.2 = ((stretch k).stop.cell i).chances (.shed key.2.1)) ∧
      (stretch (k + 1)).start.biomass ≤ (stretch k).stop.biomass + B₁ := by
    intro k k_lt more
    have k_lt' := k_lt.trans_le j_le
    obtain ⟨i, next, start_eq⟩ := run.jumps k k_lt'
    have within := inRange_run_at sound run inRange k_lt'.le (last k_lt'.le)
    simp only [adds] at more
    rw [start_eq] at more ⊢
    obtain ⟨m, sheds, long, had, less⟩ := shed_of_biomass_lt within next.1 more
    have mem := named k k_lt'.le i sheds
    refine ⟨(i, m, _), ?_, had, ⟨i, rfl, rfl⟩, less⟩
    refine Finset.mem_product.mpr ⟨mem, Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_range.mpr (Nat.lt_ceil.mpr ?_)⟩⟩
    have waited := (all m k k_lt'.le _ (last k_lt'.le) i).2
    rw [one_pow, one_mul, mul_zero, add_zero] at waited
    have made_le : madeOf limits reach stretch .colony k (stretch k).length ≤ R := by
      have eq : madeOf limits reach stretch .colony k (stretch k).length =
        madeOf limits reach stretch .colony (k + 1) 0 := made_length _ k
      rw [eq]
      exact madeOf_mono sound run inRange .colony k_lt j_le
    have made_le' : C' m * madeOf limits reach stretch .colony k (stretch k).length ≤ C₁ * R :=
      mul_le_mul (Finset.single_le_sum (fun m _ => C'_nonneg m) (Finset.mem_univ m)) made_le
        (madeOf_nonneg sound run inRange .colony k_lt'.le (last k_lt'.le)) C₁_nonneg
    have few := events_le i (.shed m) (((stretch k).stop.cell i).chances (.shed m) + 1)
    have E_le : E i (.shed m) ≤ V := (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun m => |E i (.shed m)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m)).trans
        (Finset.single_le_sum (f := fun name => ∑ m, |E name (.shed m)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) mem))
    rw [lt_div_iff₀' c_pos]
    change c * (((stretch k).stop.cell i).chances (.shed m) : ℝ) < _
    push_cast at few
    have waited' : draws.waitsBefore i (.shed m) (((stretch k).stop.cell i).chances (.shed m)) +
        ((stretch k).stop.cell i).waited (.shed m) ≤ _ := waited
    have long' : draws.waitsBefore i (.shed m)
        (((stretch k).stop.cell i).chances (.shed m) + 1) ≤
      draws.waitsBefore i (.shed m) (((stretch k).stop.cell i).chances (.shed m)) +
        ((stretch k).stop.cell i).waited (.shed m) := long
    linarith
  set J := (Finset.range j).filter adds
  have J_mem {k} (k_mem : k ∈ J) : k < j ∧ adds k :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp k_mem).1, (Finset.mem_filter.mp k_mem).2⟩
  -- the event of a stretch has a key
  let has (k : ℕ) (key : Name × Fin model.names.strains × ℕ) : Prop :=
    HasHad (stretch (k + 1)).start key.1 (.shed key.2.1) key.2.2 ∧
      ∃ i : (stretch k).stop.alive, key.1 = i ∧
        key.2.2 = ((stretch k).stop.cell i).chances (.shed key.2.1)
  -- a later one has another
  have later {a b : ℕ} (b_mem : b ∈ J) (less : a < b) {key} (one : has a key) :
      ¬ has b key := by
    intro two
    have b_lt := (J_mem b_mem).1
    have still := one.1.run sound run inRange less (b_lt.le.trans j_le)
    obtain ⟨i, name_eq, count_eq⟩ := two.2
    exact absurd count_eq (((still i).1 name_eq).ne)
  have card_le := Finset.card_le_card_of_forall_subsingleton has
    (s := J) (t := family ×ˢ Finset.univ ×ˢ Finset.range ⌈X⌉₊) (fun k k_mem => by
      obtain ⟨key, key_mem, had, own, _⟩ := events k (J_mem k_mem).1 (J_mem k_mem).2
      exact ⟨key, key_mem, had, own⟩) (fun key _ a ⟨a_mem, one⟩ b ⟨b_mem, two⟩ => by
      rcases lt_trichotomy a b with less | eq | less
      exacts [absurd two (later b_mem less one), eq, absurd one (later a_mem less two)])
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_range] at card_le
  have total_le : shedOver stretch j ≤ J.card * B₁ := by
    unfold shedOver
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_le_sum fun k k_mem => ?_
    split_ifs with more
    · obtain ⟨_, _, _, _, less⟩ := events k (Finset.mem_range.mp k_mem) more
      exact max_le (by linarith) B₁_nonneg
    · exact max_le (sub_nonpos.mpr (not_lt.mp more)) le_rfl
  have cards : (J.card : ℝ) ≤ S * (X + 1) := by
    refine le_trans (Nat.cast_le.mpr card_le) ?_
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one X_nonneg).le S_nonneg
  refine total_le.trans ((mul_le_mul_of_nonneg_right cards B₁_nonneg).trans_eq ?_)
  simp only [X]
  ring

end Model

end MicroSimulator

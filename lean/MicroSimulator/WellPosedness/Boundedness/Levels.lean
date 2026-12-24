module

public import MicroSimulator.WellPosedness.Boundedness.Lineage /- exists_level_le -/

/-!
# What cells hand down

A cell has the levels of its species and its counts of molecules from its parent, and `Lineage`
bounds what is carried so along the lines of cells. Here are the two such levels.

A species may be handed down with a factor. Those that are drawn at the divisions behind a cell are
finitely many, so they have a bound, and `Model.exists_made_le_species` follows.

Counts are dealt out, and a daughter has no more of a pool than her parent. But a reaction adds to
it, at a random time, and how many reactions happen in a stretch has no bound that holds for all
draws. What has one is the number of events compared with the waits for them. Let `c n ≤ W(n) + E`
for the sum `W(n)` of the first `n` waits of a cell for a reaction, as the strong law of large
numbers gives for almost all draws. A cell that has had `n` reactions, each adding `ν`, and has
waited `w` for the next, carries the level

  `pool + ν ((W(n) + w) / c - n)`.

A reaction leaves it no greater, since the pool gains at most `ν` and the count `n` rises by one.
Between events it rises with `w`, as fast as the reaction happens on average, `ν a / c`. The pool
itself is no greater than the level and `ν E / c`. A daughter starts with no reactions and no waits,
and so the level may rise at a division, but by no more than `ν E / c`. The constant `E` belongs to
the name of the cell, and the cells with few divisions behind them have finitely many names, so
`Model.exists_made_le_count` follows.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} {limits : model.Limits} {draws : Draws model.names.Chance}
  {start : model.State} {reach : ℝ}

/-- What the runs of a document do with a quantity `v` up to the time `T`: it is at most a start and
a multiple of what the run has made of it, as long as what feeds it from outside is at most `K`. -/
def IsMadeWithin (limits : model.Limits) (draws : Draws model.names.Chance) (start : model.State)
    (reach T : ℝ) (v : model.names.Quantity) (K A C : ℝ) : Prop :=
  ∀ (N : ℕ) (stretch : ℕ → model.Stretch), model.coupled.IsJoined draws start N stretch →
    beginning (fun j => (stretch j).length) (N + 1) ≤ T →
    (∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ w ∈ model.feeders v, w ∉ model.loop v →
      piece limits reach stretch j t w ≤ K) →
    ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length,
      piece limits reach stretch j t v ≤ A + C * madeOf limits reach stretch v j t

/-! ### Species -/

/-- **One factor for all that is inherited** along at most `M` divisions. -/
theorem exists_factor (draws : Draws model.names.Chance) {cells : Set Name}
    (finite : cells.Finite) (M : ℕ) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ m ≤ M, ∀ name ∈ descendants cells m, ∀ n s second,
      ∀ q : Fin model.names.species → ℝ, 0 ≤ q s →
        (model.strain n).inherits (draws.ofDivision name) q second s ≤ F * q s := by
  let family : Set Name := ⋃ m ∈ Finset.range (M + 1), descendants cells m
  have family_finite : family.Finite :=
    (Finset.range (M + 1)).finite_toSet.biUnion fun m _ => finite_descendants finite m
  let factor (x : Name × Fin model.names.strains × Fin model.names.species × Bool) : ℝ :=
    ((model.strain x.2.1).inheritance x.2.2.1).elim 1 fun factor =>
      factor.sample (drawFor (draws.ofDivision x.1) x.2.2.2 (6 + x.2.2.1))
  obtain ⟨F, above⟩ := ((family_finite.prod finite_univ).image factor).bddAbove
  refine ⟨max 1 F, le_max_left _ _, fun m m_le name name_mem n s second q q_nonneg => ?_⟩
  have le := above (mem_image_of_mem factor (show (name, n, s, second) ∈ family ×ˢ univ from
    ⟨mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le m_le)) name_mem, mem_univ _⟩))
  unfold Strain.inherits
  simp only [factor] at le
  cases share : (model.strain n).inheritance s with
  | none => exact le_mul_of_one_le_left q_nonneg (le_max_left _ _)
  | some share' =>
    rw [share] at le
    refine max_le (mul_nonneg (zero_le_one.trans (le_max_left _ _)) q_nonneg) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le.trans (le_max_right _ _)) q_nonneg

/-- A strain that never gives more than it has. -/
theorem inherits_le (lineal : model.isLineal) {n : Fin model.names.strains}
    {s : Fin model.names.species} (never : ¬ model.multiplies n s) (u : ℕ → unitInterval)
    (q : Fin model.names.species → ℝ) (second : Bool) (q_nonneg : 0 ≤ q s) :
    (model.strain n).inherits u q second s ≤ q s := by
  replace never : ¬ model.multipliesNow n s := fun now => by
    simp only [isLineal, Bool.and_eq_true, decide_eq_true_eq] at lineal
    exact never (lineal.1.2 n s now)
  unfold Strain.inherits
  unfold multipliesNow at never
  cases share : (model.strain n).inheritance s with
  | none => exact le_rfl
  | some factor =>
    rw [share] at never
    simp only [Option.any_some, Bool.not_eq_true', Bool.not_eq_false] at never
    obtain ⟨high, high_eq, high_le⟩ := (Option.any_eq_true _ _).mp never
    have le_one : factor.sample (drawFor u second (6 + s)) ≤ 1 :=
      (Distribution.sample_le_greatest high_eq _).trans
        (by exact_mod_cast of_decide_eq_true high_le)
    exact max_le q_nonneg (mul_le_of_le_one_right q_nonneg le_one)

/-- **The level of a species** in a run of at most the time `T` is at most a multiple of its start
and of what the run has made of it. -/
theorem exists_made_le_species (sound : model.isSound) (covered : model.coversDevice)
    (inRange : InRange limits reach start) (T : ℝ) (s : Fin model.names.species) (K : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ IsMadeWithin limits draws start reach T (.species s) K A C := by
  have lineal := (facts sound).lineal
  have alike s' other (becomes : model.becomes s' other) :
      (model.multiplies s' s : Prop) ↔ model.multiplies other s := by
    rw [(lineal_of_becomes lineal becomes).2.2.2.1 s]
  obtain ⟨C, C_nonneg, bound⟩ := exists_quantity_le limits sound covered (.species s) K
  obtain ⟨M, below⟩ := exists_level_le (draws := draws) sound covered inRange T (.species s) K
    (fun n => model.multiplies n s) (fun n multiplies t t_mem => by
      refine List.mem_flatMap.mpr ⟨n, List.mem_finRange n, List.mem_append_right _ ?_⟩
      rw [ite_eq_left multiplies]
      exact List.mem_map_of_mem (f := (· + of (.species s))) t_mem) alike
  obtain ⟨F, one_le, factor⟩ := exists_factor (model := model) draws
    (finite_range fun i : start.alive => (i : Name)) M
  have F_nonneg : 0 ≤ F := zero_le_one.trans one_le
  -- the most that a cell starts with, or a particle
  have born m : ∃ A : ℝ, 0 ≤ A ∧
      (model.isMatrix m → ∀ x u, (model.particle m x u).q s ≤ A) := by
    by_cases matrix : model.isMatrix m
    · obtain ⟨A, A_nonneg, le⟩ := exists_particle_le matrix s
      exact ⟨A, A_nonneg, fun _ => le⟩
    · exact ⟨0, le_rfl, fun is => absurd is matrix⟩
  choose most most_nonneg born_le using born
  have most_sum : 0 ≤ ∑ m, most m := Finset.sum_nonneg fun m _ => most_nonneg m
  set q₀ := quantities start reach (.species s) + ∑ m, most m
  have quantities_nonneg : 0 ≤ quantities start reach (.species s) := inRange.quantities_nonneg _
  have q₀_nonneg : 0 ≤ q₀ := add_nonneg quantities_nonneg most_sum
  have begins : BeginsBelow (fun n => model.multiplies n s)
      (fun _ (cell : model.names.Cell) => cell.q s) q₀ := fun _ m sheds => by
    have matrix := matrix_of_shedding sound sheds
    refine ⟨?_, fun _ x u => ((born_le m matrix x u).trans (Finset.single_le_sum
      (fun m _ => most_nonneg m) (Finset.mem_univ m))).trans
        (le_add_of_nonneg_left quantities_nonneg)⟩
    simp only [isMatrix, Bool.and_eq_true, decide_eq_true_eq] at matrix
    simpa using matrix.1.1.1.2 s
  have carries : Carries limits draws
      (range fun i : start.alive => (i : Name)) M
        (fun n => model.multiplies n s) (fun _ cell => cell.q s) F 0 := by
    refine ⟨one_le, le_rfl, fun _ _ _ _ => le_rfl, ?_, ?_, ?_⟩
    · rintro _ now within i _ second _ daughter ⟨m, m_le, line⟩
      rw [daughter.q_eq, add_zero]
      exact factor m m_le _ line _ s second _ (within.species_nonneg i s)
    · intro _ now within i _ second _ daughter never
      rw [daughter.q_eq]
      refine inherits_le lineal (fun multiplies => never ?_) _ _ _ (within.species_nonneg i s)
      rcases changed_cases now i with same | becomes
      · rwa [same] at multiplies
      · exact (alike _ _ becomes).mpr multiplies
    · intro _ now _ i sort u _
      rw [(model.isStruck_struck (now.cell i) sort u).q_eq]
  refine ⟨F ^ M * q₀, F ^ M * C, by positivity, by positivity,
    fun N stretch run short outside j j_le t t_mem => ?_⟩
  have made_nonneg := madeOf_nonneg sound run inRange (.species s) j_le t_mem
  have level := below _ q₀ C F 0 q₀_nonneg C_nonneg
    (fun i => ((le_abs_self _).trans (norm_le_pi_norm (fun i => (start.cell i).q s) i)).trans
      (le_add_of_nonneg_right most_sum)) begins
    bound carries N stretch run short outside j j_le t t_mem
  rw [show F ^ M * q₀ + F ^ M * C * madeOf limits reach stretch (.species s) j t =
    F ^ M * (q₀ + C * madeOf limits reach stretch (.species s) j t + M * 0) by ring]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have q_nonneg := (inRange_run_at sound run inRange j_le t_mem).species_nonneg i s
  exact (abs_of_nonneg q_nonneg).trans_le (level i).2

/-! ### Counts -/

/-- **The level that counts carry along a line**, for waits of the length `c`: what a cell holds of
the pool of a property, and, for each random event, what it adds to the pool, times by how much the
events that the cell has had are fewer than its waits allow. -/
noncomputable def countLevel (draws : Draws model.names.Chance) (c : ℝ)
    (p : Fin model.names.properties) (name : Name) (cell : model.names.Cell) : ℝ :=
  model.poolOf p cell.mark.property + if model.raises cell.mark.strain p then
    ∑ sort, model.gainOf p sort *
      ((draws.waitsBefore name sort (cell.chances sort) + cell.waited sort) / c -
        cell.chances sort) else 0

/-- **What a cell holds of a pool** in a run of at most the time `T` is at most a start and a
multiple of what the run has made of it. -/
theorem exists_made_le_count (sound : model.isSound) (covered : model.coversDevice)
    (endless : draws.IsEndless) (inRange : InRange limits reach start) (T : ℝ)
    (p : Fin model.names.properties) (K : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ IsMadeWithin limits draws start reach T (.count p) K A C := by
  classical
  have lineal := (facts sound).lineal
  have alike s other (becomes : model.becomes s other) :
      (model.raises s p : Prop) ↔ model.raises other p := by
    rw [(lineal_of_becomes lineal becomes).2.2.2.2 p]
  have struck_alike (s) (sort : model.names.Chance) :
      model.raises (model.strainAfter s sort) p = model.raises s p := by
    rcases strainAfter_cases s sort with same | becomes
    · rw [same]
    · exact ((lineal_of_becomes lineal becomes).2.2.2.2 p).symm
  have changed (now : model.Posture) (i : now.alive) :
      model.raises (model.changed now i).mark.strain p =
        model.raises (now.cell i).mark.strain p := by
    rcases changed_cases now i with same | becomes
    · rw [same]
    · exact ((lineal_of_becomes lineal becomes).2.2.2.2 p).symm
  obtain ⟨c, c_pos, fast⟩ := endless.exists_le
  choose E events_le using fast
  obtain ⟨C, C_nonneg, bound⟩ := exists_quantity_le limits sound covered (.count p) K
  obtain ⟨M, below⟩ := exists_level_le (draws := draws) sound covered inRange T (.count p) K
    (fun n => model.raises n p) (fun n raises t t_mem => by
      refine List.mem_flatMap.mpr ⟨n, List.mem_finRange n, List.mem_append_right _ ?_⟩
      rw [ite_eq_left raises]
      exact List.mem_map_of_mem (f := (· + of (.count p))) t_mem) alike
  set cells : Set Name := range fun i : start.alive => (i : Name)
  -- how far the pool may be above its level, for all cells with few divisions behind them
  obtain ⟨V, V_nonneg, above⟩ : ∃ V : ℝ, 0 ≤ V ∧ ∀ (name : Name) (cell : model.names.Cell),
      (∀ sort, 0 ≤ cell.waited sort) → (model.raises cell.mark.strain p →
        ∃ m ≤ M, name ∈ descendants cells m) →
      model.poolOf p cell.mark.property ≤ countLevel draws c p name cell + V := by
    let family : Set Name := ⋃ m ∈ Finset.range (M + 1), descendants cells m
    have family_finite : family.Finite := (Finset.range (M + 1)).finite_toSet.biUnion
      fun m _ => finite_descendants (finite_range _) m
    obtain ⟨V, most⟩ := (family_finite.image fun name : Name =>
      ∑ sort, model.gainOf p sort * (E name sort / c)).bddAbove
    refine ⟨max V 0, le_max_right _ _, fun name cell waited_nonneg line => ?_⟩
    unfold countLevel
    split_ifs with raises
    · obtain ⟨m, m_le, mem⟩ := line raises
      have le := (most (mem_image_of_mem _ (mem_biUnion
        (Finset.mem_range.mpr (Nat.lt_succ_of_le m_le)) mem))).trans (le_max_left V 0)
      have sum : 0 ≤ ∑ sort, model.gainOf p sort *
          ((draws.waitsBefore name sort (cell.chances sort) + cell.waited sort) / c -
            cell.chances sort) + ∑ sort, model.gainOf p sort * (E name sort / c) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun sort _ => ?_
        rw [← mul_add]
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        have few : (cell.chances sort : ℝ) ≤
            (draws.waitsBefore name sort (cell.chances sort) + E name sort) / c :=
          (le_div_iff₀' c_pos).mpr (events_le name sort _)
        have more : 0 ≤ cell.waited sort / c := div_nonneg (waited_nonneg sort) c_pos.le
        rw [add_div] at few ⊢
        linarith
      linarith
    · simp
  have carries : Carries limits draws cells M (fun n => model.raises n p)
      (countLevel draws c p) 1 V := by
    refine ⟨le_rfl, V_nonneg, fun _ now _ i => ?_, ?_, ?_, ?_⟩
    · refine le_of_eq (congrArg (_ + ·) ?_)
      exact if_congr (by rw [← changed now i]) rfl rfl
    · intro _ now within i daughter second name is_daughter line
      have pool : (model.poolOf p daughter.mark.property : ℝ) ≤
          model.poolOf p (now.cell i).mark.property := by
        rw [is_daughter.property_eq]
        exact Nat.cast_le.mpr (limits.poolOf_deals _ p _ _ _ second)
      have level : countLevel draws c p name daughter = model.poolOf p daughter.mark.property := by
        simp [countLevel, is_daughter.chances_eq, is_daughter.waited_eq, Draws.waitsBefore]
      rw [level, one_mul]
      exact pool.trans (above i _ (within.orderly.waited_nonneg i) fun _ => line)
    · intro _ now _ i daughter second name is_daughter never
      have pool : (model.poolOf p daughter.mark.property : ℝ) ≤
          model.poolOf p (now.cell i).mark.property := by
        rw [is_daughter.property_eq]
        exact Nat.cast_le.mpr (limits.poolOf_deals _ p _ _ _ second)
      unfold countLevel
      rwa [is_daughter.strain_eq, changed now i, ite_eq_right never, ite_eq_right never, add_zero,
        add_zero]
    · intro _ now _ i sort u long
      have struck := model.isStruck_struck (now.cell i) sort u
      unfold countLevel
      rw [model.mark_struck, struck.chances_eq, struck.waited_eq]
      simp only [markAfter, struck_alike]
      split_ifs with raises
      · have pool : (model.poolOf p (model.propertyAfter (now.cell i).mark sort) : ℝ) ≤
            model.poolOf p (now.cell i).mark.property + model.gainOf p sort := by
          exact_mod_cast model.poolOf_propertyAfter_le p (now.cell i).mark sort
        have each (other : model.names.Chance) : (model.gainOf p other : ℝ) *
            ((draws.waitsBefore i other (((now.cell i).struck sort).chances other) +
              ((now.cell i).struck sort).waited other) / c -
                ((now.cell i).struck sort).chances other) +
              (if other = sort then (model.gainOf p sort : ℝ) else 0) ≤
            model.gainOf p other * ((draws.waitsBefore i other ((now.cell i).chances other) +
              (now.cell i).waited other) / c - (now.cell i).chances other) := by
          simp only [Cell.struck]
          by_cases same : other = sort
          · subst same
            rw [Function.update_self, Function.update_self, ite_eq_left rfl, add_zero]
            have less := div_le_div_of_nonneg_right long c_pos.le
            have := mul_le_mul_of_nonneg_left less (Nat.cast_nonneg (model.gainOf p other))
            push_cast
            linarith
          · rw [Function.update_of_ne same, Function.update_of_ne same, ite_eq_right same,
              add_zero]
        have sum := Finset.sum_le_sum fun other (_ : other ∈ Finset.univ) => each other
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ sort,
          ite_eq_left (Finset.mem_univ _)] at sum
        linarith
      · rw [add_zero, add_zero]
        exact Nat.cast_le.mpr
          (poolOf_propertyAfter_le_of_not_raises lineal p (now.cell i).mark raises sort)
  have first_nonneg : 0 ≤ ∑ i : start.alive, |countLevel draws c p i (start.cell i)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have born_nonneg : (0 : ℝ) ≤ ∑ m, (model.poolOf p (model.particle m 0 0).mark.property : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set A := ∑ i : start.alive, |countLevel draws c p i (start.cell i)| +
    ∑ m, (model.poolOf p (model.particle m 0 0).mark.property : ℝ)
  have A_nonneg : 0 ≤ A := add_nonneg first_nonneg born_nonneg
  have begins : BeginsBelow (fun n => model.raises n p) (countLevel draws c p) A :=
      fun _ m sheds => by
    have matrix := matrix_of_shedding sound sheds
    have property := property_particle matrix
    simp only [isMatrix, Bool.and_eq_true, decide_eq_true_eq] at matrix
    have never : ¬ model.raises m p := by simpa using matrix.1.1.2 p
    refine ⟨never, fun name x u => ?_⟩
    have level : countLevel draws c p name (model.particle m x u) =
        model.poolOf p (model.particle m x u).mark.property :=
      (congrArg (_ + ·) (ite_eq_right never)).trans (add_zero _)
    rw [level, property]
    exact (Finset.single_le_sum
      (f := fun m => (model.poolOf p (model.particle m 0 0).mark.property : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ m)).trans
        (le_add_of_nonneg_left first_nonneg)
  refine ⟨A + M * V + V, C / c, by positivity, by positivity,
    fun N stretch run short outside j j_le t t_mem => ?_⟩
  have made_nonneg := madeOf_nonneg sound run inRange (.count p) j_le t_mem
  have level := below _ A (C / c) 1 V A_nonneg (by positivity)
    (fun i => ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i : start.alive => |countLevel draws c p i (start.cell i)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans
          (le_add_of_nonneg_right born_nonneg)) begins
    (fun T reach start motion solves inRange within t t_mem i => by
      have waits := bound T reach start motion solves inRange within t t_mem i
      have made_nonneg : 0 ≤ C / c *
          ∫ u in 0..t, total (model.production (.count p)) (quantitiesAt limits reach motion u) :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg t_mem.1 fun u u_mem =>
          total_nonneg (inRange_postureAt solves sound inRange
            ⟨u_mem.1, u_mem.2.trans t_mem.2⟩).quantities_nonneg)
      unfold countLevel
      rw [solves.mark t t_mem i, solves.chances t t_mem i]
      split_ifs
      · have split (waited : model.names.Chance → ℝ) : ∑ sort, (model.gainOf p sort : ℝ) *
            ((draws.waitsBefore i sort ((start.cell i).chances sort) + waited sort) / c -
              (start.cell i).chances sort) =
            ∑ sort, (model.gainOf p sort : ℝ) *
              (draws.waitsBefore i sort ((start.cell i).chances sort) / c -
                (start.cell i).chances sort) +
              (∑ sort, model.gainOf p sort * waited sort) / c := by
          rw [Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun sort _ => by ring
        have waits := div_le_div_of_nonneg_right waits c_pos.le
        rw [add_div, mul_div_right_comm] at waits
        rw [split, split]
        linarith
      · linarith)
    carries N stretch run short outside j j_le t t_mem
  rw [one_pow, one_mul] at level
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have pool := above i _ ((inRange_run_at sound run inRange j_le t_mem).orderly.waited_nonneg i)
    (level i).1
  exact (Nat.abs_cast _).trans_le (pool.trans
    ((add_le_add (level i).2 le_rfl).trans_eq (by ring)))

end Model

end MicroSimulator

module

public import MicroSimulator.Document.Check.Bounded /- exists_bound_of_isTame -/
public import MicroSimulator.WellPosedness.Boundedness.Concentrations /- exists_concentration_le -/
public import MicroSimulator.WellPosedness.Boundedness.Levels /- exists_made_le_species, exists_made_le_count -/
public import MicroSimulator.WellPosedness.Boundedness.Particles /- exists_shed_le -/
public import MicroSimulator.WellPosedness.Boundedness.Watched /- exists_watch -/

/-!
# A colony stays bounded

`Model.exists_bound` is what the check of a document gives for a whole run. From a start, for given
draws, and up to a time `T`, there is one bound for all runs: of the amount of every signal, the
level of every species, the length and the place of every cell, and the number of events. So a run
can end before `T` only because someone ends it.

The proof joins what the files before it say. A colony that starts is in range, for some limits.
What a run makes of each quantity is at most what `Run` and `Levels` allow, and joined
over its stretches these numbers are quantities that `Bounded` keeps below one number. The biomass
is one of them, with what the cells shed, and by `Count` it bounds the number of events.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

/-! ### Sums of monomials of joined quantities -/

/-- A sum of monomials is greater for greater quantities. -/
theorem Monomial.total_mono {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π]
    (list : List (Monomial κ ξ π))
    {q y : Document.Quantity κ ξ π → ℝ} (q_nonneg : 0 ≤ q) (le : q ≤ y) :
    total list q ≤ total list y :=
  List.sum_le_sum fun _ _ => Finset.prod_le_prod₀
    (fun w _ => Real.rpow_nonneg (q_nonneg w) _)
    fun w _ => Real.rpow_le_rpow (q_nonneg w) (le w) (NNRat.cast_nonneg _)

/-- A sum of monomials of bounded quantities can be integrated. -/
theorem Monomial.intervalIntegrable_total {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π]
    (list : List (Monomial κ ξ π)) {y : Document.Quantity κ ξ π → ℝ → ℝ}
    (measurable : ∀ v, AEStronglyMeasurable (y v)) (y_nonneg : ∀ v t, 0 ≤ y v t)
    {M : Document.Quantity κ ξ π → ℝ} (y_le : ∀ v t, y v t ≤ M v) (a b : ℝ) :
    IntervalIntegrable (fun t => total list fun v => y v t) volume a b := by
  have whole : AEStronglyMeasurable (fun t => total list fun v => y v t) := by
    induction list with
    | nil => simpa [total] using aestronglyMeasurable_const
    | cons t list step =>
      simp only [total, List.map_cons, List.sum_cons] at step ⊢
      refine AEStronglyMeasurable.add ?_ step
      unfold value
      exact (Finset.aemeasurable_fun_prod _ fun v _ =>
        (measurable v).aemeasurable.pow_const _).aestronglyMeasurable
  refine (intervalIntegrable_const (c := total list M)).mono_fun whole.restrict
    (.of_forall fun t => ?_)
  have nonneg : 0 ≤ fun v => y v t := fun v => y_nonneg v t
  have le := total_mono list nonneg fun v => y_le v t
  beta_reduce
  rw [Real.norm_of_nonneg (total_nonneg nonneg),
    Real.norm_of_nonneg ((total_nonneg nonneg).trans le)]
  exact le

namespace Model

variable {model : Model}

/-! ### A start is in range -/

/-- **A state that a model may start from is in range** of some limits. -/
theorem IsStart.exists_inRange (sound : model.isSound) {start : model.State}
    (allowed : model.IsStart start) :
    ∃ (limits : model.Limits) (reach : ℝ), InRange limits reach start := by
  -- a radius below all others
  let thinner : ℝ := ∑ s, ((model.rangeOf s).leastRadius : ℝ)⁻¹
  have least_pos (s) : 0 < ((model.rangeOf s).leastRadius : ℝ) :=
    Rat.cast_pos.mpr (model.rangeOf s).leastRadius_pos
  have thinner_nonneg : 0 ≤ thinner := Finset.sum_nonneg fun s _ => (inv_pos.mpr (least_pos s)).le
  obtain ⟨thickest, le_thickest, thickest_lt⟩ : ∃ thickest : ℝ,
      (∀ s, ((model.rangeOf s).greatestRadius : ℝ) ≤ thickest) ∧
        ∀ W : ℝ, 0 < W → (∀ s, ((model.rangeOf s).greatestRadius : ℝ) < W) → thickest < W := by
    rcases isEmpty_or_nonempty (Fin model.names.strains) with none | some
    · exact ⟨0, none.elim, fun W W_pos _ => W_pos⟩
    · obtain ⟨s, thick⟩ :=
        Finite.exists_max fun s => ((model.rangeOf s).greatestRadius : ℝ)
      exact ⟨_, thick, fun W _ less => less s⟩
  let longest : ℝ := ∑ s, (model.strain s).divisionLength.elim 0 fun length =>
    |((length.least.getD 0 : ℚ) : ℝ)| + |((length.greatest.getD 0 : ℚ) : ℝ)|
  have part_nonneg (s) : 0 ≤ (model.strain s).divisionLength.elim 0 fun length =>
      |((length.least.getD 0 : ℚ) : ℝ)| + |((length.greatest.getD 0 : ℚ) : ℝ)| := by
    cases (model.strain s).divisionLength with
    | none => exact le_rfl
    | some length =>
      simp only [Option.elim]
      positivity
  -- what a cell of the start holds, or a particle that is shed
  let held : start.alive ⊕ Fin model.names.strains → Fin model.names.properties → ℝ :=
    Sum.elim (fun i => (start.cell i).mark.property) fun m =>
      (model.particle m 0 0).mark.property
  let limits : model.Limits :=
    { thinnest := (1 + thinner)⁻¹
      thickest := thickest
      longest := longest
      marks := {mark | MayHold (model := model) held mark.2 ∧
        (model.rangeOf mark.1).Holds (model.strain mark.1) mark.2}
      thinnest_pos := by positivity
      longest_nonneg := Finset.sum_nonneg fun s _ => part_nonneg s
      thinnest_le := fun s => by
        refine inv_le_of_inv_le₀ (least_pos s) ?_
        exact (Finset.single_le_sum (f := fun s => ((model.rangeOf s).leastRadius : ℝ)⁻¹)
          (fun s _ => (inv_pos.mpr (least_pos s)).le) (Finset.mem_univ s)).trans
            (le_add_of_nonneg_left zero_le_one)
      le_thickest := le_thickest
      thickest_lt := thickest_lt
      sample_le := fun s length length_eq bounded u => by
        have part := Finset.single_le_sum (fun s _ => part_nonneg s) (Finset.mem_univ s)
        refine le_trans ?_ part
        replace bounded := (founded_within sound s).holdsLength bounded
        change (model.strain s).holdsLength at bounded
        unfold Strain.holdsLength at bounded
        rw [length_eq] at bounded ⊢
        simp only [Option.all_some, Bool.and_eq_true] at bounded
        obtain ⟨low, low_eq⟩ := Option.isSome_iff_exists.mp bounded.1
        obtain ⟨high, high_eq⟩ := Option.isSome_iff_exists.mp bounded.2
        have below := Distribution.least_le_sample low_eq u
        have above := Distribution.sample_le_greatest high_eq u
        simp only [Option.elim, low_eq, high_eq, Option.getD_some]
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [neg_abs_le (low : ℝ), abs_nonneg (high : ℝ)]
        · linarith [le_abs_self (high : ℝ), abs_nonneg (low : ℝ)]
      deals := fun mark ⟨may, holds⟩ u share second =>
        have nodup := (Strain.facts (isSound_strain sound mark.1)).nodup
        ⟨may.deals _ u share second,
          holds.deals (model.greatestProperty_rangeOf _) nodup u share second⟩
      becomes := fun mark ⟨may, holds⟩ other becomes =>
        ⟨may, holds.becomes (facts sound).lineal becomes⟩
      strikes := fun mark ⟨may, holds⟩ sort =>
        ⟨MayHold.propertyAfter (mark := mark) may sort, Range.Holds.propertyAfter
          (facts sound).pooled (Strain.facts (isSound_strain sound mark.strain)).nodup holds sort⟩
      sheds := fun s m states x u =>
        ⟨(property_particle (matrix_of_shedding sound states) x u).symm ▸
          mayHold_first (first := held) (.inr m),
          holds_particle sound m x u⟩
      round := r_particle sound
      particle_nonneg := fun m x u s => foundedCell_nonneg sound m _ _ _ _ s
      lineal := (facts sound).lineal
      pooled := (facts sound).pooled
      poolOf_deals := fun s p u share held second => poolOf_deals_le (facts sound).pooled
        (Strain.facts (isSound_strain sound s)).nodup p u share held second
      finite := fun p K => (finite_mayHold held p K).subset
        fun _ ⟨⟨mark, mem, eq⟩, small⟩ => ⟨mark.2, mem.1, eq ▸ small, eq⟩
      properties := fun mark mem => mem.2 }
  have thin := limits.thinnest_pos
  let place (i : start.alive) : ℝ :=
    ‖(start.cell i).rest.x‖ + (start.cell i).rest.L + limits.longest
  have place_nonneg (i) : 0 ≤ place i :=
    add_nonneg (add_nonneg (norm_nonneg _) (start.cell i).rest.L_pos.le) limits.longest_nonneg
  have first : 0 ≤ ∑ i, place i := Finset.sum_nonneg fun i _ => place_nonneg i
  have second : 0 ≤ ∑ i, |(start.cell i).mark.divisionLength| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have pos : 0 < Real.pi * limits.thinnest ^ 2 := by positivity
  have third : 0 ≤ |start.biomass| / (Real.pi * limits.thinnest ^ 2) := by positivity
  have fourth : 0 ≤ ∑ i, ‖(start.cell i).mark.anchor‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨limits, ∑ i, place i + ∑ i, |(start.cell i).mark.divisionLength| +
    ∑ i, ‖(start.cell i).mark.anchor‖ + |start.biomass| / (Real.pi * limits.thinnest ^ 2), ?_⟩
  exact
    { orderly := allowed.isOrderly limits.thinnest_le
      least_radius := allowed.least_radius
      greatest_radius := allowed.greatest_radius
      unpressed := allowed.unpressed
      species_nonneg := allowed.species_nonneg
      c_nonneg := allowed.c_nonneg
      c_bounded := allowed.c_bounded
      mark_mem := fun i => ⟨mayHold_first (first := held) (.inl i), allowed.properties i⟩
      place_le := fun i => by
        have := Finset.single_le_sum (fun i _ => place_nonneg i) (Finset.mem_univ i)
        change place i ≤ _
        linarith
      divisionLength_le := fun i _ => by
        have := Finset.single_le_sum (f := fun i => |(start.cell i).mark.divisionLength|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        linarith
      anchor_le := fun i => by
        have := Finset.single_le_sum (f := fun i => ‖(start.cell i).mark.anchor‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
        linarith
      links_le := allowed.links_le
      biomass_le := by
        have mass : start.biomass ≤ Real.pi * limits.thinnest ^ 2 *
            (|start.biomass| / (Real.pi * limits.thinnest ^ 2)) := by
          rw [mul_div_cancel₀ _ pos.ne']
          exact le_abs_self _
        refine mass.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
        linarith }

/-! ### One bound for all runs -/

variable {limits : model.Limits} {draws : Draws model.names.Chance}
  {start : model.State} {reach : ℝ}

/-- What feeds the biomass from outside of its loop feeds the reach from outside of its loop. -/
theorem outside_colony {w : model.names.Quantity} (feeds : w ∈ model.feeders .biomass)
    (out : w ∉ model.loop .biomass) : w ∈ model.feeders .colony ∧ w ∉ model.loop .colony := by
  have longer : model.feeders .biomass ⊆ model.feeders .colony := fun u u_mem => by
    obtain ⟨t, t_mem, has⟩ : ∃ t ∈ model.production .biomass, t u ≠ 0 := by
      simpa [feeders] using u_mem
    simpa [feeders] using ⟨t, increase_subset t_mem, has⟩
  -- whatever feeds the biomass does so times the biomass
  have itself : Quantity.biomass ∈ model.feeders .biomass := by
    obtain ⟨t, t_mem, _⟩ : ∃ t ∈ model.production .biomass, t w ≠ 0 := by
      simpa [feeders] using feeds
    have times : ∃ t', t = t' + of .biomass := by
      rcases List.mem_append.mp t_mem with grown | shed
      · obtain ⟨_, _, grown⟩ := List.mem_flatMap.mp grown
        obtain ⟨t', _, eq⟩ := List.mem_map.mp grown
        exact ⟨t', eq.symm⟩
      · obtain ⟨_, _, shed⟩ := List.mem_flatMap.mp shed
        obtain ⟨_, _, shed⟩ := List.mem_flatMap.mp shed
        obtain ⟨t', _, eq⟩ := List.mem_map.mp shed
        exact ⟨t', eq.symm⟩
    obtain ⟨t', rfl⟩ := times
    simpa [feeders] using ⟨t' + of .biomass, t_mem, by simp [of]⟩
  refine ⟨longer feeds, fun inside => out (model.mem_loop.mpr (.inr
    ⟨model.feeders_subset _ feeds, ?_⟩))⟩
  have reached := model.feeders_subset _ (longer itself)
  rcases model.mem_loop.mp inside with rfl | ⟨_, back⟩
  · exact reached
  · exact model.sources_subset back reached

/-- A run makes no more biomass than reach. -/
theorem madeOf_biomass_le (sound : model.isSound) {N : ℕ}
    {stretch : ℕ → model.Stretch} (run : model.coupled.IsJoined draws start N stretch)
    (inRange : InRange limits reach start) {j : ℕ} (j_le : j ≤ N) {t : ℝ}
    (t_mem : t ∈ Icc 0 (stretch j).length) :
    madeOf limits reach stretch .biomass j t ≤ madeOf limits reach stretch .colony j t := by
  have continuous v : ∀ j ≤ N, ContinuousOn
      (fun u => total (model.production v) (piece limits reach stretch j u))
        (Icc 0 (stretch j).length) := fun j j_le => continuousOn_total _ fun w =>
    continuousOn_quantitiesAt (run.solves j j_le) (run.length_nonneg j j_le) sound w
  exact made_mono (N := N) (length := fun j => (stretch j).length) run.length_nonneg
    (continuous _) (continuous _) (fun j j_le t t_mem => total_increase_le
      (inRange_run_at sound run inRange j_le t_mem).quantities_nonneg) j_le t_mem

/-- **Every quantity** in a run of at most the time `T` is at most a start and a
multiple of what the run has made of it. -/
theorem exists_made_le (sound : model.isSound) (covered : model.isCovered)
    (endless : draws.IsEndless) (inRange : InRange limits reach start) (T : ℝ)
    (v : model.names.Quantity) (K : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ IsMadeWithin limits draws start reach T v K A C := by
  have alone (shared : v.IsShared) : ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (stretch : ℕ → model.Stretch), model.coupled.IsJoined draws start N stretch →
        (∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ w ∈ model.feeders v, w ∉ model.loop v →
          piece limits reach stretch j t w ≤ K) →
        ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, piece limits reach stretch j t v ≤
          A + reachedBy limits (shedOver stretch j) v + C * madeOf limits reach stretch v j t := by
    obtain ⟨C, C_nonneg, bound⟩ := exists_made_le_of_isShared limits sound covered shared K
    exact ⟨_, C, (inRange.quantities_nonneg v).trans (le_max_left _ _), C_nonneg,
      fun N stretch run outside => bound draws start N stretch reach run inRange
        fun j j_le t t_mem => within_of_outside (isTame_of_isSound sound)
          (outside j j_le t t_mem)⟩
  cases v with
  | signal | length =>
    obtain ⟨A, C, A_nonneg, C_nonneg, bound⟩ := alone trivial
    refine ⟨A, C, A_nonneg, C_nonneg, fun N stretch run _ outside j j_le t t_mem => ?_⟩
    simpa [reachedBy] using bound N stretch run outside j j_le t t_mem
  | biomass =>
    obtain ⟨A, C, A_nonneg, C_nonneg, bound⟩ := alone trivial
    obtain ⟨_, A', C', A'_nonneg, C'_nonneg, sheds⟩ :=
      exists_shed_le sound endless inRange T K
    refine ⟨A + A', C' + C, by positivity, by positivity,
      fun N stretch run short outside j j_le t t_mem => ?_⟩
    have whole := bound N stretch run outside j j_le t t_mem
    have shed := (sheds N stretch run short outside).2 j j_le
    have more := mul_le_mul_of_nonneg_left (madeOf_le sound run inRange .biomass j_le t_mem)
      C'_nonneg
    change _ ≤ A + shedOver stretch j + _ at whole
    rw [add_mul]
    linarith
  | colony =>
    obtain ⟨A, C, A_nonneg, C_nonneg, bound⟩ := alone trivial
    obtain ⟨_, A', C', A'_nonneg, C'_nonneg, sheds⟩ :=
      exists_shed_le sound endless inRange T K
    have per := limits.reachPer_nonneg
    refine ⟨A + limits.reachPer * A', limits.reachPer * C' + C, by positivity, by positivity,
      fun N stretch run short outside j j_le t t_mem => ?_⟩
    have whole := bound N stretch run outside j j_le t t_mem
    have shed := (sheds N stretch run short fun j j_le t t_mem w feeds out =>
      outside j j_le t t_mem w (outside_colony feeds out).1 (outside_colony feeds out).2).2 j j_le
    have made_le := (madeOf_le sound run inRange .biomass j_le t_mem).trans
      (madeOf_biomass_le sound run inRange j_le t_mem)
    have reached : reachedBy limits (shedOver stretch j) .colony ≤ limits.reachPer * A' +
        limits.reachPer * C' * madeOf limits reach stretch .colony j t := by
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (shed.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left made_le C'_nonneg))) per
    rw [add_mul]
    linarith
  | species s => exact exists_made_le_species sound covered inRange T s K
  | count p => exact exists_made_le_count sound covered endless inRange T p K

/-- **The quantities of a run, joined over its stretches.** -/
noncomputable def joinedQuantities (limits : model.Limits) (reach : ℝ) (N : ℕ)
    (stretch : ℕ → model.Stretch) (v : model.names.Quantity) : ℝ → ℝ :=
  joined N (fun j => (stretch j).length) fun j t => piece limits reach stretch j t v

/-- **One bound for the quantities of all runs** up to the time `T`. -/
theorem exists_piece_le (sound : model.isSound) (covered : model.isCovered)
    (endless : draws.IsEndless) (inRange : InRange limits reach start) (T : ℝ) :
    ∃ B : ℝ, ∀ (N : ℕ) (stretch : ℕ → model.Stretch),
      model.coupled.IsJoined draws start N stretch →
      beginning (fun j => (stretch j).length) (N + 1) ≤ T →
      ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ v, piece limits reach stretch j t v ≤ B := by
  have tame : model.isTame := isTame_of_isSound sound
  choose A C A_nonneg C_nonneg bound using exists_made_le sound covered endless inRange T
  obtain ⟨B, below⟩ := exists_bound_of_isTame tame (A := fun K => ∑ v, A v K)
    (C := fun K => ∑ v, C v K) (fun K => Finset.sum_nonneg fun v _ => C_nonneg v K) T
  refine ⟨B, fun N stretch run short j j_le t t_mem v => ?_⟩
  set length := fun j => (stretch j).length
  set y := joinedQuantities limits reach N stretch with y_eq
  have continuous (v) : ∀ j ≤ N,
      ContinuousOn (fun t => piece limits reach stretch j t v) (Icc 0 (length j)) :=
    fun j j_le => continuousOn_quantitiesAt (run.solves j j_le) (run.length_nonneg j j_le)
      sound v
  have piece_nonneg : ∀ j ≤ N, ∀ t ∈ Icc 0 (length j), 0 ≤ piece limits reach stretch j t :=
    fun j j_le t t_mem => (inRange_run_at sound run inRange j_le t_mem).quantities_nonneg
  have y_nonneg (v t) : 0 ≤ y v t := by
    rcases joined_cases (N := N) (length := length)
      (piece := fun j t => piece limits reach stretch j t v) t with
      zero | ⟨j, j_le, s, s_mem, _, same⟩
    · exact zero.ge
    · exact (piece_nonneg j j_le s s_mem v).trans_eq same.symm
  have time_mem : ∀ j ≤ N, ∀ s ∈ Icc 0 (length j), beginning length j + s ∈ Icc 0 T := by
    intro j j_le s s_mem
    have first := beginning_le (N := N) (length := length) run.length_nonneg (Nat.zero_le j)
      (j_le.trans (Nat.le_succ N))
    have last := beginning_le (N := N) (length := length) run.length_nonneg
      (Nat.succ_le_succ j_le) le_rfl
    rw [Nat.succ_eq_add_one, beginning_succ] at last
    simp only [beginning, Finset.range_zero, Finset.sum_empty] at first
    exact ⟨add_nonneg first s_mem.1, (add_le_add le_rfl s_mem.2).trans (last.trans short)⟩
  have piece_le (w) : ∀ j ≤ N, ∀ s ∈ Icc 0 (length j),
      piece limits reach stretch j s w ≤ y w (beginning length j + s) := fun j j_le s s_mem =>
    le_joined (piece := fun j t => piece limits reach stretch j t w) j_le s_mem
  choose M _ y_le using fun v => exists_joined_le (continuous v)
  have integrable (v) (a b : ℝ) : IntervalIntegrable
      (fun t => total (model.production v) fun w => y w t) volume a b :=
    intervalIntegrable_total _ (fun w => (integrable_joined (continuous w)).aestronglyMeasurable)
      y_nonneg y_le a b
  have fed : model.IsFed (fun K => ∑ v, A v K) (fun K => ∑ v, C v K) T y := by
    refine ⟨fun v t _ => y_nonneg v t,
      fun v => (integrable_joined (continuous v)).intervalIntegrable,
      fun v K outside t t_mem => ?_⟩
    have A_le := Finset.single_le_sum (fun v _ => A_nonneg v K) (Finset.mem_univ v)
    have C_le := Finset.single_le_sum (fun v _ => C_nonneg v K) (Finset.mem_univ v)
    have total_nonneg (u) : 0 ≤ total (model.production v) fun w => y w u :=
      Monomial.total_nonneg fun w => y_nonneg w u
    have integral_nonneg : 0 ≤ ∫ s in 0..t, total (model.production v) fun w => y w s :=
      intervalIntegral.integral_nonneg t_mem.1 fun u _ => total_nonneg u
    rcases joined_cases (N := N) (length := length)
      (piece := fun j t => piece limits reach stretch j t v) t with
      zero | ⟨j, j_le, s, s_mem, t_eq, same⟩
    · exact zero.trans_le (add_nonneg ((A_nonneg v K).trans A_le)
        (mul_nonneg ((C_nonneg v K).trans C_le) integral_nonneg))
    · have made_le := made_le_integral (N := N) (length := length) (s := s)
        (rate := fun j u => total (model.production v) (piece limits reach stretch j u))
        run.length_nonneg (fun j j_le => continuousOn_total _ fun w => continuous w j j_le)
        (integrable v) (fun j j_le s s_mem => total_mono _ (piece_nonneg j j_le s s_mem)
          fun w => piece_le w j j_le s s_mem) j_le s_mem
      rw [← t_eq] at made_le
      refine same.trans_le ((bound v K N stretch run short (fun j j_le u u_mem w feeds out =>
        (piece_le w j j_le u u_mem).trans (outside w feeds out _ (time_mem j j_le u u_mem)))
          j j_le s s_mem).trans (add_le_add A_le ?_))
      exact mul_le_mul C_le made_le (madeOf_nonneg sound run inRange v j_le s_mem)
        ((C_nonneg v K).trans C_le)
  exact (piece_le v j j_le t t_mem).trans (below y fed v _ (time_mem j j_le t t_mem))

/-- **A colony stays bounded.** For a start of a document that passes the check, draws whose waits
do not run out, as almost all are, and a time `T`, there are limits, a number `B`, and a number `M`
that hold for every run up to `T`: the colony stays in range of `B`, no signal has a greater amount,
no cell a greater level of any species, and there are at most `M` events. -/
theorem exists_bound (sound : model.isSound) (covered : model.isCovered)
    (endless : draws.IsEndless) (inRange : InRange limits reach start) (T : ℝ) :
    ∃ (B : ℝ) (M : ℕ), ∀ (N : ℕ) (stretch : ℕ → model.Stretch),
      model.coupled.IsJoined draws start N stretch →
      beginning (fun j => (stretch j).length) (N + 1) ≤ T →
      N ≤ M ∧ ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length,
        InRange limits B ((stretch j).posture t).toState ∧
        (∀ k, ∫ x, ((stretch j).posture t).c k x ∂model.device.volume ≤ B) ∧
        ∀ i s, (((stretch j).posture t).cell i).q s ≤ B := by
  obtain ⟨B, bound⟩ := exists_piece_le sound covered endless inRange T
  obtain ⟨Λ, Λ_nonneg, slow⟩ := exists_hazard_le limits sound B
  obtain ⟨most, most_nonneg, spread⟩ :=
    exists_concentration_le (draws := draws) sound covered inRange T B
  obtain ⟨watch, V, V_nonneg, shows, steady⟩ := exists_watch limits sound B most_nonneg
  set R := mostLeft watch V T
  have thin := limits.thinnest_pos
  set m := 2 * Real.pi * limits.thinnest ^ 3
  set E := Real.pi * limits.thinnest ^ 2
  have E_pos : 0 < E := by positivity
  have m_pos : 0 < m := by positivity
  set U := ∑ i, ∑ sort, |passed draws start i sort|
  -- the most events that can come of one particle
  obtain ⟨family, _, _, _, _, sheds⟩ := exists_shed_le sound endless inRange T B
  set D := ⌈2 * (start.biomass + (B - reach) * E) / m⌉₊
  set S := ⌈(B - reach) * E / m⌉₊
  let births (name : Name) (sort : model.names.Chance) (count : ℕ) : ℕ :=
    draws.ofBirth R (U + Λ * T) D (Name.shed name (Encodable.encode sort) count)
  set P := ∑ name ∈ family, ∑ sort, ∑ count ∈ Finset.range (draws.most name sort (U + Λ * T)),
    births name sort count
  refine ⟨B, Model.potential draws (fun _ => R) R (U + Λ * T) D start + S * P,
    fun N stretch run short => ⟨?_, fun j j_le t t_mem => ?_⟩⟩
  · have first {j} (j_le : j ≤ N) : (0 : ℝ) ∈ Icc 0 (stretch j).length :=
      ⟨le_rfl, run.length_nonneg j j_le⟩
    have last {j} (j_le : j ≤ N) : (stretch j).length ∈ Icc 0 (stretch j).length :=
      ⟨run.length_nonneg j j_le, le_rfl⟩
    -- the gain of the run
    have gains : ∀ n ≤ N, ∑ j ∈ Finset.range n,
        ((stretch j).stop.biomass - (stretch j).start.biomass) + shedOver stretch n ≤
          (reaches limits reach stretch n - reach) * E := by
      intro n n_le
      induction n with
      | zero => simp [reaches, shedOver]
      | succ n ih =>
        rw [Finset.sum_range_succ, shedOver_succ]
        have before := ih (Nat.le_of_succ_le n_le)
        have spread := mul_nonneg (integral_spreading_nonneg (motion := (stretch n).motion)
          (run.length_nonneg n (Nat.le_of_succ_le n_le))) E_pos.le
        set shed := max ((stretch (n + 1)).start.biomass - (stretch n).stop.biomass) 0
        have shed_nonneg : 0 ≤ shed := le_max_right _ _
        have farther := le_mul_of_one_le_left shed_nonneg limits.one_le_reachPer
        change _ ≤ (reaches limits reach stretch n +
          ((stretch n).stop.biomass - (stretch n).start.biomass) / E +
            (∫ s in 0..(stretch n).length, spreading (stretch n).motion s) +
              limits.reachPer * shed - reach) * E
        have split (a b c : ℝ) : (a + b / E + c + limits.reachPer * shed - reach) * E =
            (a - reach) * E + b + c * E + E * limits.reachPer * shed := by
          field_simp
          ring
        rw [split]
        linarith
    have rises : ∀ n ≤ N, reaches limits reach stretch n ≤ B := by
      intro n n_le
      refine le_of_eq_of_le ?_ (bound N stretch run short n n_le 0 (first n_le) .colony)
      have cells := (run.solves n n_le).cell_start
      have same : (postureAt (stretch n).motion 0).biomass = (stretch n).start.biomass :=
        Finset.sum_congr rfl fun i _ => congrArg (·.rest.B) (congrFun cells i)
      change _ = reachAt limits (reaches limits reach stretch n) (stretch n).motion 0
      simp [reachAt, same]
    have gains' : ∀ n ≤ N, ∑ j ∈ Finset.range n,
        ((stretch j).stop.biomass - (stretch j).start.biomass) + shedOver stretch n ≤
          (B - reach) * E := fun n n_le => (gains n n_le).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right (rises n n_le) _) E_pos.le)
    have grown : 0 ≤ ∑ j ∈ Finset.range N,
        ((stretch j).stop.biomass - (stretch j).start.biomass) := by
      refine Finset.sum_nonneg fun j j_mem => sub_nonneg.mpr ?_
      have j_le := (Finset.mem_range.mp j_mem).le
      refine Finset.sum_le_sum fun i _ => ?_
      have := B_mono (run.solves j j_le) sound (inRange_run sound run inRange j j_le) (first j_le)
        (last j_le) (last j_le).1 i
      rwa [(run.solves j j_le).cell_start] at this
    refine card_events_le (facts sound).unwinds thin limits.thinnest_le_radius endless
      inRange.orderly run (fun j j_le i => ?_) gains'
      (((le_add_of_nonneg_left grown).trans (gains' N le_rfl)).trans
        ((div_le_iff₀ m_pos).mp (Nat.le_ceil _)))
      (fun j j_lt i shedding sort count count_lt => ?_)
      ((div_le_iff₀ m_pos).mp (Nat.le_ceil _)) Λ_nonneg
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun j j_le t t_mem i sort => ?_)
      (fun i sort => (le_abs_self _).trans ((Finset.single_le_sum
        (f := fun sort => |passed draws start i sort|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ sort)).trans (Finset.single_le_sum
            (f := fun i => ∑ sort, |passed draws start i sort|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
      V_nonneg (fun j j_le => steady _ _ _ _ (run.solves j j_le)
        (inRange_run sound run inRange j j_le) (bound N stretch run short j j_le)
          (spread N stretch run short (bound N stretch run short) j j_le) _ (last j_le))
      short
    · exact shows _ _ (inRange_run_at sound run inRange j_le (last j_le))
        (bears (run.solves j j_le) (last j_le)) (bound N stretch run short j j_le _ (last j_le))
          (spread N stretch run short (bound N stretch run short) j j_le _ (last j_le)) i
    · have named := (sheds N stretch run short fun j j_le t t_mem w _ _ =>
        bound N stretch run short j j_le t t_mem w).1 j j_lt.le i shedding
      exact ((Finset.single_le_sum (f := births i sort) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr count_lt)).trans (Finset.single_le_sum (f := fun sort =>
          ∑ count ∈ Finset.range (draws.most i sort (U + Λ * T)), births i sort count)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ sort))).trans (Finset.single_le_sum
              (f := fun name => ∑ sort, ∑ count ∈ Finset.range
                (draws.most name sort (U + Λ * T)), births name sort count)
                  (fun _ _ => Nat.zero_le _) named)
    exact slow _ _ (inRange_run_at sound run inRange j_le t_mem) (bears (run.solves j j_le) t_mem)
      (bound N stretch run short j j_le t t_mem) i sort
  · have all := bound N stretch run short j j_le t t_mem
    refine ⟨(inRange_run_at sound run inRange j_le t_mem).mono (all .colony),
      fun k => ?_, fun i s => ?_⟩
    · have finite : IsFiniteMeasure model.device.volume :=
        ⟨by simpa using (isBounded_device sound k).measure_lt_top⟩
      exact (Device.integral_le_above _ _).trans (all (.signal k))
    exact ((le_abs_self _).trans
      (norm_le_pi_norm (fun i => (((stretch j).posture t).cell i).q s) i)).trans (all (.species s))

end Model

end MicroSimulator

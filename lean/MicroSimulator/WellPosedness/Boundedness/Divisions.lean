module

public import MicroSimulator.WellPosedness.Boundedness.Run /- madeOf, inRange_run -/

/-!
# How often a line of cells divides

Follow a line of cells from one at the start to a descendant. A division leaves a daughter shorter
than her parent by at least a fixed factor `σ > 1`, since no share that a model draws reaches one.
Between divisions a cell is stretched by at most `exp(g t)`, where `g` is its greatest rate of
growth. After `m` divisions a cell of length `L` therefore has

  `σ^m L ≤ L₀ exp(g t)`.

Growth may be in proportion to counts of molecules, which has no bound that is known beforehand. Let
`n` be the number of reactions behind the cell that added to these counts. Divisions deal counts out
and add nothing, so the cell holds at most `P + ν n` molecules, and `g ≤ G (1 + P + ν n)`. The line
has then at most `a + b n` divisions.

The reactions that add to a count may in turn be the faster the more there is of another, as those
are that make proteins from messages. The counts then have an order, `Model.steps`, in which each is
added to at most in proportion to earlier ones. So the waits for a reaction add up to at most a
multiple of one more than the number of the reactions of lower rank. For almost all draws only
finitely many lines are like this, `Draws.ae_exists_le`, and so both `n` and `m` have a bound,
`Model.IsCounted.exists_le`.

`Model.IsCounted` is what is known of a cell with `m` divisions behind it. It is kept between
events, `IsCounted.evolve`, at divisions, `IsCounted.divide`, and at random events,
`IsCounted.strike`. The counts that matter to a quantity `v` are its `Model.steady` ones, and what
the reactions that add to them read besides these is bounded before `v` is.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} {limits : model.Limits}

/-! ### The cells of a line -/

/-- **The names of the cells that descend** from some cells by `m` divisions. -/
def descendants (cells : Set Name) : ℕ → Set Name
  | 0 => cells
  | m + 1 => (fun p : Name × Bool => p.1.daughter p.2) '' descendants cells m ×ˢ univ

/-- Finitely many cells have finitely many descendants after `m` divisions. -/
theorem finite_descendants {cells : Set Name} (finite : cells.Finite) (m : ℕ) :
    (descendants cells m).Finite := by
  induction m with
  | zero => exact finite
  | succ m ih => exact (ih.prod finite_univ).image _

/-- What is behind a cell makes it a descendant. -/
theorem _root_.MicroSimulator.Draws.IsPast.mem_descendants {η : Type*} {draws : Draws η}
    [DecidableEq η] {sorts : Finset η} {name₀ name : Name} {c₀ c n : η → ℕ} {m : ℕ} {W : η → ℝ}
    (past : draws.IsPast sorts name₀ c₀ name c m n W) {cells : Set Name} (mem : name₀ ∈ cells) :
    name ∈ descendants cells m := by
  induction past with
  | start => exact mem
  | divide second _ ih => exact ⟨(_, second), ⟨ih, mem_univ _⟩, rfl⟩
  | strike _ _ _ _ ih => exact ih

/-- **No daughter gets all**: no share that is drawn for one reaches some number below one. -/
theorem exists_share_le (sound : model.isSound) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ s u,
    (model.strain s).share u ≤ ρ ∧ 1 - (model.strain s).share u ≤ ρ := by
  have each (s : Fin model.names.strains) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ u,
      (model.strain s).share u ≤ ρ ∧ 1 - (model.strain s).share u ≤ ρ := by
    have drawn := (Strain.facts (isSound_strain sound s)).fraction
    cases stated : (model.strain s).divisionFraction with
    | none =>
      refine ⟨1 / 2, by norm_num, by norm_num, fun u => ?_⟩
      norm_num [Strain.share, stated]
    | some share =>
      obtain ⟨least, greatest⟩ := drawn share stated
      obtain ⟨low, low_eq, low_pos⟩ := (Option.any_eq_true _ _).mp least
      obtain ⟨high, high_eq, high_lt⟩ := (Option.any_eq_true _ _).mp greatest
      have low_pos : (0 : ℝ) < low := by exact_mod_cast of_decide_eq_true low_pos
      have high_lt : (high : ℝ) < 1 := by exact_mod_cast of_decide_eq_true high_lt
      have above u := Distribution.least_le_sample low_eq u
      have below u := Distribution.sample_le_greatest high_eq u
      have high_pos : (0 : ℝ) < high := low_pos.trans_le ((above 0).trans (below 0))
      refine ⟨max high (1 - low), high_pos.le.trans (le_max_left _ _),
        max_lt high_lt (by linarith), fun u => ?_⟩
      have eq : (model.strain s).share u = share.sample (u 0) := by
        simp only [Strain.share, stated, Option.elim_some]
        exact ite_eq_left ⟨low_pos.trans_le (above _), (below _).trans_lt high_lt⟩
      rw [eq]
      exact ⟨(below _).trans (le_max_left _ _),
        (sub_le_sub_left (above _) 1).trans (le_max_right _ _)⟩
  choose ρ ρ_nonneg ρ_lt share_le using each
  obtain ⟨r, r_nonneg, r_lt, le⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ s, ρ s ≤ r := by
    rcases isEmpty_or_nonempty (Fin model.names.strains) with none | some
    · exact ⟨0, le_rfl, one_pos, fun s => none.elim s⟩
    · obtain ⟨s, most⟩ := Finite.exists_max ρ
      exact ⟨ρ s, ρ_nonneg s, ρ_lt s, most⟩
  exact ⟨r, r_nonneg, r_lt, fun s u =>
    ⟨(share_le s u).1.trans (le s), (share_le s u).2.trans (le s)⟩⟩

/-- **A daughter is shorter by a fixed factor**, since no share that is drawn reaches one. -/
theorem exists_shorter (sound : model.isSound) : ∃ σ : ℝ, 1 < σ ∧
    ∀ (parent daughter : model.names.Cell) next name u second name',
      IsDaughter parent next name u daughter second name' →
        σ * daughter.rest.L ≤ parent.rest.L := by
  obtain ⟨r, r_nonneg, r_lt, share_le⟩ := exists_share_le sound
  refine ⟨2 / (1 + r), (one_lt_div (by linarith)).mpr (by linarith),
    fun parent daughter next name u second name' is_daughter => ?_⟩
  have L_pos := parent.rest.L_pos
  have half : 2 * daughter.rest.L ≤ (1 + r) * parent.rest.L := by
    refine is_daughter.shorter.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) L_pos.le)
    split_ifs
    exacts [(share_le next u).2, (share_le next u).1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

/-! ### What divisions feed on -/

/-- In a tame model, whatever is read by a monomial that is produced times the quantity feeds the
quantity from outside of its loop. -/
theorem feeds_of_mem (tame : model.isTame) {v : model.names.Quantity}
    {t : model.names.Monomial}
    (made : t + of v ∈ model.production v) {w : model.names.Quantity} (reads : t w ≠ 0) :
    w ∈ model.feeders v ∧ w ∉ model.loop v := by
  refine ⟨by simpa [feeders] using ⟨_, made, by simp [reads]⟩, fun inside => reads ?_⟩
  have total_le : ∑ w ∈ model.loop v, (t w + (of v : model.names.Monomial) w) ≤ 1 :=
    of_decide_eq_true tame _ _ made
  have self : v ∈ model.loop v := (model.mem_loop).mpr (.inl rfl)
  have one : (1 : WithTop ℚ≥0) ≤ ∑ w ∈ model.loop v, (of v : Monomial _ _ _) w :=
    (show (1 : WithTop ℚ≥0) ≤ of v v by simp [of]).trans
      (Finset.single_le_sum (f := (of v : model.names.Monomial)) (fun _ _ => zero_le) self)
  have both : t w + 1 ≤ 0 + 1 := by
    rw [zero_add]
    refine le_trans (add_le_add
      (Finset.single_le_sum (f := t) (fun _ _ => zero_le) inside) one) ?_
    rw [← Finset.sum_add_distrib]
    exact total_le
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_right WithTop.one_ne_top).mp both)

/-- The monomial `t` is **at most in proportion to counts** of a set, and all else that it reads
feeds the quantity `v` from outside of its loop, and so has a bound before `v` has. -/
def Reads (v : model.names.Quantity) (counts : Finset (Fin model.names.properties))
    (t : model.names.Monomial) : Prop :=
  ∃ few : Finset model.names.Quantity, few ⊆ counts.image .count ∧ ∑ w ∈ few, t w ≤ 1 ∧
    ∀ w, t w ≠ 0 → w ∉ few → w ∈ model.feeders v ∧ w ∉ model.loop v

/-- A monomial that is produced times the quantity reads nothing else. -/
private theorem Reads.of_mem (tame : model.isTame) {v : model.names.Quantity}
    {counts : Finset (Fin model.names.properties)} {t : model.names.Monomial}
    (made : t + of v ∈ model.production v) : Reads v counts t :=
  ⟨∅, Finset.empty_subset _, by simp, fun _ reads _ => feeds_of_mem tame made reads⟩

/-- A monomial may read counts of the set if it is produced times the quantity without them. -/
private theorem Reads.of_linear (tame : model.isTame) {v : model.names.Quantity}
    {counts : Finset (Fin model.names.properties)} {t : model.names.Monomial}
    (linear : ∑ p, t (.count p) ≤ 1) (made : t.uncounted + of v ∈ model.production v)
    (known : ∀ p, t (.count p) ≠ 0 → p ∈ counts) : Reads v counts t := by
  have injective : Function.Injective
      (Document.Quantity.count : Fin model.names.properties → model.names.Quantity) :=
    fun _ _ same => Document.Quantity.count.inj same
  refine ⟨({p | t (.count p) ≠ 0} : Finset (Fin model.names.properties)).image .count,
    Finset.image_subset_image fun p p_mem => known p (Finset.mem_filter.mp p_mem).2, ?_,
      fun w reads out => ?_⟩
  · rw [Finset.sum_image injective.injOn]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans linear
  · cases w with
    | count p => exact absurd (Finset.mem_image.mpr ⟨p, by simpa using reads, rfl⟩) out
    | signal | species | length | biomass | colony => exact feeds_of_mem tame made reads

open Classical in
/-- **The counts that rise steadily after `k` steps** as far as the quantity `v` is concerned. What
a reaction that adds to them reads either feeds `v` from outside of its loop, or it is at most in
proportion to counts of the step before. -/
noncomputable def steps (v : model.names.Quantity) : ℕ → Finset (Fin model.names.properties)
  | 0 => ∅
  | k + 1 => {p | ∀ t ∈ model.raising p, t + of v ∈ model.production v ∨
      ∑ q, t (.count q) ≤ 1 ∧ t.uncounted + of v ∈ model.production v ∧
        ∀ q, t (.count q) ≠ 0 → q ∈ steps v k}

open Classical in
/-- What the next step takes in. -/
private theorem mem_steps {v : model.names.Quantity} {k : ℕ} {p : Fin model.names.properties} :
    p ∈ steps v (k + 1) ↔ ∀ t ∈ model.raising p, t + of v ∈ model.production v ∨
      ∑ q, t (.count q) ≤ 1 ∧ t.uncounted + of v ∈ model.production v ∧
        ∀ q, t (.count q) ≠ 0 → q ∈ steps v k := by
  rw [steps]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

/-- With each step there are more of them. -/
private theorem steps_mono (v : model.names.Quantity) : Monotone (steps v) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    intro p p_mem
    rw [mem_steps] at p_mem ⊢
    exact fun t t_mem => (p_mem t t_mem).imp_right fun ⟨linear, made, earlier⟩ =>
      ⟨linear, made, fun q reads => ih (earlier q reads)⟩

variable (model) in
/-- After so many steps all are found. -/
abbrev depth : ℕ := model.names.properties + 1

/-- **The counts that rise steadily** as far as the quantity `v` is concerned. -/
noncomputable def steady (v : model.names.Quantity) : Finset (Fin model.names.properties) :=
  steps v model.depth

/-- What adds to a count reads those of the step before. -/
private theorem reads_of_mem_steps (tame : model.isTame) {v : model.names.Quantity} {k : ℕ}
    {p : Fin model.names.properties} (p_mem : p ∈ steps v (k + 1)) {t : model.names.Monomial}
    (t_mem : t ∈ model.raising p) : Reads v (steps v k) t := by
  rcases mem_steps.mp p_mem t t_mem with made | ⟨linear, made, earlier⟩
  exacts [.of_mem tame made, .of_linear tame linear made earlier]

/-- **The molecules of a cell** in the counts that rise steadily after `k` steps. -/
noncomputable def stock (v : model.names.Quantity) (k : ℕ) (cell : model.names.Cell) : ℝ :=
  ∑ p ∈ steps v k, (model.poolOf p cell.mark.property : ℝ)

/-- No cell holds fewer than none. -/
theorem stock_nonneg (v : model.names.Quantity) (k : ℕ) (cell : model.names.Cell) :
    0 ≤ stock v k cell :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

open Classical in
/-- **The random events that add** to the counts that rise steadily. -/
noncomputable def adding (v : model.names.Quantity) : Finset model.names.Chance :=
  {sort | ∃ p ∈ steady v, model.gainOf p sort ≠ 0}

/-- **The rank of a random event**: the steps before the first count that it adds to. -/
noncomputable def rank (v : model.names.Quantity) (sort : model.names.Chance) : ℕ :=
  sInf {k | ∃ p ∈ steps v (k + 1), model.gainOf p sort ≠ 0}

/-- An event of a rank adds to a count of the next step. -/
private theorem exists_mem_of_adding {v : model.names.Quantity} {sort : model.names.Chance}
    (adds : sort ∈ adding v) : ∃ p ∈ steps v (rank v sort + 1), model.gainOf p sort ≠ 0 :=
  Nat.sInf_mem (s := {k | ∃ p ∈ steps v (k + 1), model.gainOf p sort ≠ 0})
    ⟨model.names.properties, (Finset.mem_filter.mp adds).2⟩

/-- An event that adds to a count of a step has a lower rank. -/
private theorem rank_lt {v : model.names.Quantity} {sort : model.names.Chance} {k : ℕ}
    {p : Fin model.names.properties} (p_mem : p ∈ steps v k) (gains : model.gainOf p sort ≠ 0) :
    rank v sort < k := by
  cases k with
  | zero => exact absurd p_mem (Finset.notMem_empty _)
  | succ k => exact Nat.lt_succ_of_le (Nat.sInf_le ⟨p, p_mem, gains⟩)

/-- It is one of those that add. -/
private theorem mem_adding {v : model.names.Quantity} {sort : model.names.Chance} {k : ℕ}
    (k_le : k ≤ model.depth) {p : Fin model.names.properties} (p_mem : p ∈ steps v k)
    (gains : model.gainOf p sort ≠ 0) : sort ∈ adding v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, steps_mono v k_le p_mem, gains⟩

/-- An event that adds to the counts adds to one that is found in time. -/
private theorem rank_lt_depth {v : model.names.Quantity} {sort : model.names.Chance}
    (adds : sort ∈ adding v) : rank v sort < model.depth := by
  obtain ⟨p, p_mem, gains⟩ := (Finset.mem_filter.mp adds).2
  exact rank_lt p_mem gains

/-! ### The counts behind growth -/

/-- With more steps more counts come in an order. -/
private theorem inOrder_mono : Monotone fun k => model.madeFrom^[k] ∅ := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro p p_mem
    simp only [madeFrom, Finset.mem_filter, Finset.mem_univ, true_and] at p_mem ⊢
    exact fun t t_mem => (p_mem t t_mem).imp_right fun earlier q reads => ih (earlier q reads)

/-- With more steps more counts are found behind a monomial. -/
private theorem behind_mono (counts : Finset (Fin model.names.properties)) :
    Monotone fun k => model.withMakers^[k] counts :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact Finset.subset_union_left

/-- **A count behind a monomial that comes in an order** is found after `i` steps, and comes after
at most `j` others, where `i` and `j` add up to the number of counts. -/
private theorem exists_steps_of_behind (counts : Finset (Fin model.names.properties)) (k : ℕ) :
    ∀ p ∈ model.withMakers^[k] counts, p ∈ model.inOrder →
      ∃ i j, i + j = model.names.properties ∧ p ∈ model.withMakers^[i] counts ∧
        p ∈ model.madeFrom^[j] ∅ := by
  induction k with
  | zero => exact fun p p_mem ordered => ⟨0, _, zero_add _, p_mem, ordered⟩
  | succ k ih =>
    intro q q_mem ordered
    rw [Function.iterate_succ_apply'] at q_mem
    rcases Finset.mem_union.mp q_mem with old | new
    · exact ih q old ordered
    obtain ⟨p, p_mem, reads⟩ := Finset.mem_biUnion.mp new
    obtain ⟨p_mem, p_ordered⟩ := Finset.mem_inter.mp p_mem
    obtain ⟨i, j, eq, found, comes⟩ := ih p p_mem p_ordered
    cases j with
    | zero => exact absurd comes (Finset.notMem_empty _)
    | succ j =>
      refine ⟨i + 1, j, by omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, Finset.mem_inter.mpr ⟨found, p_ordered⟩, reads⟩)
      · rw [Function.iterate_succ_apply'] at comes
        obtain ⟨t, t_mem, some⟩ := (Finset.mem_filter.mp reads).2
        exact ((Finset.mem_filter.mp comes).2 t t_mem).2 q some

/-- **The counts behind a monomial rise steadily** as far as a quantity is concerned that is
produced with whatever adds to them, as `Model.dividing` says. -/
private theorem mem_steady_of_behind {v : model.names.Quantity} {t : model.names.Monomial}
    (made : ∀ p ∈ model.behind t, ∀ s ∈ model.raising p,
      (if p ∈ model.inOrder then s.uncounted else s) + of v ∈ model.production v) :
    ∀ p ∈ model.behind t, p ∈ steady v := by
  set counts : Finset (Fin model.names.properties) := {p | t (.count p) ≠ 0}
  have known : ∀ j i, i + j = model.names.properties → ∀ p ∈ model.withMakers^[i] counts,
      p ∈ model.madeFrom^[j] ∅ → p ∈ steps v j := by
    intro j
    induction j with
    | zero => exact fun _ _ _ _ comes => absurd comes (Finset.notMem_empty _)
    | succ j ih =>
      intro i eq p found comes
      have ordered : p ∈ model.inOrder := inOrder_mono (by omega) comes
      have p_mem : p ∈ model.behind t := behind_mono counts (by omega) found
      rw [Function.iterate_succ_apply'] at comes
      refine mem_steps.mpr fun s s_mem => .inr ?_
      obtain ⟨linear, earlier⟩ := (Finset.mem_filter.mp comes).2 s s_mem
      have own := made p p_mem s s_mem
      rw [ite_eq_left ordered] at own
      refine ⟨linear, own, fun q reads => ih (i + 1) (by omega) q ?_ (earlier q reads)⟩
      rw [Function.iterate_succ_apply']
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_inter.mpr ⟨found, ordered⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, s_mem, reads⟩⟩)
  intro p p_mem
  by_cases ordered : p ∈ model.inOrder
  · obtain ⟨i, j, eq, found, comes⟩ := exists_steps_of_behind counts _ p p_mem ordered
    exact steps_mono v (by change j ≤ _ + 1; omega) (known j i eq p found comes)
  · refine steps_mono v (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ model.depth) ?_
    refine mem_steps.mpr fun s s_mem => .inl ?_
    have own := made p p_mem s s_mem
    rwa [ite_eq_right ordered] at own

/-- **Divisions feed the quantity `v`** in a strain, by what the check says of them or by growth
itself. -/
def Feeds (v : model.names.Quantity) (n : Fin model.names.strains) : Prop :=
  model.dividing n v ⊆ model.production v ∨
    (model.growthRise n).map (· + of v) ⊆ model.production v

/-- **Growth is at most in proportion to counts that rise steadily**, and all else that it reads
feeds the quantity from outside of its loop. -/
private theorem growth_reads (tame : model.isTame) {v : model.names.Quantity}
    {n : Fin model.names.strains} (feeds : Feeds v n) {t : model.names.Monomial}
    (t_mem : t ∈ model.growthRise n) : Reads v (steady v) t := by
  rcases feeds with divides | grows
  swap
  · exact .of_mem tame (grows (List.mem_map_of_mem (f := (· + of v)) t_mem))
  have made (s) (s_mem : s ∈ if ∑ p, t (.count p) ≤ 1 then
      (t.uncounted + of v) :: (List.finRange _).flatMap fun p =>
        if p ∈ model.behind t then (model.raising p).map fun s =>
          (if p ∈ model.inOrder then s.uncounted else s) + of v else []
      else [t + of v]) : s ∈ model.production v :=
    divides (List.mem_flatMap.mpr ⟨t, t_mem, s_mem⟩)
  by_cases linear : ∑ p, t (.count p) ≤ 1
  swap
  · rw [ite_eq_right linear] at made
    exact .of_mem tame (made _ (List.mem_singleton_self _))
  rw [ite_eq_left linear] at made
  refine .of_linear tame linear (made _ List.mem_cons_self) fun p reads =>
    mem_steady_of_behind (t := t) (fun p p_mem s s_mem => made _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩))) p
        (behind_mono _ (Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, reads⟩))
  rw [ite_eq_left p_mem]
  exact List.mem_map_of_mem (f := fun s => (if p ∈ model.inOrder then s.uncounted else s) + of v)
    s_mem

/-- **What a list of such monomials adds up to for a cell** is at most in proportion to one more
than the molecules it holds of the counts, where what feeds the quantity from outside is at most
`K`. -/
private theorem exists_total_le_of_reads (list : List model.names.Monomial)
    (v : model.names.Quantity) (K : ℝ) : ∃ D : ℝ, 0 ≤ D ∧
      ∀ counts : Finset (Fin model.names.properties), (∀ t ∈ list, Reads v counts t) →
        ∀ {limits : model.Limits} (reach : ℝ) (now : model.Posture),
          InRange limits reach now.toState →
          (∀ w ∈ model.feeders v, w ∉ model.loop v → quantities now.toState reach w ≤ K) →
          ∀ i : now.alive, Within list (quantitiesOf now.toState reach i) K ∧
            total list (quantitiesOf now.toState reach i) ≤
              D * (1 + ∑ p ∈ counts, (model.poolOf p (now.cell i).mark.property : ℝ)) := by
  let bound (t : model.names.Monomial) : ℝ := ∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ)
  have bound_nonneg t : 0 ≤ bound t := Finset.prod_nonneg fun w _ =>
    Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨(list.map bound).sum, List.sum_nonneg (by simpa using fun t _ => bound_nonneg t),
    fun counts reads limits reach now range outside i => ?_⟩
  set y := quantitiesOf now.toState reach i
  have y_nonneg : 0 ≤ y := range.quantitiesOf_nonneg i
  have small w (feeds : w ∈ model.feeders v ∧ w ∉ model.loop v) : y w ≤ K :=
    (quantitiesOf_le _ _ i w).trans (outside w feeds.1 feeds.2)
  refine ⟨fun t t_mem w hidden => ?_, ?_⟩
  · obtain ⟨few, _, linear, others⟩ := reads t t_mem
    refine small w (others w (by simp [hidden]) fun inside => ?_)
    have := (Finset.single_le_sum (f := t) (fun _ _ => zero_le) inside).trans linear
    rw [hidden] at this
    exact absurd (top_le_iff.mp this) WithTop.one_ne_top
  · change (List.map _ _).sum ≤ (List.map _ _).sum * _
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum fun t t_mem => ?_
    obtain ⟨few, subset, linear, others⟩ := reads t t_mem
    refine (value_le_of_sum_le K y_nonneg linear fun w reads out =>
      small w (others w reads out)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (bound_nonneg t))
    refine (Finset.sum_le_sum_of_subset_of_nonneg subset fun w _ _ => y_nonneg w).trans_eq ?_
    exact Finset.sum_image fun _ _ _ _ same => Document.Quantity.count.inj same

/-- **A cell grows at most in proportion** to one more than the molecules it holds of the counts
that rise steadily, where what feeds the quantity from outside is at most `K`. -/
theorem exists_growing_le (limits : model.Limits) (sound : model.isSound)
    (v : model.names.Quantity) (K : ℝ) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (reach : ℝ) (now : model.Posture),
      InRange limits reach now.toState → model.Bears now →
      (∀ w ∈ model.feeders v, w ∉ model.loop v → quantities now.toState reach w ≤ K) →
      ∀ i : now.alive, Feeds v (now.cell i).mark.strain →
        model.growing now i ≤ G * (1 + stock v model.depth (now.cell i)) := by
  have tame : model.isTame := isTame_of_isSound sound
  obtain ⟨C, C_nonneg, growth⟩ := exists_growth_le_of_cell limits sound K
  choose D D_nonneg small using fun n => exists_total_le_of_reads (model.growthRise n) v K
  refine ⟨C * ∑ n, D n, mul_nonneg C_nonneg (Finset.sum_nonneg fun n _ => D_nonneg n),
    fun reach now range bears outside i feeds => ?_⟩
  obtain ⟨within, total_le⟩ := small _ (steady v) (fun t t_mem => growth_reads tame feeds t_mem)
    reach now range outside i
  have stock_nonneg := stock_nonneg v model.depth (now.cell i)
  refine (growth reach now range bears i within).trans
    ((mul_le_mul_of_nonneg_left (total_le.trans ?_) C_nonneg).trans_eq (mul_assoc _ _ _).symm)
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := D) (fun n _ => D_nonneg n)
    (Finset.mem_univ _)) (add_nonneg zero_le_one stock_nonneg)

/-- **An event that adds to the counts comes at most in proportion** to one more than the molecules
of the counts before its rank, where what feeds the quantity from outside is at most `K`. -/
theorem exists_adding_le (limits : model.Limits) (sound : model.isSound)
    (v : model.names.Quantity) (K : ℝ) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (reach : ℝ) (now : model.Posture),
      InRange limits reach now.toState → model.Bears now →
      (∀ w ∈ model.feeders v, w ∉ model.loop v → quantities now.toState reach w ≤ K) →
      ∀ i : now.alive, ∀ sort ∈ adding v,
        model.hazard now i sort ≤ Λ * (1 + stock v (rank v sort) (now.cell i)) := by
  have tame : model.isTame := isTame_of_isSound sound
  choose C C_nonneg adds using fun p => exists_reacting_le_of_cell limits sound p K
  choose D D_nonneg small using fun p => exists_total_le_of_reads (model.raising p) v K
  have product_nonneg p : 0 ≤ C p * D p := mul_nonneg (C_nonneg p) (D_nonneg p)
  refine ⟨∑ p, C p * D p, Finset.sum_nonneg fun p _ => product_nonneg p,
    fun reach now range bears outside i sort sort_mem => ?_⟩
  obtain ⟨p, p_mem, gains⟩ := exists_mem_of_adding sort_mem
  obtain ⟨within, total_le⟩ := small p (steps v (rank v sort))
    (fun t t_mem => reads_of_mem_steps tame p_mem t_mem) reach now range outside i
  have stock_nonneg := stock_nonneg v (rank v sort) (now.cell i)
  calc model.hazard now i sort
      ≤ model.gainOf p sort * model.hazard now i sort :=
        le_mul_of_one_le_left (model.hazard_nonneg now i sort)
          (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr gains))
    _ ≤ ∑ sort, model.gainOf p sort * model.hazard now i sort :=
        Finset.single_le_sum (f := fun sort => (model.gainOf p sort : ℝ) * model.hazard now i sort)
          (fun sort _ => mul_nonneg (Nat.cast_nonneg _) (model.hazard_nonneg now i sort))
            (Finset.mem_univ sort)
    _ ≤ C p * (D p * (1 + stock v (rank v sort) (now.cell i))) :=
        (adds p reach now range bears i within).trans
          (mul_le_mul_of_nonneg_left total_le (C_nonneg p))
    _ = C p * D p * (1 + stock v (rank v sort) (now.cell i)) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun p => C p * D p)
        (fun p _ => product_nonneg p) (Finset.mem_univ p)) (add_nonneg zero_le_one stock_nonneg)

/-! ### Counting the divisions -/

/-- **How fast a line of cells may go**: how many times shorter a daughter is, the greatest rate of
growth of a cell without molecules, the rate of the events that add molecules and how many each
adds, and the greatest length, wait, and number of molecules of a cell at the start. -/
structure Pace where
  /-- how many times shorter a daughter is than her parent -/
  σ : ℝ
  /-- the greatest rate of growth, for each molecule and one more -/
  G : ℝ
  /-- the rate at which an event that adds molecules comes, for each molecule and one more -/
  Λ : ℝ
  /-- how many molecules an event adds -/
  ν : ℝ
  /-- the greatest length at the start -/
  L₀ : ℝ
  /-- the longest wait at the start -/
  U : ℝ
  /-- the most molecules at the start -/
  P : ℝ
  /-- a daughter is shorter -/
  one_lt : 1 < σ
  /-- a cell does not shrink -/
  G_nonneg : 0 ≤ G
  /-- a rate is not negative -/
  Λ_nonneg : 0 ≤ Λ
  /-- an event that adds takes nothing away -/
  ν_nonneg : 0 ≤ ν
  /-- a length is not negative -/
  L₀_nonneg : 0 ≤ L₀
  /-- a number of molecules is not negative -/
  P_nonneg : 0 ≤ P

/-- **The events below a rank** among those behind a cell, `n s` of each sort `s`. -/
noncomputable def below (v : model.names.Quantity) (n : model.names.Chance → ℕ) (k : ℕ) : ℝ :=
  ∑ sort ∈ adding v with rank v sort < k, (n sort : ℝ)

/-- There are not fewer than none. -/
private theorem below_nonneg (v : model.names.Quantity) (n : model.names.Chance → ℕ) (k : ℕ) :
    0 ≤ below v n k :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- One more event counts for the ranks above its own. -/
private theorem below_update {v : model.names.Quantity} {sort : model.names.Chance}
    (adds : sort ∈ adding v) (n : model.names.Chance → ℕ) (k : ℕ) :
    below v (Function.update n sort (n sort + 1)) k =
      below v n k + if rank v sort < k then 1 else 0 := by
  have each (other : model.names.Chance) :
      ((Function.update n sort (n sort + 1) other : ℕ) : ℝ) =
        n other + if other = sort then 1 else 0 := by
    by_cases eq : other = sort
    · subst eq; simp
    · simp [eq]
  unfold below
  simp_rw [each, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, adds, true_and]

/-- **What is known of a cell with `m` divisions behind it** at the time `τ`. Behind it are also
`n s` random events of each sort `s` that adds molecules. The waits for these and the present one
add up to at most `U` and `Λ τ` times one more than the molecules that the events of lower rank can
have left. Of the counts of each step it has at most `P`, and `ν` for each event that adds to them,
and it has been stretched no faster than its molecules allow. -/
def IsCounted (draws : Draws model.names.Chance) (start : model.State)
    (v : model.names.Quantity) (pace : Pace) (τ : ℝ) (name : Name) (cell : model.names.Cell)
    (m : ℕ) : Prop :=
  ∃ (first : start.alive) (c n : model.names.Chance → ℕ) (W : model.names.Chance → ℝ),
    draws.IsPast (adding v) first (start.cell first).chances name c m n W ∧
    (∀ sort ∈ adding v, c sort = cell.chances sort) ∧
    (∀ sort ∈ adding v, W sort + cell.waited sort ≤
      pace.U + pace.Λ * (1 + (pace.P + pace.ν * below v n (rank v sort))) * τ) ∧
    (∀ k ≤ model.depth, stock v k cell ≤ pace.P + pace.ν * below v n k) ∧
    pace.σ ^ m * cell.rest.L ≤
      pace.L₀ * Real.exp (pace.G * (1 + (pace.P + pace.ν * below v n model.depth)) * τ)

namespace IsCounted

variable {draws : Draws model.names.Chance} {start : model.State} {v : model.names.Quantity}
  {pace : Pace} {τ : ℝ} {name : Name} {cell cell' : model.names.Cell} {m : ℕ}

/-- The cell descends from one of the start. -/
theorem mem_descendants (counted : IsCounted draws start v pace τ name cell m) :
    name ∈ descendants (range fun i : start.alive => (i : Name)) m := by
  obtain ⟨first, _, _, _, past, _⟩ := counted
  exact past.mem_descendants ⟨first, rfl⟩

/-- **A cell at the start** has nothing behind it. -/
theorem first (i : start.alive)
    (waited : ∀ sort, (start.cell i).waited sort ≤ pace.U)
    (holds : ∀ k, stock v k (start.cell i) ≤ pace.P) (length : (start.cell i).rest.L ≤ pace.L₀) :
    IsCounted draws start v pace 0 i (start.cell i) 0 :=
  ⟨i, _, 0, 0, .start, fun _ _ => rfl, fun sort _ => by simpa using waited sort,
    fun k _ => (holds k).trans (le_add_of_nonneg_right
      (mul_nonneg pace.ν_nonneg (below_nonneg v 0 k))), by simpa using length⟩

/-- **Between events** a cell is stretched as fast as its molecules allow, and waits. -/
theorem evolve (counted : IsCounted draws start v pace τ name cell m) {t : ℝ} (t_nonneg : 0 ≤ t)
    (mark : cell'.mark = cell.mark) (chances : cell'.chances = cell.chances)
    (waited : ∀ sort ∈ adding v, cell'.waited sort ≤
      cell.waited sort + pace.Λ * (1 + stock v (rank v sort) cell) * t)
    (length : cell'.rest.L ≤
      cell.rest.L * Real.exp (pace.G * (1 + stock v model.depth cell) * t)) :
    IsCounted draws start v pace (τ + t) name cell' m := by
  obtain ⟨first, c, n, W, past, same, waits, holds, stretched⟩ := counted
  refine ⟨first, c, n, W, past, by rwa [chances], fun sort adds => ?_, ?_, ?_⟩
  · have few := holds _ (rank_lt_depth adds).le
    have slower : pace.Λ * (1 + stock v (rank v sort) cell) * t ≤
        pace.Λ * (1 + (pace.P + pace.ν * below v n (rank v sort))) * t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) pace.Λ_nonneg) t_nonneg
    linarith [waited sort adds, waits sort adds]
  · simpa only [stock, mark] using holds
  set g := pace.G * (1 + (pace.P + pace.ν * below v n model.depth))
  have power : 0 ≤ pace.σ ^ m := pow_nonneg (zero_le_one.trans pace.one_lt.le) m
  have faster : Real.exp (pace.G * (1 + stock v model.depth cell) * t) ≤ Real.exp (g * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [holds _ le_rfl]) pace.G_nonneg) t_nonneg)
  calc pace.σ ^ m * cell'.rest.L
      ≤ pace.σ ^ m * (cell.rest.L * Real.exp (g * t)) :=
        mul_le_mul_of_nonneg_left (length.trans
          (mul_le_mul_of_nonneg_left faster cell.rest.L_pos.le)) power
    _ = pace.σ ^ m * cell.rest.L * Real.exp (g * t) := by ring
    _ ≤ pace.L₀ * Real.exp (g * τ) * Real.exp (g * t) :=
        mul_le_mul_of_nonneg_right stretched (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- **A cell that keeps its counts, waits, and length** stays counted. -/
theorem keep (counted : IsCounted draws start v pace τ name cell m)
    (property : cell'.mark.property = cell.mark.property) (chances : cell'.chances = cell.chances)
    (waited : cell'.waited = cell.waited) (length : cell'.rest.L = cell.rest.L) :
    IsCounted draws start v pace τ name cell' m := by
  obtain ⟨first, c, n, W, past, same, waits, holds, stretched⟩ := counted
  exact ⟨first, c, n, W, past, by rwa [chances], by rwa [waited],
    by simpa only [stock, property] using holds, by rwa [length]⟩

/-- **At a division** a daughter has one more behind her, and is shorter. -/
theorem divide (counted : IsCounted draws start v pace τ name cell m)
    (limits : model.Limits) (waited_nonneg : ∀ sort, 0 ≤ cell.waited sort)
    {next : Fin model.names.strains} {u : ℕ → unitInterval} {second : Bool} {name' : Name}
    (daughter : IsDaughter cell next name u cell' second name')
    (shorter : pace.σ * cell'.rest.L ≤ cell.rest.L) :
    IsCounted draws start v pace τ name' cell' (m + 1) := by
  obtain ⟨first, c, n, W, past, same, waits, holds, stretched⟩ := counted
  have power : 0 ≤ pace.σ ^ m := pow_nonneg (zero_le_one.trans pace.one_lt.le) m
  refine ⟨first, 0, n, W, daughter.name_eq ▸ past.divide second,
    fun sort _ => by rw [daughter.chances_eq], fun sort adds => ?_, fun k k_le => ?_, ?_⟩
  · simp only [daughter.waited_eq, Pi.zero_apply]
    linarith [waits sort adds, waited_nonneg sort]
  · refine le_trans (Finset.sum_le_sum fun p _ => ?_) (holds k k_le)
    rw [daughter.property_eq]
    exact Nat.cast_le.mpr (limits.poolOf_deals _ p _ _ _ second)
  · rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left shorter power).trans stretched

/-- **At a random event** a cell gains at most what the event adds, and its wait is over. -/
theorem strike (counted : IsCounted draws start v pace τ name cell m) (τ_nonneg : 0 ≤ τ)
    (gains : ∀ sort, ∑ p, (model.gainOf p sort : ℝ) ≤ pace.ν)
    {sort : model.names.Chance} (u : ℕ → unitInterval)
    (long : draws.wait name cell sort ≤ cell.waited sort) :
    IsCounted draws start v pace τ name (model.struck cell sort u) m := by
  obtain ⟨first, c, n, W, past, same, waits, holds, stretched⟩ := counted
  have struck := model.isStruck_struck cell sort u
  have L_eq : (model.struck cell sort u).rest.L = cell.rest.L := by
    unfold Rod.L
    rw [struck.l_eq, struck.r_eq]
  have more k : stock v k (model.struck cell sort u) ≤
      stock v k cell + ∑ p ∈ steps v k, (model.gainOf p sort : ℝ) := by
    unfold stock
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [model.mark_struck]
    exact_mod_cast model.poolOf_propertyAfter_le p cell.mark sort
  -- an event adds only to counts of the steps above its rank
  have none {k} (few : ∀ p ∈ steps v k, model.gainOf p sort = 0) :
      stock v k (model.struck cell sort u) ≤ stock v k cell := by
    refine (more k).trans_eq ?_
    rw [Finset.sum_eq_zero fun p p_mem => by rw [few p p_mem, Nat.cast_zero], add_zero]
  by_cases adds : sort ∈ adding v
  · have grows k : below v n k ≤ below v (Function.update n sort (n sort + 1)) k := by
      rw [below_update adds]
      exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
    have looser k : pace.P + pace.ν * below v n k ≤
        pace.P + pace.ν * below v (Function.update n sort (n sort + 1)) k :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (grows k) pace.ν_nonneg)
    have later k : pace.Λ * (1 + (pace.P + pace.ν * below v n k)) * τ ≤
        pace.Λ * (1 + (pace.P + pace.ν * below v (Function.update n sort (n sort + 1)) k)) * τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (looser k)) pace.Λ_nonneg) τ_nonneg
    refine ⟨first, Function.update c sort (c sort + 1), Function.update n sort (n sort + 1),
      Function.update W sort (W sort + (draws (name, some (sort, c sort))).1),
      past.strike adds (Function.update_self ..) (fun other ne => Function.update_of_ne ne ..),
      fun other other_mem => ?_, fun other other_mem => ?_, fun k k_le => ?_, ?_⟩
    · rw [struck.chances_eq, Cell.struck]
      by_cases eq : other = sort
      · subst eq
        simp only [Function.update_self, same other other_mem]
      · simp only [Function.update_of_ne eq, same other other_mem]
    · rw [struck.waited_eq, Cell.struck]
      refine le_trans ?_ (add_le_add le_rfl (later _))
      have before := waits other other_mem
      by_cases eq : other = sort
      · subst eq
        change (draws (name, some (other, cell.chances other))).1 ≤ _ at long
        simp only [Function.update_self, same other other_mem]
        linarith
      · simpa only [Function.update_of_ne eq] using before
    · by_cases lower : rank v sort < k
      · rw [below_update adds, ite_eq_left lower]
        have all : ∑ p ∈ steps v k, (model.gainOf p sort : ℝ) ≤ pace.ν :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Nat.cast_nonneg _).trans (gains sort)
        linarith [more k, holds k k_le]
      · exact (none fun p p_mem => by_contra fun some => lower (rank_lt p_mem some)).trans
          ((holds k k_le).trans (looser k))
    · rw [L_eq]
      exact stretched.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (looser _)) pace.G_nonneg) τ_nonneg)) pace.L₀_nonneg)
  · have ne {other} (other_mem : other ∈ adding v) : other ≠ sort :=
      fun same => adds (same ▸ other_mem)
    refine ⟨first, c, n, W, past, fun other other_mem => ?_, fun other other_mem => ?_,
      fun k k_le => (none fun p p_mem => by_contra fun some =>
        adds (mem_adding k_le p_mem some)).trans (holds k k_le), by rwa [L_eq]⟩
    · rw [struck.chances_eq, Cell.struck]
      simp only [Function.update_of_ne (ne other_mem), same other other_mem]
    · rw [struck.waited_eq, Cell.struck]
      simpa only [Function.update_of_ne (ne other_mem)] using waits other other_mem

/-- **A line has only so many divisions** up to the time `T`. -/
theorem exists_le (draws : Draws model.names.Chance) (endless : draws.IsEndless)
    (start : model.State) (v : model.names.Quantity) (pace : Pace) {thin : ℝ}
    (thin_pos : 0 < thin) (T : ℝ) : ∃ M : ℕ, ∀ {τ name cell m},
      IsCounted draws start v pace τ name cell m → 0 ≤ τ → τ ≤ T → thin ≤ cell.rest.L →
        (∀ sort, 0 ≤ cell.waited sort) → m ≤ M := by
  have log_pos := Real.log_pos pace.one_lt
  have T_nonneg := abs_nonneg T
  have P_nonneg := pace.P_nonneg
  have G_nonneg := pace.G_nonneg
  have Λ_nonneg := pace.Λ_nonneg
  have ν_nonneg := pace.ν_nonneg
  set a := ⌈(|Real.log (pace.L₀ / thin)| + pace.G * (1 + pace.P) * |T|) / Real.log pace.σ⌉₊
  set b := ⌈pace.G * pace.ν * |T| / Real.log pace.σ⌉₊
  set C := |pace.U| + pace.Λ * (1 + pace.P + pace.ν) * |T| with C_eq
  have C_nonneg : 0 ≤ C := by positivity
  choose most few using fun first : start.alive =>
    endless.lines (adding v) first (start.cell first).chances (rank v) b a C C_nonneg
  refine ⟨a + b * ∑ first, most first,
    fun {τ name cell m} counted τ_nonneg τ_le thick waited_nonneg => ?_⟩
  obtain ⟨first, c, n, W, past, same, waits, holds, stretched⟩ := counted
  set N := ∑ sort ∈ adding v, n sort with N_eq
  have all : below v n model.depth ≤ N := by
    rw [N_eq, Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _
  have linear : m ≤ a + b * N := by
    have power : 0 < pace.σ ^ m := pow_pos (one_pos.trans pace.one_lt) m
    set g := pace.G * (1 + (pace.P + pace.ν * N)) with g_eq
    have g_nonneg : 0 ≤ g := by positivity
    have slower : pace.G * (1 + (pace.P + pace.ν * below v n model.depth)) * τ ≤ g * |T| :=
      mul_le_mul (by rw [g_eq]; gcongr) (τ_le.trans (le_abs_self T)) τ_nonneg g_nonneg
    have long : pace.σ ^ m * thin ≤ pace.L₀ * Real.exp (g * |T|) :=
      (mul_le_mul_of_nonneg_left thick power.le).trans (stretched.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr slower) pace.L₀_nonneg))
    have L₀_pos : 0 < pace.L₀ := by
      by_contra zero
      have zero := le_antisymm (not_lt.mp zero) pace.L₀_nonneg
      rw [zero, zero_mul] at long
      exact absurd long (not_le.mpr (by positivity))
    have below : pace.σ ^ m ≤ pace.L₀ / thin * Real.exp (g * |T|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ thin_pos]
      exact long
    have logs := Real.log_le_log power below
    rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at logs
    have first_le := (div_le_iff₀ log_pos).mp (Nat.le_ceil
      ((|Real.log (pace.L₀ / thin)| + pace.G * (1 + pace.P) * |T|) / Real.log pace.σ))
    have second_le := mul_le_mul_of_nonneg_right ((div_le_iff₀ log_pos).mp
      (Nat.le_ceil (pace.G * pace.ν * |T| / Real.log pace.σ))) (Nat.cast_nonneg (α := ℝ) N)
    have whole : (m : ℝ) * Real.log pace.σ ≤ (a + b * N : ℕ) * Real.log pace.σ := by
      push_cast
      rw [g_eq] at logs
      linarith [le_abs_self (Real.log (pace.L₀ / thin))]
    exact_mod_cast le_of_mul_le_mul_right whole log_pos
  have hurried sort (adds : sort ∈ adding v) : W sort ≤ C *
      (1 + ∑ other ∈ adding v with rank v other < rank v sort, (n other : ℝ)) := by
    change _ ≤ C * (1 + below v n (rank v sort))
    have nonneg := below_nonneg v n (rank v sort)
    have late : pace.Λ * (1 + (pace.P + pace.ν * below v n (rank v sort))) * τ ≤
        pace.Λ * (1 + (pace.P + pace.ν * below v n (rank v sort))) * |T| :=
      mul_le_mul_of_nonneg_left (τ_le.trans (le_abs_self T)) (by positivity)
    have rest : 0 ≤ |pace.U| * below v n (rank v sort) + pace.Λ * |T| * pace.ν +
        pace.Λ * |T| * (1 + pace.P) * below v n (rank v sort) := by positivity
    rw [C_eq]
    linarith [waits sort adds, waited_nonneg sort, le_abs_self pace.U]
  exact linear.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b
    ((few first past linear hurried).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ first)))) a)

end IsCounted

end Model

end MicroSimulator

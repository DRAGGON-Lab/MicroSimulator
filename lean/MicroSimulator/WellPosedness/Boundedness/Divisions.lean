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
has then at most `a + b n` divisions. The reactions follow each other at a bounded rate, so the
waits for them add up to at most `U + Λ T`. For almost all draws only finitely many lines are like
this, `Draws.ae_exists_le`, and so both `n` and `m` have a bound, `Model.IsCounted.exists_le`.

`Model.IsCounted` is what is known of a cell with `m` divisions behind it. It is kept between
events, `IsCounted.evolve`, at divisions, `IsCounted.divide`, and at random events,
`IsCounted.strike`. The counts that matter to a quantity `v` are its `Model.steady` ones, to which
only reactions add whose rates are bounded before `v` is.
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
    {sorts : Finset η} {name₀ name : Name} {c₀ c : η → ℕ} {m n : ℕ} {W : ℝ}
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

open Classical in
/-- **The counts that rise steadily** as far as the quantity `v` is concerned: whatever a reaction
that adds to them reads feeds `v` from outside of its loop, and so has a bound before `v` has. -/
noncomputable def steady (v : model.names.Quantity) : Finset (Fin model.names.properties) :=
  {p | ∀ t ∈ model.raising p, t + of v ∈ model.production v}

/-- **The molecules of a cell** in the counts that rise steadily. -/
noncomputable def stock (v : model.names.Quantity) (cell : model.names.Cell) : ℝ :=
  ∑ p ∈ steady v, (model.poolOf p cell.mark.property : ℝ)

/-- No cell holds fewer than none. -/
theorem stock_nonneg (v : model.names.Quantity) (cell : model.names.Cell) : 0 ≤ stock v cell :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

open Classical in
/-- **The random events that add** to the counts that rise steadily. -/
noncomputable def adding (v : model.names.Quantity) : Finset model.names.Chance :=
  {sort | ∃ p ∈ steady v, model.gainOf p sort ≠ 0}

/-- **Divisions feed the quantity `v`** in a strain, by what the check says of them or by growth
itself. -/
def Feeds (v : model.names.Quantity) (n : Fin model.names.strains) : Prop :=
  model.dividing n v ⊆ model.production v ∨
    (model.growthRise n).map (· + of v) ⊆ model.production v

/-- **Growth is at most in proportion to counts that rise steadily**, and all else that it reads
feeds the quantity from outside of its loop. -/
private theorem growth_reads (tame : model.isTame) {v : model.names.Quantity}
    {n : Fin model.names.strains} (feeds : Feeds v n) {t : model.names.Monomial}
    (t_mem : t ∈ model.growthRise n) :
    ∃ few : Finset model.names.Quantity, few ⊆ (steady v).image .count ∧ ∑ w ∈ few, t w ≤ 1 ∧
      ∀ w, t w ≠ 0 → w ∉ few → w ∈ model.feeders v ∧ w ∉ model.loop v := by
  have plain (made : t + of v ∈ model.production v) :
      ∃ few : Finset model.names.Quantity, few ⊆ (steady v).image .count ∧ ∑ w ∈ few, t w ≤ 1 ∧
        ∀ w, t w ≠ 0 → w ∉ few → w ∈ model.feeders v ∧ w ∉ model.loop v :=
    ⟨∅, Finset.empty_subset _, by simp, fun w reads _ => feeds_of_mem tame made reads⟩
  rcases feeds with divides | grows
  swap
  · exact plain (grows (List.mem_map_of_mem (f := (· + of v)) t_mem))
  have made (s) (s_mem : s ∈ if ∑ p, t (.count p) ≤ 1 then
      (t.uncounted + of v) :: (List.finRange _).flatMap fun p =>
        if t (.count p) = 0 then [] else (model.raising p).map (· + of v)
      else [t + of v]) : s ∈ model.production v :=
    divides (List.mem_flatMap.mpr ⟨t, t_mem, s_mem⟩)
  by_cases linear : ∑ p, t (.count p) ≤ 1
  swap
  · rw [ite_eq_right linear] at made
    exact plain (made _ (List.mem_singleton_self _))
  rw [ite_eq_left linear] at made
  have injective : Function.Injective
      (Document.Quantity.count : Fin model.names.properties → model.names.Quantity) :=
    fun _ _ same => Document.Quantity.count.inj same
  refine ⟨({p | t (.count p) ≠ 0} : Finset (Fin model.names.properties)).image .count,
    Finset.image_subset_image fun p p_mem => ?_, ?_, fun w reads out => ?_⟩
  · simp only [steady, Finset.mem_filter, Finset.mem_univ, true_and] at p_mem ⊢
    refine fun s s_mem => made _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩))
    rw [ite_eq_right p_mem]
    exact List.mem_map_of_mem (f := (· + of v)) s_mem
  · rw [Finset.sum_image injective.injOn]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans linear
  · have first := made _ List.mem_cons_self
    cases w with
    | count p => exact absurd (Finset.mem_image.mpr ⟨p, by simpa using reads, rfl⟩) out
    | signal | species | length | biomass | colony => exact feeds_of_mem tame first reads

/-- **A cell grows at most in proportion** to one more than the molecules it holds of the counts
that rise steadily, where what feeds the quantity from outside is at most `K`. -/
theorem exists_growing_le (limits : model.Limits) (sound : model.isSound)
    (v : model.names.Quantity) (K : ℝ) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (reach : ℝ) (now : model.Posture),
      InRange limits reach now.toState → model.Bears now →
      (∀ w ∈ model.feeders v, w ∉ model.loop v → quantities now.toState reach w ≤ K) →
      ∀ i : now.alive, Feeds v (now.cell i).mark.strain →
        model.growing now i ≤ G * (1 + stock v (now.cell i)) := by
  have tame : model.isTame := isTame_of_isSound sound
  obtain ⟨C, C_nonneg, growth⟩ := exists_growth_le_of_cell limits sound K
  let bound (t : model.names.Monomial) : ℝ := ∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ)
  have bound_nonneg t : 0 ≤ bound t := Finset.prod_nonneg fun w _ =>
    Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  let D (n : Fin model.names.strains) : ℝ :=
    ((model.growthRise n).map bound).sum
  have D_nonneg n : 0 ≤ D n := List.sum_nonneg (by simpa using fun t _ => bound_nonneg t)
  refine ⟨C * ∑ n, D n, mul_nonneg C_nonneg (Finset.sum_nonneg fun n _ => D_nonneg n),
    fun reach now range bears outside i feeds => ?_⟩
  set y := quantitiesOf now.toState reach i
  have y_nonneg : 0 ≤ y := range.quantitiesOf_nonneg i
  have small w (feeds : w ∈ model.feeders v ∧ w ∉ model.loop v) : y w ≤ K :=
    (quantitiesOf_le _ _ i w).trans (outside w feeds.1 feeds.2)
  have rate := growth reach now range bears i fun t t_mem w hidden => by
    obtain ⟨few, _, linear, others⟩ := growth_reads tame feeds t_mem
    refine small w (others w (by simp [hidden]) fun inside => ?_)
    have := (Finset.single_le_sum (f := t) (fun _ _ => zero_le) inside).trans linear
    rw [hidden] at this
    exact absurd (top_le_iff.mp this) WithTop.one_ne_top
  have stock_nonneg := stock_nonneg v (now.cell i)
  have total_le : total (model.growthRise (now.cell i).mark.strain) y ≤
      D (now.cell i).mark.strain * (1 + stock v (now.cell i)) := by
    change (List.map _ _).sum ≤ (List.map _ _).sum * _
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum fun t t_mem => ?_
    obtain ⟨few, subset, linear, others⟩ := growth_reads tame feeds t_mem
    refine (value_le_of_sum_le K y_nonneg linear fun w reads out =>
      small w (others w reads out)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (bound_nonneg t))
    refine (Finset.sum_le_sum_of_subset_of_nonneg subset fun w _ _ => y_nonneg w).trans_eq ?_
    exact Finset.sum_image fun _ _ _ _ same => Document.Quantity.count.inj same
  refine rate.trans ((mul_le_mul_of_nonneg_left (total_le.trans ?_) C_nonneg).trans_eq
    (mul_assoc _ _ _).symm)
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := D) (fun n _ => D_nonneg n)
    (Finset.mem_univ _)) (by linarith)

/-- **The events that add to the counts follow each other at a bounded rate**, where what feeds the
quantity from outside is at most `K`. -/
theorem exists_adding_le (limits : model.Limits) (sound : model.isSound)
    (v : model.names.Quantity) (K : ℝ) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (reach : ℝ) (now : model.Posture),
      InRange limits reach now.toState → model.Bears now →
      (∀ w ∈ model.feeders v, w ∉ model.loop v → quantities now.toState reach w ≤ K) →
      ∀ i : now.alive, ∑ sort ∈ adding v, model.hazard now i sort ≤ Λ := by
  have tame : model.isTame := isTame_of_isSound sound
  choose C C_nonneg adds using fun p => exists_reacting_le limits sound p K
  choose D D_nonneg small using fun p => exists_total_le_of_le (model.raising p) K
  have product_nonneg p : 0 ≤ C p * D p := mul_nonneg (C_nonneg p) (D_nonneg p)
  refine ⟨∑ p, C p * D p, Finset.sum_nonneg fun p _ => product_nonneg p,
    fun reach now range bears outside i => ?_⟩
  have pool p (p_mem : p ∈ steady v) :
      ∑ sort, model.gainOf p sort * model.hazard now i sort ≤ C p * D p := by
    have made := (Finset.mem_filter.mp p_mem).2
    have read : ∀ t ∈ model.raising p, ∀ w, t w ≠ 0 → quantities now.toState reach w ≤ K :=
      fun t t_mem w reads => by
        have feeds := feeds_of_mem tame (made t t_mem) reads
        exact outside w feeds.1 feeds.2
    exact (adds p reach now range bears (fun t t_mem w hidden =>
      read t t_mem w (by simp [hidden])) i).trans
        (mul_le_mul_of_nonneg_left (small p _ range.quantities_nonneg read) (C_nonneg p))
  have nonneg p sort : 0 ≤ (model.gainOf p sort : ℝ) * model.hazard now i sort :=
    mul_nonneg (Nat.cast_nonneg _) (model.hazard_nonneg now i sort)
  calc ∑ sort ∈ adding v, model.hazard now i sort
      ≤ ∑ sort ∈ adding v, ∑ p ∈ steady v, model.gainOf p sort * model.hazard now i sort := by
        refine Finset.sum_le_sum fun sort sort_mem => ?_
        obtain ⟨p, p_mem, gains⟩ := (Finset.mem_filter.mp sort_mem).2
        refine le_trans ?_ (Finset.single_le_sum (fun p _ => nonneg p sort) p_mem)
        exact le_mul_of_one_le_left (model.hazard_nonneg now i sort)
          (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr gains))
    _ ≤ ∑ sort, ∑ p ∈ steady v, model.gainOf p sort * model.hazard now i sort :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun sort _ _ => Finset.sum_nonneg fun p _ => nonneg p sort
    _ = ∑ p ∈ steady v, ∑ sort, model.gainOf p sort * model.hazard now i sort :=
        Finset.sum_comm
    _ ≤ ∑ p ∈ steady v, C p * D p := Finset.sum_le_sum pool
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun p _ _ => product_nonneg p

/-! ### Counting the divisions -/

/-- **How fast a line of cells may go**: how many times shorter a daughter is, the greatest rate of
growth of a cell without molecules, the rate of the events that add molecules and how many each
adds, and the greatest length, wait, and number of molecules of a cell at the start. -/
structure Pace where
  /-- how many times shorter a daughter is than her parent -/
  σ : ℝ
  /-- the greatest rate of growth, for each molecule and one more -/
  G : ℝ
  /-- the rate at which the events that add molecules follow each other -/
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

/-- **What is known of a cell with `m` divisions behind it** at the time `τ`. Behind it are also `n`
random events that added molecules, and the waits for these and the present one add up to at most
`U + Λ τ`. It has at most `P + ν n` molecules, and has been stretched no faster than these allow. -/
def IsCounted (draws : Draws model.names.Chance) (start : model.State)
    (v : model.names.Quantity) (pace : Pace) (τ : ℝ) (name : Name) (cell : model.names.Cell)
    (m : ℕ) : Prop :=
  ∃ (first : start.alive) (c : model.names.Chance → ℕ) (n : ℕ) (W : ℝ),
    draws.IsPast (adding v) first (start.cell first).chances name c m n W ∧
    (∀ sort ∈ adding v, c sort = cell.chances sort) ∧
    W + ∑ sort ∈ adding v, cell.waited sort ≤ pace.U + pace.Λ * τ ∧
    stock v cell ≤ pace.P + pace.ν * n ∧
    pace.σ ^ m * cell.rest.L ≤
      pace.L₀ * Real.exp (pace.G * (1 + (pace.P + pace.ν * n)) * τ)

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
    (waited : ∑ sort ∈ adding v, (start.cell i).waited sort ≤ pace.U)
    (holds : stock v (start.cell i) ≤ pace.P) (length : (start.cell i).rest.L ≤ pace.L₀) :
    IsCounted draws start v pace 0 i (start.cell i) 0 :=
  ⟨i, _, 0, 0, .start, fun _ _ => rfl, by simpa using waited, by simpa using holds,
    by simpa using length⟩

/-- **Between events** a cell is stretched as fast as its molecules allow, and waits. -/
theorem evolve (counted : IsCounted draws start v pace τ name cell m) {t : ℝ} (t_nonneg : 0 ≤ t)
    (mark : cell'.mark = cell.mark) (chances : cell'.chances = cell.chances)
    (waited : ∑ sort ∈ adding v, cell'.waited sort ≤
      ∑ sort ∈ adding v, cell.waited sort + pace.Λ * t)
    (length : cell'.rest.L ≤ cell.rest.L * Real.exp (pace.G * (1 + stock v cell) * t)) :
    IsCounted draws start v pace (τ + t) name cell' m := by
  obtain ⟨first, c, n, W, past, same, waits, holds, stretched⟩ := counted
  refine ⟨first, c, n, W, past, by rwa [chances], by linarith, by rwa [stock, mark], ?_⟩
  have power : 0 ≤ pace.σ ^ m := pow_nonneg (zero_le_one.trans pace.one_lt.le) m
  have faster : Real.exp (pace.G * (1 + stock v cell) * t) ≤
      Real.exp (pace.G * (1 + (pace.P + pace.ν * n)) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) pace.G_nonneg) t_nonneg)
  calc pace.σ ^ m * cell'.rest.L
      ≤ pace.σ ^ m * (cell.rest.L * Real.exp (pace.G * (1 + (pace.P + pace.ν * n)) * t)) :=
        mul_le_mul_of_nonneg_left (length.trans
          (mul_le_mul_of_nonneg_left faster cell.rest.L_pos.le)) power
    _ = pace.σ ^ m * cell.rest.L * Real.exp (pace.G * (1 + (pace.P + pace.ν * n)) * t) := by ring
    _ ≤ pace.L₀ * Real.exp (pace.G * (1 + (pace.P + pace.ν * n)) * τ) *
          Real.exp (pace.G * (1 + (pace.P + pace.ν * n)) * t) :=
        mul_le_mul_of_nonneg_right stretched (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- **A cell that keeps its counts, waits, and length** stays counted. -/
theorem keep (counted : IsCounted draws start v pace τ name cell m)
    (property : cell'.mark.property = cell.mark.property) (chances : cell'.chances = cell.chances)
    (waited : cell'.waited = cell.waited) (length : cell'.rest.L = cell.rest.L) :
    IsCounted draws start v pace τ name cell' m := by
  obtain ⟨first, c, n, W, past, same, waits, holds, stretched⟩ := counted
  exact ⟨first, c, n, W, past, by rwa [chances], by rwa [waited], by rwa [stock, property],
    by rwa [length]⟩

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
    fun sort _ => by rw [daughter.chances_eq], ?_, ?_, ?_⟩
  · have := Finset.sum_nonneg fun sort (_ : sort ∈ adding v) => waited_nonneg sort
    simp only [daughter.waited_eq, Pi.zero_apply, Finset.sum_const_zero]
    linarith
  · refine le_trans (Finset.sum_le_sum fun p _ => ?_) holds
    rw [daughter.property_eq]
    exact Nat.cast_le.mpr (limits.poolOf_deals _ p _ _ _ second)
  · rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left shorter power).trans stretched

/-- **At a random event** a cell gains at most what the event adds, and its wait is over. -/
theorem strike (counted : IsCounted draws start v pace τ name cell m) (τ_nonneg : 0 ≤ τ)
    (gains : ∀ sort, ∑ p ∈ steady v, (model.gainOf p sort : ℝ) ≤ pace.ν)
    {sort : model.names.Chance} (u : ℕ → unitInterval)
    (long : draws.wait name cell sort ≤ cell.waited sort) :
    IsCounted draws start v pace τ name (model.struck cell sort u) m := by
  obtain ⟨first, c, n, W, past, same, waits, holds, stretched⟩ := counted
  have struck := model.isStruck_struck cell sort u
  have L_eq : (model.struck cell sort u).rest.L = cell.rest.L := by
    unfold Rod.L
    rw [struck.l_eq, struck.r_eq]
  have more : stock v (model.struck cell sort u) ≤
      stock v cell + ∑ p ∈ steady v, (model.gainOf p sort : ℝ) := by
    unfold stock
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [model.mark_struck]
    exact_mod_cast model.poolOf_propertyAfter_le p cell.mark sort
  by_cases adds : sort ∈ adding v
  · refine ⟨first, Function.update c sort (c sort + 1), n + 1,
      W + (draws (name, some (sort, c sort))).1,
      past.strike adds (Function.update_self ..) (fun other ne => Function.update_of_ne ne ..),
      fun other other_mem => ?_, ?_, ?_, ?_⟩
    · rw [struck.chances_eq, Cell.struck]
      by_cases eq : other = sort
      · subst eq
        simp only [Function.update_self, same other other_mem]
      · simp only [Function.update_of_ne eq, same other other_mem]
    · rw [struck.waited_eq, Cell.struck, same sort adds]
      have whole := Finset.add_sum_erase _ cell.waited adds
      have rest : ∑ other ∈ adding v, Function.update cell.waited sort 0 other =
          ∑ other ∈ (adding v).erase sort, cell.waited other := by
        rw [← Finset.add_sum_erase _ _ adds, Function.update_self, zero_add]
        exact Finset.sum_congr rfl fun other other_mem =>
          Function.update_of_ne (Finset.ne_of_mem_erase other_mem) ..
      change (draws (name, some (sort, cell.chances sort))).1 ≤ _ at long
      rw [rest]
      linarith
    · push_cast
      linarith [gains sort]
    · rw [L_eq]
      refine stretched.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ pace.G_nonneg) τ_nonneg))
          pace.L₀_nonneg)
      push_cast
      linarith [pace.ν_nonneg]
  · have none : ∑ p ∈ steady v, (model.gainOf p sort : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun p p_mem => ?_
      by_contra some
      exact adds (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, p_mem, by exact_mod_cast some⟩)
    have ne {other} (other_mem : other ∈ adding v) : other ≠ sort :=
      fun same => adds (same ▸ other_mem)
    refine ⟨first, c, n, W, past, fun other other_mem => ?_, ?_, by linarith, by rwa [L_eq]⟩
    · rw [struck.chances_eq, Cell.struck]
      simp only [Function.update_of_ne (ne other_mem), same other other_mem]
    · rw [struck.waited_eq, Cell.struck]
      refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun other other_mem => ?_)) waits
      exact Function.update_of_ne (ne other_mem) ..

/-- **A line has only so many divisions** up to the time `T`. -/
theorem exists_le (draws : Draws model.names.Chance) (endless : draws.IsEndless)
    (start : model.State) (v : model.names.Quantity) (pace : Pace) {thin : ℝ}
    (thin_pos : 0 < thin) (T : ℝ) : ∃ M : ℕ, ∀ {τ name cell m},
      IsCounted draws start v pace τ name cell m → τ ≤ T → thin ≤ cell.rest.L →
        (∀ sort, 0 ≤ cell.waited sort) → m ≤ M := by
  have log_pos := Real.log_pos pace.one_lt
  have T_nonneg := abs_nonneg T
  have P_nonneg := pace.P_nonneg
  have G_nonneg := pace.G_nonneg
  have ν_nonneg := pace.ν_nonneg
  set a := ⌈(|Real.log (pace.L₀ / thin)| + pace.G * (1 + pace.P) * |T|) / Real.log pace.σ⌉₊
  set b := ⌈pace.G * pace.ν * |T| / Real.log pace.σ⌉₊
  choose most few using fun first : start.alive =>
    endless.lines (adding v) first (start.cell first).chances b a (pace.U + pace.Λ * T)
  refine ⟨a + b * ∑ first, most first, fun {τ name cell m} counted τ_le thick waited_nonneg => ?_⟩
  obtain ⟨first, c, n, W, past, same, waits, holds, stretched⟩ := counted
  have linear : m ≤ a + b * n := by
    have power : 0 < pace.σ ^ m := pow_pos (one_pos.trans pace.one_lt) m
    set g := pace.G * (1 + (pace.P + pace.ν * n)) with g_eq
    have g_nonneg : 0 ≤ g := by positivity
    have τ_le' : g * τ ≤ g * |T| := mul_le_mul_of_nonneg_left (τ_le.trans (le_abs_self T)) g_nonneg
    have long : pace.σ ^ m * thin ≤ pace.L₀ * Real.exp (g * |T|) :=
      (mul_le_mul_of_nonneg_left thick power.le).trans (stretched.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr τ_le') pace.L₀_nonneg))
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
      (Nat.le_ceil (pace.G * pace.ν * |T| / Real.log pace.σ))) (Nat.cast_nonneg (α := ℝ) n)
    have whole : (m : ℝ) * Real.log pace.σ ≤ (a + b * n : ℕ) * Real.log pace.σ := by
      push_cast
      rw [g_eq] at logs
      linarith [le_abs_self (Real.log (pace.L₀ / thin))]
    exact_mod_cast le_of_mul_le_mul_right whole log_pos
  have waited := Finset.sum_nonneg fun sort (_ : sort ∈ adding v) => waited_nonneg sort
  have late := mul_le_mul_of_nonneg_left τ_le pace.Λ_nonneg
  have n_le := few first past linear (by linarith)
  exact linear.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b (n_le.trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ first)))) a)

end IsCounted

end Model

end MicroSimulator

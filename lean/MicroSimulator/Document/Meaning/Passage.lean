module

public import MicroSimulator.Document.Check.Passage /- isWay -/
public import MicroSimulator.Document.Meaning.Gap /- Shape.region, Lattice.gap_mem -/
public import MicroSimulator.Flow.Shallow.Passage /- Leads -/

/-!
# A way through a chamber is one

`Lattice.isWay` is a computation on fractions. This module proves what it means: where it finds a
way from one port to another, some flow enters by the first and leaves by the second,
`Lattice.exists_flow_of_isWay`.

A column that touches no wall is a box of fluid, `boxRegion_subset_of_isFree`, so within it every
face leads to every other. Two columns side by side share a face. The first face of the way lies in
the one port and the last in the other, and the ports are open there, `Wall.mem_port`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

/-! ### Faces -/

/-- **A field that has one value on a face** has that mean over it. -/
theorem faceMean_eq {a b : Fin 3 → ℝ} (ordered : ∀ i, a i < b i) {i : Fin 3} {c : ℝ}
    (c_mem : c ∈ Icc (a i) (b i)) {φ : ℝ³ → ℝ} {v : ℝ}
    (value : ∀ x ∈ closure (boxRegion a b), x i = c → φ x = v) : faceMean a b i c φ = v := by
  have rest_pos : 0 < ∏ j, (b (i.succAbove j) - a (i.succAbove j)) :=
    Finset.prod_pos fun j _ => sub_pos.mpr (ordered _)
  have same : faceIntegral a b i c φ =
      ∫ _ in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), v :=
    setIntegral_congr_fun measurableSet_Icc fun y y_mem =>
      value _ (facePoint_mem_closure ordered i c_mem y_mem) (facePoint_apply_same i c y)
  have size := Real.volume_Icc_pi_toReal (a := a ∘ i.succAbove) (b := b ∘ i.succAbove)
    fun j => (ordered _).le
  rw [faceMean, same, setIntegral_const, measureReal_def, size, smul_eq_mul, ← mul_assoc]
  exact (congrArg (· * v) (inv_mul_cancel₀ rest_pos.ne')).trans (one_mul v)

namespace Document

/-! ### Walls -/

namespace Wall

variable {device : Device ℕ} {a b : Fin 3 → ℚ}

/-- **What a wall spares is fluid.** -/
theorem subset_cut {wall : Wall} (spared : wall.spares a b)
    (inside : boxRegion (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ⊆ device.Ω) :
    boxRegion (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ⊆ (wall.cut device).Ω := by
  cases wall with
  | plane | sphere => exact inside
  | box center half holdsCells =>
    cases holdsCells with
    | true =>
      simp only [spares, decide_eq_true_eq] at spared
      refine fun x x_mem => ⟨inside x_mem, fun i => ?_⟩
      have low : ((center i : ℝ) - (half i : ℚ)) ≤ a i := by exact_mod_cast (spared i).1
      have high : (b i : ℝ) ≤ (center i : ℝ) + (half i : ℚ) := by exact_mod_cast (spared i).2
      exact ⟨low.trans_lt (x_mem i).1, (x_mem i).2.trans_le high⟩
    | false =>
      simp only [spares, decide_eq_true_eq] at spared
      obtain ⟨i, apart⟩ := spared
      refine fun x x_mem => ⟨inside x_mem, fun near => ?_⟩
      have ordered (i : Fin 3) : (center i : ℝ) - (half i : ℚ) < (center i : ℝ) + (half i : ℚ) := by
        have : (0 : ℝ) < (half i : ℚ) := Rat.cast_pos.mpr (half i).2
        linarith
      obtain ⟨low, high⟩ := (closure_boxRegion ordered).subset near
      have low := low i
      have high := high i
      rcases apart with apart | apart
      · have : (b i : ℝ) ≤ (center i : ℝ) - (half i : ℚ) := by exact_mod_cast apart
        exact absurd ((x_mem i).2.trans_le this) (not_lt.mpr low)
      · have : (center i : ℝ) + (half i : ℚ) ≤ a i := by exact_mod_cast apart
        exact absurd (this.trans_lt (x_mem i).1) (not_lt.mpr high)
  | cylinder center radius half holdsCells =>
    have radius_pos : (0 : ℝ) < (radius : ℚ) := Rat.cast_pos.mpr radius.2
    let o : ℝ³ := WithLp.toLp 2 fun i => (center i : ℝ)
    have side (x : ℝ³) :
        ‖planar (x - o)‖ ^ 2 = (x 0 - center 0) ^ 2 + (x 1 - center 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [planar, o, Fin.sum_univ_two]
    cases holdsCells with
    | true =>
      simp only [spares, decide_eq_true_eq] at spared
      obtain ⟨low, high, near⟩ := spared
      refine fun x x_mem => ⟨inside x_mem, ?_, ?_⟩
      · refine lt_of_pow_lt_pow_left₀ 2 radius_pos.le ?_
        rw [side]
        have within (i : Fin 3) : (x i - center i) ^ 2 ≤
            (max |(a i : ℝ) - center i| |(b i : ℝ) - center i|) ^ 2 := by
          refine sq_le_sq' ?_ ?_
          · linarith [(x_mem i).1, neg_abs_le ((a i : ℝ) - center i),
              le_max_left |(a i : ℝ) - center i| |(b i : ℝ) - center i|]
          · linarith [(x_mem i).2, le_abs_self ((b i : ℝ) - center i),
              le_max_right |(a i : ℝ) - center i| |(b i : ℝ) - center i|]
        exact (add_le_add (within 0) (within 1)).trans_lt (by exact_mod_cast near)
      · have low : (center 2 : ℝ) - (half : ℚ) ≤ a 2 := by exact_mod_cast low
        have high : (b 2 : ℝ) ≤ (center 2 : ℝ) + (half : ℚ) := by exact_mod_cast high
        change |x 2 - (center 2 : ℝ)| < _
        exact abs_lt.mpr ⟨by linarith [(x_mem 2).1], by linarith [(x_mem 2).2]⟩
    | false =>
      simp only [spares, decide_eq_true_eq] at spared
      refine fun x x_mem => ⟨inside x_mem, fun near => ?_⟩
      have near : ‖planar (x - o)‖ ≤ (radius : ℚ) ∧ |x 2 - (center 2 : ℝ)| ≤ (half : ℚ) := by
        exact (closure_dishRegion radius_pos (Rat.cast_pos.mpr half.2)).subset near
      obtain ⟨flat, height⟩ := near
      obtain ⟨below, above⟩ := abs_le.mp height
      rcases spared with apart | apart | apart
      · have : (b 2 : ℝ) ≤ (center 2 : ℝ) - (half : ℚ) := by exact_mod_cast apart
        linarith [(x_mem 2).2]
      · have : (center 2 : ℝ) + (half : ℚ) ≤ a 2 := by exact_mod_cast apart
        linarith [(x_mem 2).1]
      · have far (i : Fin 3) : (max 0 (max ((a i : ℝ) - center i) (center i - b i))) ^ 2 ≤
            (x i - center i) ^ 2 := by
          rw [← sq_abs (x i - center i)]
          refine pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _) (max_le ?_ ?_)) 2
          · linarith [(x_mem i).1, le_abs_self (x i - center i)]
          · linarith [(x_mem i).2, neg_abs_le (x i - center i)]
        have apart : ((radius : ℚ) : ℝ) ^ 2 <
            (max 0 (max ((a 0 : ℝ) - center 0) (center 0 - b 0))) ^ 2 +
              (max 0 (max ((a 1 : ℝ) - center 1) (center 1 - b 1))) ^ 2 := by
          exact_mod_cast apart
        have := pow_le_pow_left₀ (norm_nonneg _) flat 2
        rw [side] at this
        linarith [far 0, far 1]

/-- What every wall spares is fluid. -/
theorem subset_cutAll {walls : List Wall} (spares : walls.all (·.spares a b))
    (inside : boxRegion (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ⊆ device.Ω) :
    boxRegion (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ⊆ (cutAll device walls).Ω := by
  induction walls with
  | nil => exact inside
  | cons wall walls left =>
    simp only [List.all_cons, Bool.and_eq_true] at spares
    exact subset_cut spares.1 (left spares.2)

/-- **A port stays open where there is fluid behind it.** -/
theorem mem_port {walls : List Wall} {n : ℕ} {x : ℝ³} (x_mem : x ∈ device.port n)
    (behind : x ∈ closure (cutAll device walls).Ω) : x ∈ (cutAll device walls).port n := by
  induction walls with
  | nil => exact x_mem
  | cons wall walls left =>
    have before := left (closure_mono wall.cut_subset behind)
    have outside : x ∉ (cutAll device walls).Ω := by
      have := (cutAll device walls).port_subset n before
      rw [(cutAll device walls).open_Ω.frontier_eq] at this
      exact this.2
    have on : x ∈ frontier (wall.cut (cutAll device walls)).Ω := by
      rw [(wall.cut _).open_Ω.frontier_eq]
      exact ⟨behind, fun inside => outside (wall.cut_subset inside)⟩
    change x ∈ (wall.cut (cutAll device walls)).port n
    cases wall with
    | plane | sphere => exact before
    | box | cylinder =>
      simp only [cut] at on ⊢
      split_ifs at on ⊢ <;> exact ⟨before, on⟩

end Wall

/-! ### Columns -/

namespace Lattice

variable {lattice : Lattice} {walls : List Wall} {column next : Column}

/-- The lower corner of a column, as a point of space. -/
noncomputable def columnLow (lattice : Lattice) (walls : List Wall) (column : Column)
    (i : Fin 3) : ℝ :=
  lattice.lower (lattice.layer walls) column i

/-- Its upper corner. -/
noncomputable def columnHigh (lattice : Lattice) (walls : List Wall) (column : Column)
    (i : Fin 3) : ℝ :=
  lattice.upper (lattice.layer walls) column i

/-- A column has a width along each axis. -/
theorem columnLow_lt_columnHigh (i : Fin 3) :
    lattice.columnLow walls column i < lattice.columnHigh walls column i := by
  have h0 := (lattice.spacing 0).2
  have h1 := (lattice.spacing 1).2
  refine Rat.cast_lt.mpr ?_
  fin_cases i
  · change lattice.bottom 0 + column.1 * (lattice.spacing 0 : ℚ) <
      lattice.bottom 0 + (column.1 + 1) * (lattice.spacing 0 : ℚ)
    linarith
  · change lattice.bottom 1 + column.2 * (lattice.spacing 1 : ℚ) <
      lattice.bottom 1 + (column.2 + 1) * (lattice.spacing 1 : ℚ)
    linarith
  · exact lt_add_of_pos_right _ (lattice.lowest walls).2

/-- The fluid is nowhere deeper than the gap. -/
theorem lowest_le_depth : lattice.lowest walls ≤ lattice.depth walls := by
  unfold lowest
  generalize lattice.gap walls = gap
  generalize lattice.depth walls = whole
  induction walls with
  | nil => exact le_rfl
  | cons wall walls most =>
    simp only [List.foldr_cons]
    cases wall.clearance gap with
    | none => exact most
    | some => exact (min_le_right _ _).trans most

/-- **A free column is fluid.** -/
theorem boxRegion_subset_of_isFree (wide : (lattice.gap walls).1 < (lattice.gap walls).2)
    (free : lattice.isFree walls column) {device : Device ℕ}
    (whole : device.Ω = boxRegion lattice.low lattice.high) :
    boxRegion (lattice.columnLow walls column) (lattice.columnHigh walls column) ⊆
      (Wall.cutAll device walls).Ω := by
  simp only [isFree, Bool.and_eq_true, decide_eq_true_eq] at free
  obtain ⟨⟨first, second⟩, spares⟩ := free
  refine Wall.subset_cutAll spares ?_
  rw [whole]
  obtain ⟨above, below⟩ := lattice.gap_mem walls
  have top : (lattice.layer walls).2 ≤ lattice.top 2 := by
    have most : (lattice.lowest walls : ℚ) ≤ lattice.depth walls := lattice.lowest_le_depth
    rw [depth, dite_eq_left wide] at most
    exact (le_sub_iff_add_le'.mp most).trans below
  have within (n N : ℕ) (h : ℚ) (h_pos : 0 < h) (less : n < N) :
      (n : ℚ) * h ≥ 0 ∧ ((n : ℚ) + 1) * h ≤ N * h :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast less) h_pos.le⟩
  obtain ⟨from0, to0⟩ := within _ _ _ (lattice.spacing 0).2 first
  obtain ⟨from1, to1⟩ := within _ _ _ (lattice.spacing 1).2 second
  have corner (i : Fin 3) : lattice.bottom i ≤ lattice.lower (lattice.layer walls) column i ∧
      lattice.upper (lattice.layer walls) column i ≤ lattice.top i := by
    fin_cases i
    · exact ⟨le_add_of_nonneg_right from0, add_le_add_right to0 _⟩
    · exact ⟨le_add_of_nonneg_right from1, add_le_add_right to1 _⟩
    · exact ⟨above, top⟩
  refine fun x x_mem i => ⟨?_, ?_⟩
  · exact (Rat.cast_le.mpr (corner i).1).trans_lt (x_mem i).1
  · exact (x_mem i).2.trans_le (Rat.cast_le.mpr (corner i).2)

/-- The mean of a field over the face of a column across the axis `i`. -/
noncomputable def mean (lattice : Lattice) (walls : List Wall) (column : Column) (i : Fin 3)
    (upper : Bool) : (ℝ³ → ℝ) → ℝ :=
  faceMean (lattice.columnLow walls column) (lattice.columnHigh walls column) i
    (if upper then lattice.columnHigh walls column i else lattice.columnLow walls column i)

/-- **Columns side by side share a face.** -/
theorem exists_mean_eq (beside : isBeside column next) :
    ∃ i upper upper', lattice.mean walls column i upper = lattice.mean walls next i upper' := by
  have along {i : Fin 3} {column next : Column}
      (others : ∀ j, lattice.columnLow walls column (i.succAbove j) =
        lattice.columnLow walls next (i.succAbove j) ∧
          lattice.columnHigh walls column (i.succAbove j) =
            lattice.columnHigh walls next (i.succAbove j))
      (joined : lattice.columnHigh walls column i = lattice.columnLow walls next i) :
      lattice.mean walls column i true = lattice.mean walls next i false := by
    funext φ
    have low : lattice.columnLow walls column ∘ i.succAbove =
        lattice.columnLow walls next ∘ i.succAbove := funext fun j => (others j).1
    have high : lattice.columnHigh walls column ∘ i.succAbove =
        lattice.columnHigh walls next ∘ i.succAbove := funext fun j => (others j).2
    unfold mean faceMean faceIntegral
    simp only [ite_true, Bool.false_eq_true, ite_false, low, high, joined,
      fun j => (others j).1, fun j => (others j).2]
  have first (m n : ℕ) : lattice.mean walls (m, n) 0 true = lattice.mean walls (m + 1, n) 0 false :=
    along (fun j => by fin_cases j <;> exact ⟨rfl, rfl⟩)
      (by simp [columnLow, columnHigh, lower, upper])
  have second (m n : ℕ) :
      lattice.mean walls (m, n) 1 true = lattice.mean walls (m, n + 1) 1 false :=
    along (fun j => by fin_cases j <;> exact ⟨rfl, rfl⟩)
      (by simp [columnLow, columnHigh, lower, upper])
  obtain ⟨m, n⟩ := column
  obtain ⟨m', n'⟩ := next
  simp only [isBeside, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq] at beside
  rcases beside with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact ⟨0, true, false, first _ _⟩
  · exact ⟨0, false, true, (first _ _).symm⟩
  · exact ⟨1, true, false, second _ _⟩
  · exact ⟨1, false, true, (second _ _).symm⟩

variable {names : Vocabulary} {start goal : Port names}

/-- The mean of a field over the face of a column that lies in the side of a port. -/
noncomputable def meanAt (lattice : Lattice) (walls : List Wall) (port : Port names)
    (column : Column) : (ℝ³ → ℝ) → ℝ :=
  lattice.mean walls column port.side.axis port.side.upper

/-- **What is left of a way leads to its goal**, whatever reservoirs are behind the ports. -/
theorem leads_of_isRest (wide : (lattice.gap walls).1 < (lattice.gap walls).2)
    {device : Device ℕ} (whole : device.Ω = boxRegion lattice.low lattice.high)
    {rest : List Column} (isRest : lattice.isRest walls goal column rest)
    (reservoirs : Reservoirs (Wall.cutAll device walls).port) (i : Fin 3) (upper : Bool) :
    ∃ last, lattice.isFree walls last ∧ lattice.meets walls goal last ∧
      ((Wall.cutAll device walls).withReservoirs reservoirs).Leads
        (lattice.mean walls column i upper) (lattice.meanAt walls goal last) := by
  have bounded : Bornology.IsBounded (Wall.cutAll device walls).Ω :=
    (whole ▸ isBounded_boxRegion _ _).subset (Wall.cutAll_subset walls)
  have across {column : Column} (free : lattice.isFree walls column) (i j : Fin 3)
      (upper out : Bool) : ((Wall.cutAll device walls).withReservoirs reservoirs).Leads
        (lattice.mean walls column i upper) (lattice.mean walls column j out) :=
    .box (device := (Wall.cutAll device walls).withReservoirs reservoirs) bounded
      columnLow_lt_columnHigh (boxRegion_subset_of_isFree wide free whole) i j upper out
  induction rest generalizing column i upper with
  | nil =>
    simp only [Lattice.isRest, Bool.and_eq_true] at isRest
    exact ⟨column, isRest.1, isRest.2, across isRest.1 _ _ _ _⟩
  | cons next rest farther =>
    simp only [Lattice.isRest, Bool.and_eq_true] at isRest
    obtain ⟨⟨free, beside⟩, isRest⟩ := isRest
    obtain ⟨j, out, into, same⟩ := lattice.exists_mean_eq (walls := walls) beside
    obtain ⟨last, last_free, meets, leads⟩ := farther isRest j into
    rw [← same] at leads
    exact ⟨last, last_free, meets, .trans (across free i j upper out) leads⟩

/-- **The face of a free column that meets a port lies in it**, so a field that stands at some level
there has that mean. -/
theorem meanAt_eq (wide : (lattice.gap walls).1 < (lattice.gap walls).2) {device : Device ℕ}
    (whole : device.Ω = boxRegion lattice.low lattice.high) (free : lattice.isFree walls column)
    {port : Port names} (meets : lattice.meets walls port column) {n : ℕ}
    (opens : device.port n = lattice.rectangle port) {level : ℕ → ℝ} {φ : ℝ³ → ℝ}
    (near : ∀ᶠ x in 𝓝ˢ ((Wall.cutAll device walls).port n), φ x = level n) :
    lattice.meanAt walls port column φ = level n := by
  obtain ⟨on, along⟩ := of_decide_eq_true meets
  have ordered := columnLow_lt_columnHigh (lattice := lattice) (walls := walls) (column := column)
  have fluid := boxRegion_subset_of_isFree wide free whole
  refine faceMean_eq ordered (by
    split_ifs
    exacts [right_mem_Icc.mpr (ordered _).le, left_mem_Icc.mpr (ordered _).le])
      fun x x_mem x_eq => ?_
  have behind := closure_mono fluid x_mem
  refine (eventually_nhdsSet_iff_forall.mp near x (Wall.mem_port ?_
    behind)).self_of_nhds
  rw [opens]
  refine ⟨closure_mono ((Wall.cutAll_subset walls).trans whole.subset) behind, fun i => ?_⟩
  by_cases across : i = port.side.axis
  · subst across
    rw [x_eq, opening, ite_eq_left rfl]
    cases upper : port.side.upper <;>
      simp only [upper, ite_true, Bool.false_eq_true, ite_false] at on ⊢
    · exact ⟨(congrArg _ on).ge, (congrArg _ on).le⟩
    · exact ⟨(congrArg _ on).ge, (congrArg _ on).le⟩
  · obtain ⟨low, high⟩ := (closure_boxRegion ordered).subset x_mem
    exact ⟨(Rat.cast_le.mpr (along i across).1).trans (low i),
      (high i).trans (Rat.cast_le.mpr (along i across).2)⟩

/-- **Along a way that is found there is a flow**, which enters by the port where it starts and
leaves by the one where it ends. -/
theorem exists_flow_of_isWay {way : List Column} (isWay : lattice.isWay walls start goal way)
    {device : Device ℕ} (whole : device.Ω = boxRegion lattice.low lattice.high) {m n : ℕ}
    (opens : device.port m = lattice.rectangle start)
    (opens' : device.port n = lattice.rectangle goal)
    (reservoirs : Reservoirs (Wall.cutAll device walls).port) :
    ∃ w : ((Wall.cutAll device walls).withReservoirs reservoirs).Flow, ∀ level,
      ∀ q ∈ ((Wall.cutAll device walls).withReservoirs reservoirs).untied.solutes level,
        ⟪q.snd, w.1⟫ = level n - level m := by
  cases way with
  | nil => simp [Lattice.isWay] at isWay
  | cons column rest =>
    simp only [Lattice.isWay, Bool.and_eq_true, decide_eq_true_eq] at isWay
    obtain ⟨⟨wide, meets⟩, isRest⟩ := isWay
    obtain ⟨last, last_free, last_meets, leads⟩ :=
      leads_of_isRest wide whole isRest reservoirs start.side.axis start.side.upper
    have free : lattice.isFree walls column := by
      cases rest <;> simp only [Lattice.isRest, Bool.and_eq_true] at isRest
      exacts [isRest.1, isRest.1.1]
    refine leads.exists_flow fun level φ test => ?_
    obtain ⟨_, near⟩ := test.at_port
    exact ⟨meanAt_eq wide whole free meets opens (near m),
      meanAt_eq wide whole last_free last_meets opens' (near n)⟩

end Lattice

end Document

end MicroSimulator

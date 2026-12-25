module

public import MicroSimulator.Document.Check.Passage /- isWay -/
public import MicroSimulator.Document.Meaning.Region /- Shape.region -/
public import MicroSimulator.Flow.Shallow.Passage /- Leads -/

/-!
# A way through a chamber is one

`Lattice.isWay` is a computation on fractions. This module proves what it means: where it finds a
way along an axis, a uniform flow along that axis gets through the device, `guide_ne_zero_of_isWay`.

A column that touches no wall is a box of fluid, `boxRegion_subset_of_isFree`, so within it every
face leads to every other. Two columns side by side share a face. The first face of the way lies in
the port at one end and the last in the port at the other, `mem_port`.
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

variable {device : Device Side} {a b : Fin 3 → ℚ}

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
        have closed : IsClosed {x : ℝ³ | ‖planar (x - o)‖ ≤ (radius : ℚ) ∧
            |(x - o) 2| ≤ (half : ℚ)} := by
          have offset : Continuous fun x : ℝ³ => x - o := continuous_id.sub continuous_const
          exact (isClosed_le (continuous_planar.comp offset).norm continuous_const).inter
            (isClosed_le ((PiLp.continuous_apply 2 _ 2).comp offset).abs continuous_const)
        exact closed.closure_subset_iff.mpr (fun y y_mem => ⟨y_mem.1.le, y_mem.2.le⟩) near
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
theorem mem_port {walls : List Wall} {side : Side} {x : ℝ³} (x_mem : x ∈ device.port side)
    (behind : x ∈ closure (cutAll device walls).Ω) : x ∈ (cutAll device walls).port side := by
  induction walls with
  | nil => exact x_mem
  | cons wall walls left =>
    have before := left (closure_mono wall.cut_subset behind)
    have outside : x ∉ (cutAll device walls).Ω := by
      have := (cutAll device walls).port_subset side before
      rw [(cutAll device walls).open_Ω.frontier_eq] at this
      exact this.2
    have on : x ∈ frontier (wall.cut (cutAll device walls)).Ω := by
      rw [(wall.cut _).open_Ω.frontier_eq]
      exact ⟨behind, fun inside => outside (wall.cut_subset inside)⟩
    change x ∈ (wall.cut (cutAll device walls)).port side
    cases wall with
    | plane | sphere => exact before
    | box | cylinder =>
      simp only [cut] at on ⊢
      split_ifs at on ⊢ <;> exact ⟨before, on⟩

end Wall

/-! ### Columns -/

namespace Lattice

variable {lattice : Lattice} {walls : List Wall} {axis : Fin 3} {column next : Column}

/-- The lower corner of a column, as a point of space. -/
noncomputable def columnLow (lattice : Lattice) (walls : List Wall) (column : Column)
    (i : Fin 3) : ℝ :=
  lattice.lower (lattice.gap walls) column i

/-- Its upper corner. -/
noncomputable def columnHigh (lattice : Lattice) (walls : List Wall) (column : Column)
    (i : Fin 3) : ℝ :=
  lattice.upper (lattice.gap walls) column i

/-- A column has a width along each axis, where the gap has a height. -/
theorem columnLow_lt_columnHigh (wide : (lattice.gap walls).1 < (lattice.gap walls).2) (i : Fin 3) :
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
  · exact wide

/-- The gap lies within the lattice. -/
theorem gap_mem (walls : List Wall) :
    lattice.bottom 2 ≤ (lattice.gap walls).1 ∧ (lattice.gap walls).2 ≤ lattice.top 2 := by
  induction walls with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons wall walls within =>
    obtain ⟨low, high⟩ := within
    cases wall with
    | plane | sphere => exact ⟨low, high⟩
    | box _ _ holdsCells | cylinder _ _ _ holdsCells =>
      cases holdsCells with
      | false => exact ⟨low, high⟩
      | true => exact ⟨low.trans (le_max_left _ _), (min_le_left _ _).trans high⟩

/-- **A free column is fluid.** -/
theorem boxRegion_subset_of_isFree (free : lattice.isFree walls column) {device : Device Side}
    (whole : device.Ω = boxRegion lattice.low lattice.high) :
    boxRegion (lattice.columnLow walls column) (lattice.columnHigh walls column) ⊆
      (Wall.cutAll device walls).Ω := by
  simp only [isFree, Bool.and_eq_true, decide_eq_true_eq] at free
  obtain ⟨⟨first, second⟩, spares⟩ := free
  refine Wall.subset_cutAll spares ?_
  rw [whole]
  obtain ⟨above, below⟩ := lattice.gap_mem walls
  have within (n N : ℕ) (h : ℚ) (h_pos : 0 < h) (less : n < N) :
      (n : ℚ) * h ≥ 0 ∧ ((n : ℚ) + 1) * h ≤ N * h :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast less) h_pos.le⟩
  obtain ⟨from0, to0⟩ := within _ _ _ (lattice.spacing 0).2 first
  obtain ⟨from1, to1⟩ := within _ _ _ (lattice.spacing 1).2 second
  have corner (i : Fin 3) : lattice.bottom i ≤ lattice.lower (lattice.gap walls) column i ∧
      lattice.upper (lattice.gap walls) column i ≤ lattice.top i := by
    fin_cases i
    · exact ⟨le_add_of_nonneg_right from0, add_le_add_right to0 _⟩
    · exact ⟨le_add_of_nonneg_right from1, add_le_add_right to1 _⟩
    · exact ⟨above, below⟩
  refine fun x x_mem i => ⟨?_, ?_⟩
  · rw [low_eq]
    exact (Rat.cast_le.mpr (corner i).1).trans_lt (x_mem i).1
  · rw [high_eq]
    exact (x_mem i).2.trans_le (Rat.cast_le.mpr (corner i).2)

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

/-- **What is left of a way leads to the far end.** -/
theorem leads_of_isRest (wide : (lattice.gap walls).1 < (lattice.gap walls).2)
    {device : Device Side} (whole : device.Ω = boxRegion lattice.low lattice.high)
    {rest : List Column} (isRest : lattice.isRest walls axis column rest) (i : Fin 3)
    (upper : Bool) : ∃ last, lattice.isFree walls last ∧
      number axis last + 1 = lattice.shape axis ∧ (Wall.cutAll device walls).Leads
        (lattice.mean walls column i upper) (lattice.mean walls last axis true) := by
  have bounded : Bornology.IsBounded (Wall.cutAll device walls).Ω :=
    (whole ▸ isBounded_boxRegion _ _).subset (Wall.cutAll_subset walls)
  induction rest generalizing column i upper with
  | nil =>
    simp only [Lattice.isRest, Bool.and_eq_true, decide_eq_true_eq] at isRest
    exact ⟨column, isRest.1, isRest.2, .box bounded (columnLow_lt_columnHigh wide)
      (boxRegion_subset_of_isFree isRest.1 whole) _ _ _ _⟩
  | cons next rest farther =>
    simp only [Lattice.isRest, Bool.and_eq_true] at isRest
    obtain ⟨⟨free, beside⟩, isRest⟩ := isRest
    obtain ⟨j, out, into, same⟩ := lattice.exists_mean_eq (walls := walls) beside
    obtain ⟨last, last_free, far, leads⟩ := farther isRest j into
    rw [← same] at leads
    exact ⟨last, last_free, far, .trans (.box bounded (columnLow_lt_columnHigh wide)
      (boxRegion_subset_of_isFree free whole) i j upper out) leads⟩

/-- **A way that is found lets fluid through.** -/
theorem guide_ne_zero_of_isWay {way : List Column} (isWay : lattice.isWay walls axis way)
    {device : Device Side} (whole : device.Ω = boxRegion lattice.low lattice.high)
    (isOpen : ∀ upper, device.port ⟨axis, upper⟩ = lattice.face ⟨axis, upper⟩) :
    (Wall.cutAll device walls).guide ((Wall.cutAll device walls).uniformVelocity
      (EuclideanSpace.single axis 1)) ≠ 0 := by
  cases way with
  | nil => simp [Lattice.isWay] at isWay
  | cons column rest =>
    simp only [Lattice.isWay, Bool.and_eq_true, decide_eq_true_eq] at isWay
    obtain ⟨⟨⟨flat, wide⟩, near⟩, isRest⟩ := isWay
    obtain ⟨last, last_free, far, leads⟩ := leads_of_isRest wide whole isRest axis false
    have free : lattice.isFree walls column := by
      cases rest <;> simp only [Lattice.isRest, Bool.and_eq_true] at isRest
      exacts [isRest.1, isRest.1.1]
    have bounded : Bornology.IsBounded (Wall.cutAll device walls).Ω :=
      (whole ▸ isBounded_boxRegion _ _).subset (Wall.cutAll_subset walls)
    -- the way starts at one end of the channel and stops at the other
    have starts : lattice.columnLow walls column axis = lattice.low axis := by
      rw [low_eq, columnLow]
      fin_cases axis <;> simp_all [number, lower]
    have stops : lattice.columnHigh walls last axis = lattice.high axis := by
      rw [high_eq, columnHigh, top]
      fin_cases axis
      · exact congrArg (fun n : ℚ => ((lattice.bottom 0 + n * lattice.spacing 0 : ℚ) : ℝ))
          (by exact_mod_cast far)
      · exact congrArg (fun n : ℚ => ((lattice.bottom 1 + n * lattice.spacing 1 : ℚ) : ℝ))
          (by exact_mod_cast far)
      · exact absurd rfl flat
    have value {column : Column} (free : lattice.isFree walls column) {upper : Bool} {φ : ℝ³ → ℝ}
        {v : ℝ} (on : ∀ x ∈ closure (Wall.cutAll device walls).Ω,
          x axis = (if upper then lattice.columnHigh walls column axis
            else lattice.columnLow walls column axis) → φ x = v) :
        lattice.mean walls column axis upper φ = v :=
      faceMean_eq (columnLow_lt_columnHigh wide)
        (by split_ifs; exacts [right_mem_Icc.mpr (columnLow_lt_columnHigh wide _).le,
          left_mem_Icc.mpr (columnLow_lt_columnHigh wide _).le])
        fun x x_mem => on x (closure_mono (boxRegion_subset_of_isFree free whole) x_mem)
    refine leads.guide_ne_zero bounded (fun φ test => ?_) fun φ _ along => ?_
    · have none (upper : Bool) (x : ℝ³) (x_mem : x ∈ closure (Wall.cutAll device walls).Ω)
          (x_eq : x axis = if upper then lattice.high axis else lattice.low axis) : φ x = 0 :=
        (eventually_nhdsSet_iff_forall.mp (test.at_port ⟨axis, upper⟩) x (Wall.mem_port
          ((isOpen upper).symm ▸ ⟨closure_mono ((Wall.cutAll_subset walls).trans whole.subset)
            x_mem, x_eq⟩) x_mem)).self_of_nhds
      exact ⟨value (upper := false) free fun x x_mem x_eq => none false x x_mem (x_eq.trans starts),
        value (upper := true) last_free fun x x_mem x_eq => none true x x_mem (x_eq.trans stops)⟩
    · rw [value (upper := false) free (v := lattice.low axis) fun x x_mem x_eq =>
          (along x x_mem).trans (x_eq.trans starts),
        value (upper := true) last_free (v := lattice.high axis) fun x x_mem x_eq =>
          (along x x_mem).trans (x_eq.trans stops)]
      exact (lattice.low_lt_high axis).ne

end Lattice

end Document

end MicroSimulator

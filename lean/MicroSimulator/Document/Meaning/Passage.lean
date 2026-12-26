module

public import MicroSimulator.Document.Check.Passage /- isWay -/
public import MicroSimulator.Document.Meaning.Gap /- Shape.region, Lattice.gap_mem -/
public import MicroSimulator.Flow.Stokes.Viscous /- exists_motion_of_tube -/

/-!
# A way through a chamber is one

`Lattice.isWay` is a computation on fractions. This module proves what it means: where it finds a
way from one port to another, some fluid that clings to the walls can move from the first to the
second, `Lattice.exists_motion_of_isWay`.

The box that two columns of the way span is fluid, `boxRegion_subset_of_isClear`, so there is a tube
from the middle of the one to that of the next, `tube_of_isBeside`, and the tubes join,
`tube_of_isRest`. At both ends the tube goes straight on across the face of the column that lies in
the port, and ends a little outside of the chamber, `mouth_of_meets`. The port is open there,
`Wall.mem_port`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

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

/-- **On the boundary of a device walls leave the normal as it is.** -/
theorem n_cutAll {walls : List Wall} {x : ℝ³} (outside : x ∉ device.Ω)
    (behind : x ∈ closure (cutAll device walls).Ω) : (cutAll device walls).n x = device.n x := by
  induction walls with
  | nil => rfl
  | cons wall walls left =>
    have before := closure_mono wall.cut_subset behind
    have on : x ∈ frontier (cutAll device walls).Ω := by
      rw [(cutAll device walls).open_Ω.frontier_eq]
      exact ⟨before, fun inside => outside (cutAll_subset walls inside)⟩
    refine Eq.trans ?_ (left before)
    change (wall.cut (cutAll device walls)).n x = _
    cases wall with
    | plane | sphere => rfl
    | box | cylinder =>
      simp only [cut]
      split_ifs <;> exact ite_eq_left on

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

/-- A column of the chamber lies within it. -/
theorem column_mem (wide : (lattice.gap walls).1 < (lattice.gap walls).2)
    (first : column.1 < lattice.shape 0) (second : column.2 < lattice.shape 1) (i : Fin 3) :
    lattice.low i ≤ lattice.columnLow walls column i ∧
      lattice.columnHigh walls column i ≤ lattice.high i := by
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
  have corner : lattice.bottom i ≤ lattice.lower (lattice.layer walls) column i ∧
      lattice.upper (lattice.layer walls) column i ≤ lattice.top i := by
    fin_cases i
    · exact ⟨le_add_of_nonneg_right from0, add_le_add_right to0 _⟩
    · exact ⟨le_add_of_nonneg_right from1, add_le_add_right to1 _⟩
    · exact ⟨above, top⟩
  exact ⟨Rat.cast_le.mpr corner.1, Rat.cast_le.mpr corner.2⟩

/-- **Between two columns that are clear there is only fluid.** -/
theorem boxRegion_subset_of_isClear (wide : (lattice.gap walls).1 < (lattice.gap walls).2)
    (clear : lattice.isClear walls column next) {device : Device ℕ}
    (whole : device.Ω = boxRegion lattice.low lattice.high) :
    boxRegion (fun i => min (lattice.columnLow walls column i) (lattice.columnLow walls next i))
        (fun i => max (lattice.columnHigh walls column i) (lattice.columnHigh walls next i)) ⊆
      (Wall.cutAll device walls).Ω := by
  simp only [isClear, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at clear
  obtain ⟨⟨⟨first, second⟩, first', second'⟩, spares⟩ := clear
  have fluid := Wall.subset_cutAll (device := device) spares ?_
  · simp only [Rat.cast_min, Rat.cast_max] at fluid
    exact fluid
  · rw [whole]
    intro x x_mem i
    simp only [Rat.cast_min, Rat.cast_max] at x_mem
    obtain ⟨above, below⟩ := x_mem i
    exact ⟨(le_min (column_mem wide first second i).1
      (column_mem wide first' second' i).1).trans_lt above,
        below.trans_le (max_le (column_mem wide first second i).2
          (column_mem wide first' second' i).2)⟩

/-- **A free column is fluid.** -/
theorem boxRegion_subset_of_isFree (wide : (lattice.gap walls).1 < (lattice.gap walls).2)
    (free : lattice.isFree walls column) {device : Device ℕ}
    (whole : device.Ω = boxRegion lattice.low lattice.high) :
    boxRegion (lattice.columnLow walls column) (lattice.columnHigh walls column) ⊆
      (Wall.cutAll device walls).Ω := by
  simpa only [min_self, max_self] using boxRegion_subset_of_isClear wide free whole

/-! ### Tubes -/

/-- **The middle of a column.** -/
noncomputable def middle (lattice : Lattice) (walls : List Wall) (column : Column) : ℝ³ :=
  WithLp.toLp 2 fun i =>
    (lattice.columnLow walls column i + lattice.columnHigh walls column i) / 2

/-- **A tube of the half width `r` is slim** if it is narrower than every column. -/
def IsSlim (lattice : Lattice) (walls : List Wall) (r : ℝ) : Prop :=
  0 < r ∧ ∀ column i, 2 * r < lattice.columnHigh walls column i - lattice.columnLow walls column i

/-- Some tubes are slim, as thin as one likes. -/
theorem exists_isSlim (lattice : Lattice) (walls : List Wall) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ r ≤ δ, lattice.IsSlim walls r := by
  let width : Fin 3 → ℝ := fun i =>
    lattice.columnHigh walls (0, 0) i - lattice.columnLow walls (0, 0) i
  have same (column : Column) (i : Fin 3) :
      lattice.columnHigh walls column i - lattice.columnLow walls column i = width i := by
    simp only [width, columnHigh, columnLow, ← Rat.cast_sub]
    refine congrArg _ ?_
    fin_cases i
    · change lattice.bottom 0 + (column.1 + 1) * (lattice.spacing 0 : ℚ) -
        (lattice.bottom 0 + column.1 * (lattice.spacing 0 : ℚ)) =
          lattice.bottom 0 + (((0 : ℕ) : ℚ) + 1) * (lattice.spacing 0 : ℚ) -
            (lattice.bottom 0 + ((0 : ℕ) : ℚ) * (lattice.spacing 0 : ℚ))
      push_cast
      ring
    · change lattice.bottom 1 + (column.2 + 1) * (lattice.spacing 1 : ℚ) -
        (lattice.bottom 1 + column.2 * (lattice.spacing 1 : ℚ)) =
          lattice.bottom 1 + (((0 : ℕ) : ℚ) + 1) * (lattice.spacing 1 : ℚ) -
            (lattice.bottom 1 + ((0 : ℕ) : ℚ) * (lattice.spacing 1 : ℚ))
      push_cast
      ring
    · rfl
  have pos (i : Fin 3) : 0 < width i := sub_pos.mpr (columnLow_lt_columnHigh i)
  obtain ⟨least, least_pos, least_le⟩ : ∃ least > 0, ∀ i, least ≤ width i :=
    ⟨min (width 0) (min (width 1) (width 2)), lt_min (pos 0) (lt_min (pos 1) (pos 2)), fun i => by
      fin_cases i <;> simp⟩
  refine ⟨min δ (least / 3), min_le_left _ _, lt_min δ_pos (by linarith), fun column i => ?_⟩
  rw [same]
  linarith [least_le i, min_le_right δ (least / 3)]

/-- **There is a tube from one column to the next.** -/
theorem tube_of_isBeside {r : ℝ} (slim : lattice.IsSlim walls r) {W : Set ℝ³}
    (beside : isBeside column next)
    (fluid : boxRegion
      (fun i => min (lattice.columnLow walls column i) (lattice.columnLow walls next i))
        (fun i => max (lattice.columnHigh walls column i) (lattice.columnHigh walls next i)) ⊆ W) :
    Tube r W (lattice.middle walls column) (lattice.middle walls next) := by
  obtain ⟨i, along⟩ : ∃ i, ∀ j, j ≠ i →
      lattice.middle walls next j = lattice.middle walls column j := by
    obtain ⟨m, n⟩ := column
    obtain ⟨m', n'⟩ := next
    simp only [isBeside, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq] at beside
    rcases beside with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact ⟨0, fun j ne => by fin_cases j <;> first | exact absurd rfl ne | rfl⟩
    · exact ⟨0, fun j ne => by fin_cases j <;> first | exact absurd rfl ne | rfl⟩
    · exact ⟨1, fun j ne => by fin_cases j <;> first | exact absurd rfl ne | rfl⟩
    · exact ⟨1, fun j ne => by fin_cases j <;> first | exact absurd rfl ne | rfl⟩
  refine .straight slim.1 along fun x x_mem => fluid fun i => ?_
  obtain ⟨above, below⟩ := x_mem i
  have room := slim.2 column i
  have room' := slim.2 next i
  simp only [middle] at above below
  constructor
  · rw [min_lt_iff]
    rcases min_choice ((lattice.columnLow walls column i + lattice.columnHigh walls column i) / 2)
      ((lattice.columnLow walls next i + lattice.columnHigh walls next i) / 2) with eq | eq <;>
      rw [eq] at above
    exacts [.inl (by linarith), .inr (by linarith)]
  · rw [lt_max_iff]
    rcases max_choice ((lattice.columnLow walls column i + lattice.columnHigh walls column i) / 2)
      ((lattice.columnLow walls next i + lattice.columnHigh walls next i) / 2) with eq | eq <;>
      rw [eq] at below
    exacts [.inl (by linarith), .inr (by linarith)]

variable {names : Vocabulary} {start goal port : Port names}

/-- **What is left of a way holds a tube to its last column**, which meets the goal. -/
theorem tube_of_isRest (wide : (lattice.gap walls).1 < (lattice.gap walls).2)
    {device : Device ℕ} (whole : device.Ω = boxRegion lattice.low lattice.high) {r : ℝ}
    (slim : lattice.IsSlim walls r) {rest : List Column}
    (isRest : lattice.isRest walls goal column rest) :
    ∃ last, lattice.isFree walls last ∧ lattice.meets walls goal last ∧
      Tube r (Wall.cutAll device walls).Ω (lattice.middle walls column)
        (lattice.middle walls last) := by
  induction rest generalizing column with
  | nil =>
    simp only [Lattice.isRest, Bool.and_eq_true] at isRest
    exact ⟨column, isRest.1, isRest.2, .refl _ _ _⟩
  | cons next rest farther =>
    simp only [Lattice.isRest, Bool.and_eq_true] at isRest
    obtain ⟨⟨clear, beside⟩, isRest⟩ := isRest
    obtain ⟨last, free, meets, way⟩ := farther isRest
    exact ⟨last, free, meets,
      (tube_of_isBeside slim beside (boxRegion_subset_of_isClear wide clear whole)).trans way⟩

/-! ### Mouths -/

/-- **The coordinate of the side** in which a port lies, along the axis across it. -/
noncomputable def edge (lattice : Lattice) (port : Port names) : ℝ :=
  if port.side.upper then lattice.high port.side.axis else lattice.low port.side.axis

/-- Which way is out of a port along that axis. -/
def out (port : Port names) : ℝ := if port.side.upper then 1 else -1

/-- **The place outside of a port** at which a tube through a column ends. -/
noncomputable def beyond (lattice : Lattice) (walls : List Wall) (r : ℝ) (port : Port names)
    (column : Column) : ℝ³ :=
  WithLp.toLp 2 fun i => if i = port.side.axis then lattice.edge port + out port * (2 * r)
    else lattice.middle walls column i

/-- **The strip through a column and out of a port**, which has no end outside. -/
def strip (lattice : Lattice) (walls : List Wall) (port : Port names) (column : Column) :
    Set ℝ³ :=
  {x | (∀ j, j ≠ port.side.axis →
      lattice.columnLow walls column j < x j ∧ x j < lattice.columnHigh walls column j) ∧
    lattice.columnLow walls column port.side.axis - lattice.columnHigh walls column port.side.axis <
      out port * (x port.side.axis - lattice.edge port)}

/-- The strip is open. -/
theorem isOpen_strip : IsOpen (lattice.strip walls port column) := by
  have coordinate (i : Fin 3) : Continuous fun x : ℝ³ => x i := (contDiff_coordinate i).continuous
  refine IsOpen.and ?_ (isOpen_lt continuous_const
    (continuous_const.mul ((coordinate _).sub continuous_const)))
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    (isOpen_lt continuous_const (coordinate j)).and (isOpen_lt (coordinate j) continuous_const)

section Mouth

variable (wide : (lattice.gap walls).1 < (lattice.gap walls).2) {device : Device ℕ}
  (whole : device.Ω = boxRegion lattice.low lattice.high) (free : lattice.isFree walls column)
  (meets : lattice.meets walls port column)

include meets in
/-- The face of the column lies in the side of the port. -/
theorem edge_eq : lattice.edge port = if port.side.upper then
    lattice.columnHigh walls column port.side.axis
      else lattice.columnLow walls column port.side.axis := by
  have on := (of_decide_eq_true meets).1
  unfold edge
  cases upper : port.side.upper <;>
    simp only [upper, ite_true, Bool.false_eq_true, ite_false] at on ⊢
  exacts [(congrArg Rat.cast on).symm, (congrArg Rat.cast on).symm]

include wide whole free meets in
/-- **Within the strip the fluid ends at the port.** -/
theorem le_of_mem_strip {x : ℝ³} (x_mem : x ∈ lattice.strip walls port column)
    (outside : x ∉ (Wall.cutAll device walls).Ω) :
    0 ≤ out port * (x port.side.axis - lattice.edge port) := by
  by_contra! before
  refine outside (boxRegion_subset_of_isFree wide free whole fun i => ?_)
  by_cases across : i = port.side.axis
  · subst across
    have within := x_mem.2
    rw [edge_eq meets] at before within
    unfold out at before within
    split_ifs at before within <;> constructor <;> linarith
  · exact x_mem.1 i across

include whole in
/-- No fluid is outside of the side. -/
theorem le_of_mem_closure {x : ℝ³} (x_mem : x ∈ closure (Wall.cutAll device walls).Ω) :
    out port * (x port.side.axis - lattice.edge port) ≤ 0 := by
  have inside := closure_mono ((Wall.cutAll_subset walls).trans whole.subset) x_mem
  obtain ⟨low, high⟩ := (closure_boxRegion lattice.low_lt_high).subset inside
  have low : lattice.low port.side.axis ≤ x port.side.axis := low _
  have high : x port.side.axis ≤ lattice.high port.side.axis := high _
  unfold out edge
  split_ifs <;> linarith

include wide free meets in
/-- **What lies in the strip and on the side is in the rectangle of the port.** -/
theorem mem_rectangle {x : ℝ³} (x_mem : x ∈ lattice.strip walls port column)
    (on : x port.side.axis = lattice.edge port) : x ∈ lattice.rectangle port := by
  have along := (of_decide_eq_true meets).2
  simp only [isFree, isClear, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at free
  have corner := column_mem wide free.1.1.1 free.1.1.2
  have side : lattice.low port.side.axis ≤ lattice.edge port ∧
      lattice.edge port ≤ lattice.high port.side.axis := by
    unfold edge
    split_ifs
    exacts [⟨(lattice.low_lt_high _).le, le_rfl⟩, ⟨le_rfl, (lattice.low_lt_high _).le⟩]
  refine ⟨(closure_boxRegion lattice.low_lt_high).superset ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · change lattice.low i ≤ x i
    by_cases across : i = port.side.axis
    · subst across
      exact on ▸ side.1
    · exact (corner i).1.trans (x_mem.1 i across).1.le
  · change x i ≤ lattice.high i
    by_cases across : i = port.side.axis
    · subst across
      exact on ▸ side.2
    · exact (x_mem.1 i across).2.le.trans (corner i).2
  · by_cases across : i = port.side.axis
    · subst across
      rw [on, opening, ite_eq_left rfl, edge]
      split_ifs <;> exact ⟨le_rfl, le_rfl⟩
    · exact ⟨(Rat.cast_le.mpr (along i across).1).trans (x_mem.1 i across).1.le,
        (x_mem.1 i across).2.le.trans (Rat.cast_le.mpr (along i across).2)⟩

variable {r : ℝ} (slim : lattice.IsSlim walls r)

include meets slim in
/-- The tube stays in the strip. -/
theorem sleeve_subset_strip : sleeve r (lattice.beyond walls r port column)
    (lattice.middle walls column) ⊆ lattice.strip walls port column := fun x x_mem => by
  have r_pos := slim.1
  refine ⟨fun j ne => ?_, ?_⟩
  · obtain ⟨above, below⟩ := x_mem j
    simp only [beyond, ite_eq_right ne, min_self, max_self, middle] at above below
    constructor <;> linarith [slim.2 column j]
  · obtain ⟨above, below⟩ := x_mem port.side.axis
    have room := slim.2 column port.side.axis
    simp only [beyond, ite_true, middle] at above below
    rw [edge_eq meets] at above below ⊢
    unfold out at above below ⊢
    split_ifs at above below ⊢
    · rw [min_eq_right (by linarith)] at above
      linarith
    · rw [max_eq_right (by linarith)] at below
      linarith

include meets slim in
/-- The tube ends near the side. -/
theorem out_mul_le_of_mem_sleeve {x : ℝ³} (x_mem : x ∈ sleeve r (lattice.beyond walls r port column)
    (lattice.middle walls column)) :
    out port * (x port.side.axis - lattice.edge port) ≤ 3 * r := by
  have r_pos := slim.1
  obtain ⟨above, below⟩ := x_mem port.side.axis
  have room := slim.2 column port.side.axis
  simp only [beyond, ite_true, middle] at above below
  rw [edge_eq meets] at above below ⊢
  unfold out at above below ⊢
  split_ifs at above below ⊢
  · rw [max_eq_left (by linarith)] at below
    linarith
  · rw [min_eq_left (by linarith)] at above
    linarith

include wide whole free meets slim in
/-- **Outside of the chamber the tube is near the port.** -/
theorem mem_cthickening {x : ℝ³} (x_mem : x ∈ sleeve r (lattice.beyond walls r port column)
    (lattice.middle walls column)) (outside : x ∉ (Wall.cutAll device walls).Ω) :
    x ∈ Metric.cthickening (3 * r) (lattice.rectangle port) := by
  have within := sleeve_subset_strip meets slim x_mem
  have after := le_of_mem_strip wide whole free meets within outside
  have near := out_mul_le_of_mem_sleeve meets slim x_mem
  let y : ℝ³ := x + (lattice.edge port - x port.side.axis) •
    EuclideanSpace.single port.side.axis (1 : ℝ)
  have on : y port.side.axis = lattice.edge port := by simp [y]
  have y_mem : y ∈ lattice.strip walls port column := by
    refine ⟨fun j ne => ?_, ?_⟩
    · have same : y j = x j := by simp [y, ne]
      rw [same]
      exact within.1 j ne
    · rw [on, sub_self, mul_zero]
      exact sub_neg.mpr (columnLow_lt_columnHigh _)
  refine Metric.mem_cthickening_of_dist_le x y _ _ (mem_rectangle wide free meets y_mem on) ?_
  have apart : dist x y = |lattice.edge port - x port.side.axis| := by
    rw [dist_comm, dist_eq_norm]
    simp [y, norm_smul]
  rw [apart, abs_le]
  unfold out at after near
  split_ifs at after near <;> constructor <;> linarith [slim.1]

include wide whole free meets slim in
/-- **Through a free column that meets a port a tube gets out of the chamber.** -/
theorem mouth_of_meets {n : ℕ} (opens : device.port n = lattice.rectangle port)
    (faces : device.n = boxNormal lattice.low lattice.high) :
    (Wall.cutAll device walls).Mouth r port.side.axis (lattice.beyond walls r port column)
      (lattice.middle walls column) := by
  have within := sleeve_subset_strip (port := port) (column := column) meets slim
  have on_side {x : ℝ³} (x_mem : x ∈ lattice.strip walls port column)
      (on : x ∈ frontier (Wall.cutAll device walls).Ω) :
      x port.side.axis = lattice.edge port := by
    rw [(Wall.cutAll device walls).open_Ω.frontier_eq] at on
    have after := le_of_mem_strip wide whole free meets x_mem on.2
    have before := le_of_mem_closure (port := port) whole on.1
    unfold out at after before
    split_ifs at after before <;> linarith
  refine ⟨fun j ne => ?_, ?_, fun l x x_mem inside => ?_,
    disjoint_left.mpr fun x x_mem inside => ?_⟩
  · simp [beyond, ne]
  · refine Disjoint.mono_left within (Disjoint.closure_right ?_ isOpen_strip)
    refine disjoint_left.mpr fun x x_mem on => on.2 (mem_iUnion.mpr ⟨n, Wall.mem_port ?_ ?_⟩)
    · rw [opens]
      exact mem_rectangle wide free meets x_mem (on_side x_mem on.1)
    · exact frontier_subset_closure on.1
  · have strip := within inside
    have border := (Wall.cutAll device walls).port_subset l x_mem
    have on := on_side strip border
    have rectangle := mem_rectangle wide free meets strip on
    have outside : x ∉ device.Ω := by
      have := lattice.rectangle_subset port rectangle
      rw [isOpen_boxRegion.frontier_eq] at this
      exact whole ▸ this.2
    rw [Wall.n_cutAll outside (frontier_subset_closure border), faces]
    simp only [isFree, isClear, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at free
    have corner := column_mem wide free.1.1.1 free.1.1.2
    refine ⟨out port, ?_⟩
    have normal : boxNormal lattice.low lattice.high x =
        out port • EuclideanSpace.single port.side.axis (1 : ℝ) := by
      rw [boxNormal, Finset.sum_eq_single_of_mem port.side.axis (Finset.mem_univ _) fun j _ ne => by
        obtain ⟨above, below⟩ := strip.1 j ne
        rw [ite_eq_right ((below.trans_le (corner j).2).ne),
          ite_eq_right (((corner j).1.trans_lt above).ne'), sub_zero, zero_smul]]
      have ordered := lattice.low_lt_high port.side.axis
      rw [on]
      unfold edge out
      split_ifs <;> simp_all [ordered.ne, ordered.ne']
    rw [normal, smul_smul]
    unfold out
    split_ifs <;> simp
  · obtain ⟨above, below⟩ := x_mem port.side.axis
    have before := le_of_mem_closure (port := port) whole (subset_closure inside)
    have r_pos := slim.1
    simp only [beyond, ite_true, min_self, max_self] at above below
    unfold out at above below before
    split_ifs at above below before <;> linarith

end Mouth

/-- **Along a way that is found fluid can move that clings to the walls**: it enters by the port
where the way starts and leaves by the one where it ends. For that some field has to stand at the
levels of the two as far as some distance `δ` around them. -/
theorem exists_motion_of_isWay {way : List Column} (isWay : lattice.isWay walls start goal way)
    {device : Device ℕ} (whole : device.Ω = boxRegion lattice.low lattice.high)
    (faces : device.n = boxNormal lattice.low lattice.high) {m n : ℕ}
    (opens : device.port m = lattice.rectangle start)
    (opens' : device.port n = lattice.rectangle goal)
    (reservoirs : Reservoirs (Wall.cutAll device walls).port) {δ : ℝ} (δ_pos : 0 < δ)
    (fields : ∀ level : ℕ → ℝ, ∃ ψ, (Wall.cutAll device walls).untied.IsTestSolute level ψ ∧
      (∀ᶠ x in 𝓝ˢ (Metric.cthickening δ (lattice.rectangle start)), ψ x = level m) ∧
        ∀ᶠ x in 𝓝ˢ (Metric.cthickening δ (lattice.rectangle goal)), ψ x = level n) :
    ∃ U ∈ ((Wall.cutAll device walls).withReservoirs reservoirs).clinging, ∀ level,
      ∀ c ∈ ((Wall.cutAll device walls).withReservoirs reservoirs).untied.solutes level,
        ⟪c.snd, U.fst⟫ = level n - level m := by
  cases way with
  | nil => simp [Lattice.isWay] at isWay
  | cons column rest =>
    simp only [Lattice.isWay, Bool.and_eq_true, decide_eq_true_eq] at isWay
    obtain ⟨⟨⟨wide, free⟩, meets⟩, isRest⟩ := isWay
    obtain ⟨r, r_le, slim⟩ := lattice.exists_isSlim walls (δ := δ / 3) (by linarith)
    obtain ⟨last, last_free, last_meets, way⟩ := tube_of_isRest wide whole slim isRest
    have mouth := mouth_of_meets wide whole free meets slim opens faces
    have mouth' := mouth_of_meets wide whole last_free last_meets slim opens' faces
    refine Device.exists_motion_of_tube
      (device := (Wall.cutAll device walls).withReservoirs reservoirs) (i := m) (j := n) slim.1
        ⟨mouth.along, mouth.clear, mouth.normal, mouth.outside⟩ way
          ⟨mouth'.along, mouth'.clear, mouth'.normal, mouth'.outside⟩ fun level => ?_
    obtain ⟨ψ, test, near, near'⟩ := fields level
    have thin {s : Set ℝ³} : Metric.cthickening (3 * r) s ⊆ Metric.cthickening δ s :=
      Metric.cthickening_mono (by linarith) s
    exact ⟨ψ, ⟨test.smooth, test.compact, test.at_port⟩,
      fun x x_mem => eventually_nhdsSet_iff_forall.mp near x
        (thin (mem_cthickening wide whole free meets slim x_mem.1 x_mem.2)),
      fun x x_mem => eventually_nhdsSet_iff_forall.mp near' x
        (thin (mem_cthickening wide whole last_free last_meets slim x_mem.1 x_mem.2))⟩

end Lattice

end Document

end MicroSimulator

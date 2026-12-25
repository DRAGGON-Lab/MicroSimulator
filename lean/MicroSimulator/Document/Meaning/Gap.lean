module

public import MicroSimulator.Document.Meaning.Region /- Shape.region -/
public import MicroSimulator.Flow.Shallow.Resistance /- Resistance.byPlace -/

/-!
# The depth of the fluid

The walls of a chamber hang from its ceiling, some down to the floor and others to a height above
it. `Shape.depthAt` is the depth of the fluid over a place on the floor: that of the gap, or what
the lowest wall leaves that hangs there. It is read from the walls, and
`Lattice.mem_cutAll_iff_depthAt` says that it is right. Over a place where there is fluid, the fluid
fills all from the floor to that depth, and nothing above.

A gap of the depth `H` resists the fluid by `12 μ / H²`, as two parallel plates do,
`Shape.resistance`. The depth is nowhere less than `Lattice.lowest` and nowhere more than
`Lattice.depth`, so this lies between two positive bounds, however the depth steps.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Document

/-! ### Where a wall hangs -/

namespace Wall

/-- **A wall that keeps out the fluid hangs over a place** on the floor. -/
def covers (x : ℝ³) : Wall → Prop
  | .box center half false =>
    |x 0 - (center 0 : ℝ)| ≤ (half 0 : ℚ) ∧ |x 1 - (center 1 : ℝ)| ≤ (half 1 : ℚ)
  | .cylinder center radius _ false =>
    ‖planar (x - WithLp.toLp 2 fun i => (center i : ℝ))‖ ≤ (radius : ℚ)
  | _ => False

/-- The places that a wall hangs over can be measured. -/
theorem measurableSet_covers (wall : Wall) : MeasurableSet {x | wall.covers x} := by
  have coordinate (i : Fin 3) : Measurable fun x : ℝ³ => x i :=
    (PiLp.continuous_apply 2 _ i).measurable
  cases wall with
  | plane | sphere => simp [covers]
  | box center half holdsCells =>
    cases holdsCells with
    | true => simp [covers]
    | false =>
      have near (i : Fin 3) := measurable_norm.comp ((coordinate i).sub_const (center i : ℝ))
      exact (measurableSet_le (near 0) measurable_const).inter
        (measurableSet_le (near 1) measurable_const)
  | cylinder center radius half holdsCells =>
    cases holdsCells with
    | true => simp [covers]
    | false =>
      exact measurableSet_le (continuous_planar.comp
        (continuous_id.sub continuous_const)).norm.measurable measurable_const

end Wall

/-! ### The depth over a place -/

namespace Lattice

open Classical in
/-- What the walls that hang into a gap over a place leave of the depth `whole`. -/
noncomputable def under (gap : ℚ × ℚ) (whole : ℝ) (walls : List Wall) (x : ℝ³) : ℝ :=
  walls.foldr (fun wall depth =>
    if wall.covers x then (wall.clearance gap).elim depth fun left => min ((left : ℚ) : ℝ) depth
    else depth) whole

variable (lattice : Lattice) (walls : List Wall)

/-- **The depth of the fluid over a place** on the floor of a gap, by `mem_cutAll_iff_depthAt`. -/
noncomputable def depthAt : ℝ³ → ℝ :=
  under (lattice.gap walls) (lattice.depth walls : ℚ) walls

variable {lattice walls}

/-- It is nowhere less than the least. -/
theorem lowest_le_depthAt (x : ℝ³) :
    ((lattice.lowest walls : ℚ) : ℝ) ≤ lattice.depthAt walls x := by
  unfold lowest depthAt under
  generalize lattice.gap walls = gap
  generalize lattice.depth walls = whole
  induction walls with
  | nil => exact le_rfl
  | cons wall walls least =>
    simp only [List.foldr_cons]
    cases wall.clearance gap with
    | none => simpa using least
    | some clearance =>
      simp only [Option.elim_some]
      have cast_le {p q : Positive} (le : p ≤ q) : ((p : ℚ) : ℝ) ≤ (q : ℚ) := Rat.cast_le.mpr le
      split_ifs
      · exact le_min (cast_le (min_le_left _ _)) ((cast_le (min_le_right _ _)).trans least)
      · exact (cast_le (min_le_right _ _)).trans least

/-- It is nowhere more than that of the gap. -/
theorem depthAt_le_depth (x : ℝ³) : lattice.depthAt walls x ≤ (lattice.depth walls : ℚ) := by
  unfold depthAt under
  generalize lattice.gap walls = gap
  generalize lattice.depth walls = whole
  induction walls with
  | nil => exact le_rfl
  | cons wall walls most =>
    simp only [List.foldr_cons]
    split_ifs
    · cases wall.clearance gap with
      | none => exact most
      | some => exact (min_le_right _ _).trans most
    · exact most

/-- It can be measured. -/
theorem measurable_depthAt : Measurable (lattice.depthAt walls) := by
  unfold depthAt under
  generalize lattice.gap walls = gap
  generalize lattice.depth walls = whole
  induction walls with
  | nil => exact measurable_const
  | cons wall walls measurable =>
    simp only [List.foldr_cons]
    refine Measurable.ite wall.measurableSet_covers ?_ measurable
    cases wall.clearance gap with
    | none => exact measurable
    | some => exact measurable_const.min measurable

/-- A point is below the depth over its place where nothing that hangs there reaches it. -/
theorem lt_depthAt_iff {x : ℝ³} {z : ℝ} : z < lattice.depthAt walls x ↔
    z < (lattice.depth walls : ℚ) ∧ ∀ wall ∈ walls, wall.covers x →
      ∀ left ∈ wall.clearance (lattice.gap walls), z < (left : ℚ) := by
  unfold depthAt under
  generalize lattice.gap walls = gap
  generalize lattice.depth walls = whole
  induction walls with
  | nil => simp
  | cons wall walls each =>
    simp only [List.foldr_cons, List.forall_mem_cons]
    split_ifs with over
    · cases wall.clearance gap with
      | none => simpa [over] using each
      | some left =>
        simp only [Option.elim_some, lt_min_iff, each, over, Option.mem_def, Option.some.injEq,
          forall_eq', forall_true_left]
        tauto
    · simpa [over] using each

end Lattice

/-! ### The fluid over a place -/

namespace Wall

/-- **A wall that holds the fluid leaves a gap whole** between its floor and its ceiling. -/
def holds (gap : ℚ × ℚ) : Wall → Prop
  | .box center half true => center 2 - half 2 ≤ gap.1 ∧ gap.2 ≤ center 2 + half 2
  | .cylinder center _ half true => center 2 - half ≤ gap.1 ∧ gap.2 ≤ center 2 + half
  | _ => True

variable {device : Device Side} {gap : ℚ × ℚ} {wall : Wall} {walls : List Wall} {x y : ℝ³}

/-- A body that reaches the ceiling of a gap, and that there is fluid under or beside at `x`, leaves
at another height `y` over the same place what lies below it. -/
private theorem not_body_iff {body : Prop} {x₂ y₂ : ℝ} {bottom top : ℚ} (reaches : gap.2 ≤ top)
    (x_out : ¬(body ∧ (bottom : ℝ) ≤ x₂ ∧ x₂ ≤ top)) (x_in : (gap.1 : ℝ) < x₂ ∧ x₂ < gap.2)
    (y_in : (gap.1 : ℝ) < y₂ ∧ y₂ < gap.2) : ¬(body ∧ (bottom : ℝ) ≤ y₂ ∧ y₂ ≤ top) ↔
      (body → ∀ left ∈ above gap bottom, y₂ - gap.1 < ((left : ℚ) : ℝ)) := by
  by_cases over : body
  · have reaches : (gap.2 : ℝ) ≤ top := by exact_mod_cast reaches
    have x_below : x₂ < bottom := by
      by_contra not_below
      exact x_out ⟨over, not_lt.mp not_below, (x_in.2.trans_le reaches).le⟩
    have open_below : gap.1 < bottom := by exact_mod_cast x_in.1.trans x_below
    simp only [over, true_and, forall_true_left, above, dite_eq_left open_below, Option.mem_def,
      Option.some.injEq, forall_eq', Rat.cast_sub, sub_lt_sub_iff_right, not_and, not_le]
    exact ⟨fun out => by
      by_contra not_below
      exact absurd (out (not_lt.mp not_below)) (not_lt.mpr (y_in.2.trans_le reaches).le),
      fun below not_below => absurd below (not_lt.mpr not_below)⟩
  · simp [over]

/-- What one wall leaves of the fluid over a place where there is some. -/
private theorem mem_cut_iff (hangs : wall.hangs gap) (holds : wall.holds gap)
    (x_mem : x ∈ (wall.cut device).Ω) (x_in : (gap.1 : ℝ) < x 2 ∧ x 2 < gap.2)
    (first : y 0 = x 0) (second : y 1 = x 1) (y_in : (gap.1 : ℝ) < y 2 ∧ y 2 < gap.2) :
    y ∈ (wall.cut device).Ω ↔ y ∈ device.Ω ∧
      (wall.covers x → ∀ left ∈ wall.clearance gap, y 2 - gap.1 < ((left : ℚ) : ℝ)) := by
  cases wall with
  | plane | sphere => simp [cut, covers]
  | box center half holdsCells =>
    have ordered (i : Fin 3) : (center i : ℝ) - (half i : ℚ) < (center i : ℝ) + (half i : ℚ) := by
      have : (0 : ℝ) < (half i : ℚ) := Rat.cast_pos.mpr (half i).2
      linarith
    cases holdsCells with
    | true =>
      have low : ((center 2 : ℝ) - (half 2 : ℚ)) ≤ gap.1 := by exact_mod_cast holds.1
      have high : (gap.2 : ℝ) ≤ (center 2 : ℝ) + (half 2 : ℚ) := by exact_mod_cast holds.2
      have inside : y ∈ boxRegion (fun i => (center i : ℝ) - (half i : ℚ))
          (fun i => (center i : ℝ) + (half i : ℚ)) := by
        have x_inside := x_mem.2
        intro i
        fin_cases i
        · exact first ▸ x_inside 0
        · exact second ▸ x_inside 1
        · exact ⟨low.trans_lt y_in.1, y_in.2.trans_le high⟩
      exact ⟨fun y_mem => ⟨y_mem.1, False.elim⟩, fun y_mem => ⟨y_mem.1, inside⟩⟩
    | false =>
      have body (z : ℝ³) : z ∈ closure (boxRegion (fun i => (center i : ℝ) - (half i : ℚ))
          (fun i => (center i : ℝ) + (half i : ℚ))) ↔ covers z (.box center half false) ∧
            ((center 2 - half 2 : ℚ) : ℝ) ≤ z 2 ∧ z 2 ≤ ((center 2 + half 2 : ℚ) : ℝ) := by
        rw [closure_boxRegion ordered]
        have each : (∀ i, (center i : ℝ) - (half i : ℚ) ≤ z i) ∧
            (∀ i, z i ≤ (center i : ℝ) + (half i : ℚ)) ↔
              ∀ i, |z i - (center i : ℝ)| ≤ (half i : ℚ) := by
          simp only [← forall_and, abs_le, neg_le_sub_iff_le_add, tsub_le_iff_left]
          exact forall_congr' fun i => and_congr (by rw [add_comm]) Iff.rfl
        have height : |z 2 - (center 2 : ℝ)| ≤ (half 2 : ℚ) ↔
            ((center 2 - half 2 : ℚ) : ℝ) ≤ z 2 ∧ z 2 ≤ ((center 2 + half 2 : ℚ) : ℝ) := by
          push_cast
          rw [abs_le, neg_le_sub_iff_le_add, tsub_le_iff_left, tsub_le_iff_right]
        refine each.trans ⟨fun near => ⟨⟨near 0, near 1⟩, height.mp (near 2)⟩, fun near i => ?_⟩
        fin_cases i
        exacts [near.1.1, near.1.2, height.mpr near.2]
      have alike : covers y (.box center half false) ↔ covers x (.box center half false) := by
        simp only [covers, first, second]
      have x_out := x_mem.2
      change x ∉ closure _ at x_out
      exact and_congr Iff.rfl ((not_congr ((body y).trans (and_congr alike Iff.rfl))).trans
        (not_body_iff (by simpa [Wall.hangs] using hangs) (mt (body x).mpr x_out) x_in y_in))
  | cylinder center radius half holdsCells =>
    have radius_pos : (0 : ℝ) < (radius : ℚ) := Rat.cast_pos.mpr radius.2
    have half_pos : (0 : ℝ) < (half : ℚ) := Rat.cast_pos.mpr half.2
    have flat (o : ℝ³) : planar (y - o) = planar (x - o) := by
      simp [planar, first, second]
    cases holdsCells with
    | true =>
      have low : ((center 2 : ℝ) - (half : ℚ)) ≤ gap.1 := by exact_mod_cast holds.1
      have high : (gap.2 : ℝ) ≤ (center 2 : ℝ) + (half : ℚ) := by exact_mod_cast holds.2
      have inside : y ∈ dishRegion (WithLp.toLp 2 fun i => (center i : ℝ)) (radius : ℚ)
          (half : ℚ) := by
        refine ⟨by rw [flat]; exact x_mem.2.1, ?_⟩
        change |y 2 - (center 2 : ℝ)| < _
        exact abs_lt.mpr ⟨by linarith [y_in.1], by linarith [y_in.2]⟩
      exact ⟨fun y_mem => ⟨y_mem.1, False.elim⟩, fun y_mem => ⟨y_mem.1, inside⟩⟩
    | false =>
      have body (z : ℝ³) : z ∈ closure (dishRegion (WithLp.toLp 2 fun i => (center i : ℝ))
          (radius : ℚ) (half : ℚ)) ↔ covers z (.cylinder center radius half false) ∧
            ((center 2 - half : ℚ) : ℝ) ≤ z 2 ∧ z 2 ≤ ((center 2 + half : ℚ) : ℝ) := by
        rw [closure_dishRegion radius_pos half_pos]
        change _ ∧ |z 2 - (center 2 : ℝ)| ≤ _ ↔ _
        rw [abs_le]
        push_cast
        refine and_congr Iff.rfl (and_congr ⟨fun _ => ?_, fun _ => ?_⟩ ⟨fun _ => ?_, fun _ => ?_⟩)
          <;> linarith
      have alike : covers y (.cylinder center radius half false) ↔
          covers x (.cylinder center radius half false) := by
        simp only [covers, flat]
      have x_out := x_mem.2
      change x ∉ closure _ at x_out
      exact and_congr Iff.rfl ((not_congr ((body y).trans (and_congr alike Iff.rfl))).trans
        (not_body_iff (by simpa [Wall.hangs] using hangs) (mt (body x).mpr x_out) x_in y_in))

/-- What several walls leave of the fluid over a place where there is some. -/
private theorem mem_cutAll_iff (hangs : ∀ wall ∈ walls, wall.hangs gap)
    (holds : ∀ wall ∈ walls, wall.holds gap) (x_mem : x ∈ (cutAll device walls).Ω)
    (x_in : (gap.1 : ℝ) < x 2 ∧ x 2 < gap.2) (first : y 0 = x 0) (second : y 1 = x 1)
    (y_in : (gap.1 : ℝ) < y 2 ∧ y 2 < gap.2) : y ∈ (cutAll device walls).Ω ↔ y ∈ device.Ω ∧
      ∀ wall ∈ walls, wall.covers x →
        ∀ left ∈ wall.clearance gap, y 2 - gap.1 < ((left : ℚ) : ℝ) := by
  induction walls with
  | nil => simp [cutAll]
  | cons wall walls each =>
    rw [List.forall_mem_cons] at hangs holds
    have each := each hangs.2 holds.2 (wall.cut_subset x_mem)
    refine (mem_cut_iff hangs.1 holds.1 x_mem x_in first second y_in).trans
      ((and_congr each Iff.rfl).trans ?_)
    rw [List.forall_mem_cons]
    tauto

end Wall

namespace Lattice

variable {lattice : Lattice} {walls : List Wall} {x y : ℝ³}

/-- The gap lies within the lattice. -/
theorem gap_mem (lattice : Lattice) (walls : List Wall) :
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

/-- The walls that hold the fluid leave the gap whole, since it is what they leave. -/
private theorem holds_gap : ∀ wall ∈ walls, wall.holds (lattice.gap walls) := by
  have shrink {wall : Wall} {gap gap' : ℚ × ℚ} (holds : wall.holds gap) (above : gap.1 ≤ gap'.1)
      (below : gap'.2 ≤ gap.2) : wall.holds gap' := by
    cases wall with
    | plane | sphere => trivial
    | box _ _ holdsCells | cylinder _ _ _ holdsCells =>
      cases holdsCells with
      | false => trivial
      | true => exact ⟨holds.1.trans above, below.trans holds.2⟩
  induction walls with
  | nil => simp
  | cons wall walls each =>
    rw [List.forall_mem_cons]
    cases wall with
    | plane | sphere => exact ⟨trivial, each⟩
    | box _ _ holdsCells | cylinder _ _ _ holdsCells =>
      cases holdsCells with
      | false => exact ⟨trivial, each⟩
      | true => exact ⟨⟨le_max_right _ _, min_le_right _ _⟩, fun wall wall_mem =>
          shrink (each wall wall_mem) (le_max_left _ _) (min_le_left _ _)⟩

/-- The fluid lies in the gap. -/
private theorem mem_gap {device : Device Side}
    (inside : device.Ω ⊆ boxRegion lattice.low lattice.high)
    (x_mem : x ∈ (Wall.cutAll device walls).Ω) :
    ((lattice.gap walls).1 : ℝ) < x 2 ∧ x 2 < (lattice.gap walls).2 := by
  induction walls with
  | nil =>
    have x_mem := inside x_mem 2
    rw [low_eq, high_eq] at x_mem
    exact x_mem
  | cons wall walls within =>
    have between := within (wall.cut_subset x_mem)
    cases wall with
    | plane | sphere => exact between
    | box center half holdsCells =>
      cases holdsCells with
      | false => exact between
      | true =>
        have held := x_mem.2 2
        change ((max _ (center 2 - half 2 : ℚ) : ℚ) : ℝ) < _ ∧
          _ < ((min _ (center 2 + half 2 : ℚ) : ℚ) : ℝ)
        push_cast
        exact ⟨max_lt between.1 held.1, lt_min between.2 held.2⟩
    | cylinder center radius half holdsCells =>
      cases holdsCells with
      | false => exact between
      | true =>
        have held : |x 2 - (center 2 : ℝ)| < (half : ℚ) := x_mem.2.2
        obtain ⟨low, high⟩ := abs_lt.mp held
        change ((max _ (center 2 - half : ℚ) : ℚ) : ℝ) < _ ∧
          _ < ((min _ (center 2 + half : ℚ) : ℚ) : ℝ)
        push_cast
        exact ⟨max_lt between.1 (by linarith), lt_min between.2 (by linarith)⟩

/-- **The depth is right.** Over a place where there is fluid, the fluid fills all from the floor to
the depth there, and nothing above. -/
theorem mem_cutAll_iff_depthAt {device : Device Side}
    (whole : device.Ω = boxRegion lattice.low lattice.high)
    (hangs : ∀ wall ∈ walls, wall.hangs (lattice.gap walls))
    (x_mem : x ∈ (Wall.cutAll device walls).Ω) (first : y 0 = x 0) (second : y 1 = x 1) :
    y ∈ (Wall.cutAll device walls).Ω ↔ ((lattice.gap walls).1 : ℝ) < y 2 ∧
      y 2 < (lattice.gap walls).1 + lattice.depthAt walls x := by
  have x_in := mem_gap whole.subset x_mem
  have wide : (lattice.gap walls).1 < (lattice.gap walls).2 := by exact_mod_cast x_in.1.trans x_in.2
  have deep : ((lattice.depth walls : ℚ) : ℝ) = (lattice.gap walls).2 - (lattice.gap walls).1 := by
    rw [depth, dite_eq_left wide]
    push_cast
    rfl
  rw [← sub_lt_iff_lt_add', lt_depthAt_iff, deep, sub_lt_sub_iff_right]
  constructor
  · intro y_mem
    have y_in := mem_gap whole.subset y_mem
    exact ⟨y_in.1, y_in.2,
      ((Wall.mem_cutAll_iff hangs holds_gap x_mem x_in first second y_in).mp y_mem).2⟩
  · rintro ⟨above, below, clear⟩
    refine (Wall.mem_cutAll_iff hangs holds_gap x_mem x_in first second ⟨above, below⟩).mpr
      ⟨?_, clear⟩
    have x_mem := whole.subset (Wall.cutAll_subset walls x_mem)
    have within := lattice.gap_mem walls
    rw [whole]
    intro i
    fin_cases i
    · exact first ▸ x_mem 0
    · exact second ▸ x_mem 1
    · refine ⟨lt_of_le_of_lt ?_ above, below.trans_le ?_⟩
      · rw [low_eq]
        exact_mod_cast within.1
      · rw [high_eq]
        exact_mod_cast within.2

end Lattice

/-! ### What a gap resists -/

namespace Shape

variable {names : Vocabulary}

/-- **The depth of the fluid over a place.** A device without a lattice has no ports, and its fluid
is still whatever resists it. -/
noncomputable def depthAt : Shape names → ℝ³ → ℝ
  | .chamber walls (some lattice) blocks _ => lattice.depthAt (if blocks then walls else [])
  | _ => fun _ => 1

/-- The depth has two positive bounds. -/
theorem depthAt_mem (shape : Shape names) : ∃ least most : ℝ, 0 < least ∧
    ∀ x, shape.depthAt x ∈ Icc least most := by
  match shape with
  | .chamber walls (some lattice) blocks _ =>
    exact ⟨_, _, Rat.cast_pos.mpr (lattice.lowest (if blocks then walls else [])).2,
      fun x => ⟨Lattice.lowest_le_depthAt x, Lattice.depthAt_le_depth x⟩⟩
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    exact ⟨1, 1, one_pos, fun _ => ⟨le_rfl, le_rfl⟩⟩

/-- The depth can be measured. -/
theorem measurable_depthAt (shape : Shape names) : Measurable shape.depthAt := by
  match shape with
  | .chamber _ (some _) _ _ => exact Lattice.measurable_depthAt
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. => exact measurable_const

/-- What a gap of this depth resists has two positive bounds. -/
theorem resistance_mem (μ : Positive) (shape : Shape names) : ∃ least most : ℝ, 0 < least ∧
    ∀ x, 12 * (μ : ℚ) / shape.depthAt x ^ 2 ∈ Icc least most := by
  obtain ⟨least, most, least_pos, mem⟩ := shape.depthAt_mem
  have pos : (0 : ℝ) < 12 * (μ : ℚ) := mul_pos (by norm_num) (Rat.cast_pos.mpr μ.2)
  have most_pos := least_pos.trans_le ((mem 0).1.trans (mem 0).2)
  refine ⟨12 * (μ : ℚ) / most ^ 2, 12 * (μ : ℚ) / least ^ 2, by positivity, fun x => ⟨?_, ?_⟩⟩
  · have depth_pos := least_pos.trans_le (mem x).1
    gcongr
    exact (mem x).2
  · gcongr
    exact (mem x).1

/-- What it resists can be measured. -/
theorem measurable_resistance (μ : Positive) (shape : Shape names) :
    Measurable fun x => 12 * (μ : ℚ) / shape.depthAt x ^ 2 :=
  measurable_const.div (shape.measurable_depthAt.pow_const 2)

/-- **What the floor and the ceiling of a device resist**, `12 μ / H²` for the viscosity `μ` and the
depth `H` at each place. -/
noncomputable def resistance (μ : Positive) (shape : Shape names) :
    shape.region.device.Resistance :=
  .byPlace _ (shape.measurable_resistance μ) (shape.resistance_mem μ)

/-- **With no wall in the way of the fluid its depth is that of the gap** everywhere, and the
resistance multiplies its velocity. -/
theorem resistance_of_isClear {walls : List Wall} {lattice : Lattice} {blocks : Bool}
    {ports : List (Port names)} (μ : Positive)
    (clear : isClear (.chamber walls (some lattice) blocks ports)) (some_port : ports ≠ [])
    (u : Lp ℝ³ 2 (region (.chamber walls (some lattice) blocks ports)).device.volume) :
    (resistance μ (.chamber walls (some lattice) blocks ports)).op u =
      (12 * (μ : ℚ) / ((lattice.depth (if blocks then walls else []) : ℚ) : ℝ) ^ 2) • u := by
  refine Device.Resistance.byPlace_eq (measurable_resistance μ _) (resistance_mem μ _)
    (fun x => ?_) u
  have none_hangs : ∀ wall ∈ if blocks then walls else [], ¬wall.covers x := by
    cases blocks with
    | false => simp
    | true =>
      simp only [isClear, Bool.not_true, Bool.false_or, List.isEmpty_eq_false_iff.mpr some_port,
        List.all_eq_true] at clear
      intro wall wall_mem
      have leaves := clear wall wall_mem
      cases wall with
      | plane | sphere => simp [Wall.covers]
      | box _ _ holdsCells | cylinder _ _ _ holdsCells =>
        cases holdsCells <;> simp_all [Wall.covers, Wall.leaves]
  have even : ∀ (gap : ℚ × ℚ) (whole : ℝ) (walls : List Wall),
      (∀ wall ∈ walls, ¬wall.covers x) → Lattice.under gap whole walls x = whole := by
    intro gap whole walls none_hangs
    induction walls with
    | nil => rfl
    | cons wall walls same =>
      rw [List.forall_mem_cons] at none_hangs
      simpa [Lattice.under, none_hangs.1] using same none_hangs.2
  simp only [depthAt, Lattice.depthAt, even _ _ _ none_hangs]

end Shape

end MicroSimulator.Document

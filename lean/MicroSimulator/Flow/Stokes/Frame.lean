module

public import MicroSimulator.Flow.Stokes.Sides /- Keeps, LeadsOut -/

/-!
# The frame of a port

A port may be narrower than the wall that it stands in. This module describes the fluid near such a
port. The port has a *frame*, a rectangle across one axis, `Frame`. Seen along that axis the fluid
near the frame is the same at every depth, `Frame.Borders`: it is all that lies before the plane of
the frame and within a set `S`, which goes on along the axis without an end. The edges of the frame
may stand in the wall or at the end of it. So moving outward from an edge must not lead into `S`
from outside.

All of this holds at the places of the frame, and each has some room around it. The frame is
compact, so one margin serves for all of them, `Frame.exists_margin`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace MicroSimulator

/-- **A place with one coordinate changed.** -/
noncomputable def shift (j : Fin 3) (a : ℝ) (x : ℝ³) : ℝ³ := x + a • EuclideanSpace.single j 1

/-- The coordinates of such a place. -/
theorem shift_apply (j : Fin 3) (a : ℝ) (x : ℝ³) (i : Fin 3) :
    shift j a x i = x i + if i = j then a else 0 := by
  simp [shift]

/-- A set that goes on along an axis is left by any step that leaves it across the axis. -/
theorem LeadsOut.shift {S : Set ℝ³} {i : Fin 3} (upright : ∀ x a, shift i a x ∈ S ↔ x ∈ S)
    {x v : ℝ³} (out : LeadsOut S x v) (a : ℝ) :
    LeadsOut S x (MicroSimulator.shift i a v) := by
  have goes : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => (p.1, MicroSimulator.shift i (-a) p.2.1, p.2.2))
      (𝓝 (x, MicroSimulator.shift i a v, 0)) (𝓝 (x, v, 0)) := by
    unfold MicroSimulator.shift
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    simp
  filter_upwards [goes.eventually out] with p leads t_pos off
  have := leads t_pos off
  rw [← upright _ (p.2.2 * a)] at this
  convert this using 2
  simp only [MicroSimulator.shift, smul_add, neg_smul, smul_neg, smul_smul]
  abel

/-- **A rectangle across an axis**, with the side on which the fluid lies. -/
structure Frame where
  /-- the axis -/
  axis : Fin 3
  /-- which way the fluid lies, up the axis or down -/
  side : ℝ
  /-- where the rectangle begins along each axis -/
  low : Fin 3 → ℝ
  /-- where it ends -/
  high : Fin 3 → ℝ

namespace Frame

variable (frame : Frame) {Ω S : Set ℝ³} {x y z : ℝ³} {ε : ℝ}

/-- **The rectangle**, with its edges. -/
def rect : Set ℝ³ := {x | ∀ j, frame.low j ≤ x j ∧ x j ≤ frame.high j}

/-- **What is near the rectangle.** -/
def box (ε : ℝ) : Set ℝ³ := {x | ∀ j, frame.low j - ε < x j ∧ x j < frame.high j + ε}

/-- The same with its sides. -/
def closedBox (ε : ℝ) : Set ℝ³ := {x | ∀ j, frame.low j - ε ≤ x j ∧ x j ≤ frame.high j + ε}

/-- **How deep in the fluid** a place lies, measured from the plane of the rectangle. -/
def depth (x : ℝ³) : ℝ := frame.side * (x frame.axis - frame.low frame.axis)

/-- **What lies over the rectangle**, at any depth, and by `τ` within its edges. -/
def core (τ : ℝ) : Set ℝ³ :=
  {x | ∀ j ≠ frame.axis, frame.low j + τ < x j ∧ x j < frame.high j - τ}

/-- The same with its sides. -/
def closedCore (τ : ℝ) : Set ℝ³ :=
  {x | ∀ j ≠ frame.axis, frame.low j + τ ≤ x j ∧ x j ≤ frame.high j - τ}

/-- **A rectangle that is one**: it lies in a plane, and it has some width. -/
structure IsFlat : Prop where
  /-- the fluid lies on one side -/
  side : frame.side = 1 ∨ frame.side = -1
  /-- the rectangle lies in a plane -/
  flat : frame.low frame.axis = frame.high frame.axis
  /-- it is wide -/
  wide : ∀ j ≠ frame.axis, frame.low j < frame.high j

variable {frame}

/-- What is near the rectangle, without its sides, is open. -/
theorem isOpen_box : IsOpen (frame.box ε) := by
  simp only [box, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const)

/-- With them it is closed. -/
theorem isClosed_closedBox : IsClosed (frame.closedBox ε) := by
  simp only [closedBox, Set.ofPred_forall]
  exact isClosed_iInter fun j =>
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const)

/-- What lies over the rectangle within its edges is open. -/
theorem isOpen_core {τ : ℝ} : IsOpen (frame.core τ) := by
  simp only [core, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const)

/-- With its sides it is closed. -/
theorem isClosed_closedCore {τ : ℝ} : IsClosed (frame.closedCore τ) := by
  simp only [closedCore, Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const)

/-- The depth changes continuously. -/
theorem continuous_depth : Continuous frame.depth :=
  continuous_const.mul ((PiLp.continuous_apply 2 _ _).sub continuous_const)

/-- What is near the rectangle is bounded as well. -/
theorem isCompact_closedBox : IsCompact (frame.closedBox ε) := by
  have same : frame.closedBox ε = WithLp.toLp 2 '' Set.pi univ fun j =>
      Icc (frame.low j - ε) (frame.high j + ε) := by
    ext x
    refine ⟨fun x_mem => ⟨WithLp.ofLp x, fun j _ => x_mem j, rfl⟩, ?_⟩
    rintro ⟨y, y_mem, rfl⟩ j
    exact y_mem j trivial
  rw [same]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The rectangle is what is at no distance from it. -/
theorem rect_eq : frame.rect = frame.closedBox 0 := by
  ext x
  simp [rect, closedBox]

/-- So it is compact. -/
theorem isCompact_rect : IsCompact frame.rect := rect_eq ▸ isCompact_closedBox

/-- What is nearer is near. -/
theorem box_subset {δ : ℝ} (le : δ ≤ ε) : frame.box δ ⊆ frame.box ε := fun x x_mem j =>
  ⟨by linarith [(x_mem j).1], by linarith [(x_mem j).2]⟩

/-- So it is with its sides, if it is nearer. -/
theorem closedBox_subset_box {δ : ℝ} (lt : δ < ε) : frame.closedBox δ ⊆ frame.box ε :=
  fun x x_mem j => ⟨by linarith [(x_mem j).1], by linarith [(x_mem j).2]⟩

/-- The sides only add to it. -/
theorem box_subset_closedBox : frame.box ε ⊆ frame.closedBox ε := fun _ x_mem j =>
  ⟨(x_mem j).1.le, (x_mem j).2.le⟩

/-- The rectangle is near itself. -/
theorem rect_subset_box (ε_pos : 0 < ε) : frame.rect ⊆ frame.box ε := fun x x_mem j =>
  ⟨by linarith [(x_mem j).1], by linarith [(x_mem j).2]⟩

/-- **Near a rectangle there is a margin** in which holds, of places that are near one place of it,
all that holds near each of its places. -/
private theorem exists_box (le : ∀ j, frame.low j ≤ frame.high j) {V : Set (ℝ³ × ℝ³)}
    (V_mem : ∀ x ∈ frame.rect, V ∈ 𝓝 (x, x)) : ∃ ε > 0, ∀ y ∈ frame.box ε, ∀ z ∈ frame.box ε,
      (∀ j, y j = z j ∨ frame.low j = frame.high j) → (y, z) ∈ V := by
  have diagonal : IsCompact ((fun x : ℝ³ => (x, x)) '' frame.rect) :=
    isCompact_rect.image (by fun_prop)
  obtain ⟨δ, δ_pos, sub⟩ := diagonal.exists_thickening_subset_open isOpen_interior
    (image_subset_iff.mpr fun x x_mem => mem_interior_iff_mem_nhds.mpr (V_mem x x_mem))
  refine ⟨δ / 2, by positivity, fun y y_mem z z_mem same => interior_subset (sub ?_)⟩
  let r : ℝ³ := WithLp.toLp 2 fun j => max (frame.low j) (min (frame.high j) (y j))
  have r_mem : r ∈ frame.rect := fun j =>
    ⟨le_max_left _ _, max_le (le j) (min_le_left _ _)⟩
  have near (w : ℝ³) (w_mem : w ∈ frame.box (δ / 2))
      (same : ∀ j, y j = w j ∨ frame.low j = frame.high j) : dist w r < δ := by
    have each (j : Fin 3) : dist (w j) (r j) ^ 2 ≤ (δ / 2) ^ 2 := by
      refine pow_le_pow_left₀ dist_nonneg ?_ 2
      have w_near := w_mem j
      have y_near := y_mem j
      change |w j - max (frame.low j) (min (frame.high j) (y j))| ≤ _
      rcases same j with same | same
      · rw [same]
        rcases le_total (w j) (frame.high j) with a | a <;>
          rcases le_total (frame.low j) (w j) with b | b <;>
            simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, a, b, le j] <;>
              exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have : max (frame.low j) (min (frame.high j) (y j)) = frame.low j :=
          max_eq_left (same ▸ min_le_left _ _)
        rw [this]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [EuclideanSpace.dist_eq]
    refine (Real.sqrt_lt' δ_pos).mpr ?_
    rw [Fin.sum_univ_three]
    nlinarith [each 0, each 1, each 2]
  refine Metric.mem_thickening_iff.mpr ⟨(r, r), mem_image_of_mem _ r_mem, ?_⟩
  exact max_lt (near y y_mem fun _ => .inl rfl) (near z z_mem same)

/-- What holds near each place holds in a margin. -/
theorem exists_box_subset (le : ∀ j, frame.low j ≤ frame.high j) {U : Set ℝ³}
    (U_mem : ∀ x ∈ frame.rect, U ∈ 𝓝 x) : ∃ ε > 0, frame.box ε ⊆ U := by
  obtain ⟨ε, ε_pos, near⟩ := exists_box le (V := Prod.fst ⁻¹' U) fun x x_mem =>
    continuous_fst.continuousAt (U_mem x x_mem)
  exact ⟨ε, ε_pos, fun y y_mem => near y y_mem y y_mem fun _ => .inl rfl⟩

variable (frame) in
/-- **How the fluid lies at a frame.** -/
structure Borders (Ω S : Set ℝ³) : Prop where
  /-- the frame is a rectangle -/
  flat : frame.IsFlat
  /-- the set goes on along the axis -/
  upright : ∀ x a, shift frame.axis a x ∈ S ↔ x ∈ S
  /-- it does not hold its sides -/
  open_S : IsOpen S
  /-- the fluid is what lies in it before the plane -/
  fluid : ∀ x ∈ frame.rect, ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ 0 < frame.depth y ∧ y ∈ S
  /-- some direction leads out of it along the plane -/
  out : ∀ x ∈ frame.rect, ∃ v, v frame.axis = 0 ∧ LeadsOut S x v
  /-- outward from an upper edge nothing leads in -/
  upper : ∀ x ∈ frame.rect, ∀ j ≠ frame.axis, x j = frame.high j → Keeps S j true x
  /-- nor from a lower one -/
  lower : ∀ x ∈ frame.rect, ∀ j ≠ frame.axis, x j = frame.low j → Keeps S j false x

/-- **At a frame some direction leads out of the fluid**, though none need run along the port. -/
theorem Borders.exists_leadsOut (borders : frame.Borders Ω S) (x_mem : x ∈ frame.rect) :
    ∃ v, LeadsOut Ω x v := by
  obtain ⟨v, along, out⟩ := borders.out x x_mem
  let w := MicroSimulator.shift frame.axis (-frame.side) v
  have falls : frame.side * w frame.axis < 0 := by
    simp only [w, shift_apply, along, ite_true, zero_add]
    rcases borders.flat.side with side | side <;> simp [side]
  have down : LeadsOut {y | 0 < frame.depth y} x w := by
    have line : Continuous fun p : ℝ³ × ℝ³ × ℝ => frame.side * p.2.1 frame.axis := by fun_prop
    filter_upwards [line.continuousAt.eventually (gt_mem_nhds falls)]
      with ⟨y, u, t⟩ falls t_pos off
    have deeper : frame.depth (y + t • u) = frame.depth y + t * (frame.side * u frame.axis) := by
      simp only [depth, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [not_lt, deeper] at off t_pos falls ⊢
    linarith [mul_neg_of_pos_of_neg t_pos falls]
  exact ⟨w, (down.inter (out.shift borders.upright _)).congr
    ((borders.fluid x x_mem).mono fun _ same => same.symm)⟩

variable (frame) in
/-- **A margin around a frame** in which the fluid lies as it does there, and in which nothing else
holds that `U` excludes. -/
structure Margin (Ω S U : Set ℝ³) (ε : ℝ) : Prop where
  /-- there is some -/
  pos : 0 < ε
  /-- it is less than the width -/
  wide : ∀ j ≠ frame.axis, 8 * ε < frame.high j - frame.low j
  /-- what is excluded -/
  sub : frame.box ε ⊆ U
  /-- the fluid -/
  fluid : ∀ y ∈ frame.box ε, y ∈ Ω ↔ 0 < frame.depth y ∧ y ∈ S
  /-- the directions -/
  out : ∀ y ∈ frame.box ε, ∃ v, v frame.axis = 0 ∧ LeadsOut S y v
  /-- the upper edges -/
  upper : ∀ j ≠ frame.axis, ∀ y ∈ frame.box ε, ∀ a ≥ 0, frame.high j - ε < y j →
    shift j a y ∈ frame.box ε → shift j a y ∈ S → y ∈ S
  /-- the lower ones -/
  lower : ∀ j ≠ frame.axis, ∀ y ∈ frame.box ε, ∀ a ≥ 0, y j < frame.low j + ε →
    shift j (-a) y ∈ frame.box ε → shift j (-a) y ∈ S → y ∈ S

/-- The rectangle is one. -/
theorem IsFlat.le (flat : frame.IsFlat) (j : Fin 3) : frame.low j ≤ frame.high j := by
  by_cases same : j = frame.axis
  · exact same ▸ flat.flat.le
  · exact (flat.wide j same).le

/-- One edge has a margin. -/
private theorem exists_edge (flat : frame.IsFlat) {j : Fin 3} (ne : j ≠ frame.axis) (up : Bool)
    (keeps : ∀ x ∈ frame.rect, x j = (if up then frame.high j else frame.low j) →
      Keeps S j up x) :
    ∃ ε > 0, ∀ y ∈ frame.box ε, ∀ z ∈ frame.box ε, (∀ k ≠ j, y k = z k) →
      (if up then frame.high j - ε < y j ∧ y j ≤ z j else y j < frame.low j + ε ∧ z j ≤ y j) →
        z ∈ S → y ∈ S := by
  -- the edge is a rectangle as well
  let edge : Frame := { frame with
    low := Function.update frame.low j (if up then frame.high j else frame.low j)
    high := Function.update frame.high j (if up then frame.high j else frame.low j) }
  have low_eq (k : Fin 3) : edge.low k =
      if k = j then (if up then frame.high j else frame.low j) else frame.low k := by
    by_cases same : k = j
    · subst same
      simp [edge]
    · simp [edge, same]
  have high_eq (k : Fin 3) : edge.high k =
      if k = j then (if up then frame.high j else frame.low j) else frame.high k := by
    by_cases same : k = j
    · subst same
      simp [edge]
    · simp [edge, same]
  have order := flat.le j
  obtain ⟨ε, ε_pos, near⟩ := exists_box (frame := edge)
    (V := {p | (∀ k ≠ j, p.1 k = p.2 k) → (if up then p.1 j ≤ p.2 j else p.2 j ≤ p.1 j) →
      p.2 ∈ S → p.1 ∈ S}) (fun k => by
      rw [low_eq, high_eq]
      split_ifs <;> first | exact le_rfl | exact flat.le k) fun x x_mem => by
    have here := x_mem j
    simp only [low_eq, high_eq, ite_true] at here
    refine keeps x (fun k => ?_) (le_antisymm here.2 here.1)
    by_cases same : k = j
    · subst same
      constructor <;> split_ifs at here <;> linarith
    · have := x_mem k
      simpa [low_eq, high_eq, same] using this
  refine ⟨ε, ε_pos, fun y y_mem z z_mem agree along inside =>
    near y (fun k => ?_) z (fun k => ?_) (fun k => ?_) agree ?_ inside⟩
  · by_cases same : k = j
    · subst same
      have := y_mem k
      have := z_mem k
      simp only [low_eq, high_eq, ite_true]
      split_ifs at along ⊢ <;> constructor <;> linarith
    · simpa [low_eq, high_eq, same] using y_mem k
  · by_cases same : k = j
    · subst same
      have := y_mem k
      have := z_mem k
      simp only [low_eq, high_eq, ite_true]
      split_ifs at along ⊢ <;> constructor <;> linarith
    · simpa [low_eq, high_eq, same] using z_mem k
  · by_cases same : k = j
    · subst same
      exact .inr (by simp [low_eq, high_eq])
    · exact .inl (agree k same)
  · change if up then y j ≤ z j else z j ≤ y j
    split_ifs at along ⊢
    exacts [along.2, along.2]

/-- **A frame has a margin** in which the fluid lies as it does at the frame. -/
theorem Borders.exists_margin (borders : frame.Borders Ω S) {U : Set ℝ³}
    (U_mem : ∀ x ∈ frame.rect, U ∈ 𝓝 x) : ∃ ε, frame.Margin Ω S U ε := by
  have flat := borders.flat
  obtain ⟨ε₁, ε₁_pos, near₁⟩ := exists_box_subset (frame := frame) flat.le
    (U := U ∩ {y | (y ∈ Ω ↔ 0 < frame.depth y ∧ y ∈ S) ∧
      ∃ v, v frame.axis = 0 ∧ LeadsOut S y v}) fun x x_mem => by
    obtain ⟨v, along, leads⟩ := borders.out x x_mem
    filter_upwards [U_mem x x_mem, borders.fluid x x_mem, leads.eventually_nhds] with y a b c
    exact ⟨a, b, v, along, c⟩
  have edges (j : Fin 3) (up : Bool) : ∃ ε > 0, j ≠ frame.axis → ∀ y ∈ frame.box ε,
      ∀ z ∈ frame.box ε, (∀ k ≠ j, y k = z k) →
        (if up then frame.high j - ε < y j ∧ y j ≤ z j else y j < frame.low j + ε ∧ z j ≤ y j) →
          z ∈ S → y ∈ S := by
    by_cases same : j = frame.axis
    · exact ⟨1, one_pos, fun ne => absurd same ne⟩
    obtain ⟨ε, ε_pos, near⟩ := exists_edge (S := S) flat same up fun x x_mem on => by
      cases up
      · exact borders.lower x x_mem j same (by simpa using on)
      · exact borders.upper x x_mem j same (by simpa using on)
    exact ⟨ε, ε_pos, fun _ => near⟩
  choose ε₂ ε₂_pos near₂ using edges
  have widths (j : Fin 3) : ∃ ε > 0, j ≠ frame.axis → 8 * ε < frame.high j - frame.low j := by
    by_cases same : j = frame.axis
    · exact ⟨1, one_pos, fun ne => absurd same ne⟩
    · have := flat.wide j same
      exact ⟨(frame.high j - frame.low j) / 16, by linarith, fun _ => by linarith⟩
  choose ε₃ ε₃_pos wide using widths
  obtain ⟨ε, ε_pos, le₁, le₂, le₃⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ (∀ j up, ε ≤ ε₂ j up) ∧ ∀ j, ε ≤ ε₃ j := by
    obtain ⟨a, a_le⟩ := Finite.exists_min fun p : Fin 3 × Bool => ε₂ p.1 p.2
    obtain ⟨b, b_le⟩ := Finite.exists_min ε₃
    refine ⟨min ε₁ (min (ε₂ a.1 a.2) (ε₃ b)),
      lt_min ε₁_pos (lt_min (ε₂_pos _ _) (ε₃_pos _)), min_le_left _ _, fun j up => ?_, fun j => ?_⟩
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (a_le (j, up))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (b_le j)
  have within (y : ℝ³) (y_mem : y ∈ frame.box ε) := near₁ (box_subset le₁ y_mem)
  refine ⟨ε, ε_pos, fun j ne => ?_, fun y y_mem => (within y y_mem).1,
    fun y y_mem => (within y y_mem).2.1, fun y y_mem => (within y y_mem).2.2,
    fun j ne y y_mem a a_nonneg edge there => ?_, fun j ne y y_mem a a_nonneg edge there => ?_⟩
  · linarith [wide j ne, le₃ j]
  · refine near₂ j true ne y (box_subset (le₂ j true) y_mem) _ (box_subset (le₂ j true) there)
      (fun k other => by simp [shift_apply, other]) ?_
    simp only [ite_true, shift_apply]
    exact ⟨by linarith [le₂ j true], by linarith⟩
  · refine near₂ j false ne y (box_subset (le₂ j false) y_mem) _ (box_subset (le₂ j false) there)
      (fun k other => by simp [shift_apply, other]) ?_
    simp only [Bool.false_eq_true, ite_false, ite_true, shift_apply]
    exact ⟨by linarith [le₂ j false], by linarith⟩

end Frame

end MicroSimulator

module

public import MicroSimulator.Flow.Stokes.Frame /- Frame, Margin -/
public import MicroSimulator.Flow.Stokes.Inside /- Inside -/

/-!
# A plate around a port

A thin plate is laid on the wall around the frame of a port, `Frame.Plate`. It has a hole over the
port, a little narrower than the frame, and it thins out to nothing at some distance from it. The
fluid that is left is a device inside the first, `Device.inside_plated`.

In this device the port is a whole end of the fluid, since the hole is a channel that it ends. So
the plate does away with a port that is narrower than its wall. The walls of the device still give
way: at each place of the plate some direction leads out of the fluid, and at the port one that runs
along it, `Plate.exists_leadsOut`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace MicroSimulator

/-- What a set is near a place says whether the place is in its closure. -/
theorem mem_closure_congr_nhds {A B : Set ℝ³} {x : ℝ³} (same : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    x ∈ closure A ↔ x ∈ closure B := by
  rw [mem_closure_iff_frequently, mem_closure_iff_frequently, frequently_congr same]

/-- And whether it is in its boundary. -/
theorem mem_frontier_congr_nhds {A B : Set ℝ³} {x : ℝ³} (same : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    x ∈ frontier A ↔ x ∈ frontier B := by
  rw [frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure]
  exact and_congr (mem_closure_congr_nhds same)
    (mem_closure_congr_nhds (same.mono fun _ => not_congr))

/-- The way out of an open set crosses its boundary. -/
theorem exists_mem_frontier {Ω : Set ℝ³} (open_Ω : IsOpen Ω) {z w : ℝ³} (z_mem : z ∈ Ω)
    (w_off : w ∉ Ω) : ∃ y ∈ segment ℝ z w, y ∈ frontier Ω := by
  by_contra! none
  rw [open_Ω.frontier_eq] at none
  have w_out : w ∉ closure Ω := fun w_mem => none w (right_mem_segment ℝ z w) ⟨w_mem, w_off⟩
  obtain ⟨y, -, y_mem, y_off⟩ := (convex_segment z w).isPreconnected Ω (closure Ω)ᶜ open_Ω
    isClosed_closure.isOpen_compl
    (fun y y_mem => or_iff_not_imp_left.mpr fun off closed => none y y_mem ⟨closed, off⟩)
    ⟨z, left_mem_segment ℝ z w, z_mem⟩ ⟨w, right_mem_segment ℝ z w, w_out⟩
  exact y_off (subset_closure y_mem)

/-- **What does not lead in along an axis** may be added to a direction that leads out. -/
theorem LeadsOut.add_keeps {S : Set ℝ³} {j : Fin 3} {x v : ℝ³} (out : LeadsOut S x v) {a : ℝ}
    (keeps : Keeps S j true x ∧ 0 ≤ a ∨ Keeps S j false x ∧ a ≤ 0) :
    LeadsOut S x (MicroSimulator.shift j a v) := by
  unfold MicroSimulator.shift
  have second : Tendsto (fun p : ℝ³ × ℝ³ × ℝ =>
      (p.1 + (p.2.2 * a) • EuclideanSpace.single j (1 : ℝ),
        p.2.1 - a • EuclideanSpace.single j (1 : ℝ), p.2.2))
      (𝓝 (x, v + a • EuclideanSpace.single j (1 : ℝ), 0)) (𝓝 (x, v, 0)) := by
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    simp
  have pair : Tendsto (fun p : ℝ³ × ℝ³ × ℝ =>
      (p.1, p.1 + (p.2.2 * a) • EuclideanSpace.single j (1 : ℝ)))
      (𝓝 (x, v + a • EuclideanSpace.single j (1 : ℝ), 0)) (𝓝 (x, x)) := by
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    simp
  have step : ∀ᶠ p : ℝ³ × ℝ³ × ℝ in 𝓝 (x, v + a • EuclideanSpace.single j (1 : ℝ), 0),
      0 < p.2.2 → p.1 ∉ S → p.1 + (p.2.2 * a) • EuclideanSpace.single j (1 : ℝ) ∉ S := by
    rcases keeps with ⟨keeps, sign⟩ | ⟨keeps, sign⟩
    · filter_upwards [pair.eventually keeps] with p keep t_pos off inside
      exact off (keep (fun k ne => by simp [ne]) (by simpa using mul_nonneg t_pos.le sign) inside)
    · filter_upwards [pair.eventually keeps] with p keep t_pos off inside
      exact off (keep (fun k ne => by simp [ne])
        (by simpa using mul_nonpos_of_nonneg_of_nonpos t_pos.le sign) inside)
  filter_upwards [step, second.eventually out] with p one two t_pos off
  have := two t_pos (one t_pos off)
  convert this using 2
  simp only [smul_sub, smul_smul]
  abel

namespace Frame

variable (frame : Frame) {Ω Ω' S U : Set ℝ³} {x y z : ℝ³} {ε : ℝ}

/-- **A plate around a frame**, as thick as a cut-off makes it. -/
structure Plate (ε : ℝ) where
  /-- the cut-off, by which it thins out -/
  g : ℝ³ → ℝ
  /-- its height -/
  h : ℝ
  /-- how far the hole stays within the edges of the frame -/
  τ : ℝ
  /-- it is smooth -/
  smooth : ContDiff ℝ ∞ g
  /-- it is a share -/
  share : ∀ x, 0 ≤ g x ∧ g x ≤ 1
  /-- it is whole near the frame -/
  one : ∀ x ∈ frame.closedBox (ε / 4), ∀ᶠ y in 𝓝 x, g y = 1
  /-- it is nothing farther off -/
  zero : ∀ x ∉ frame.box (ε / 2), ∀ᶠ y in 𝓝 x, g y = 0
  /-- it has a height -/
  h_pos : 0 < h
  /-- the hole is narrower than the frame -/
  τ_pos : 0 < τ
  /-- by less than the margin -/
  τ_lt : τ < ε / 8
  /-- it does not rise steeply -/
  gentle : ∀ x y, h * |g x - g y| ≤ ‖x - y‖ / 2

variable {frame} (plate : frame.Plate ε)

namespace Plate

/-- **What the plate takes** from the fluid, with what lies on it. -/
def solid : Set ℝ³ :=
  {x ∈ frame.closedBox (ε / 2) | x ∉ frame.core plate.τ ∧ 0 ≤ frame.depth x ∧
    frame.depth x ≤ plate.h * plate.g x}

/-- **What it leaves** of a set. -/
def left (Ω : Set ℝ³) : Set ℝ³ :=
  {x ∈ Ω | plate.h * plate.g x < frame.depth x ∨ x ∈ frame.core plate.τ ∨
    x ∉ frame.closedBox (ε / 2)}

/-- **What it leaves**, going on behind the port. -/
def onward (Ω' S : Set ℝ³) : Set ℝ³ :=
  {x ∈ Ω' | plate.h * plate.g x < frame.depth x ∨ x ∉ frame.closedBox (ε / 2)} ∪
    {x ∈ S | x ∈ frame.core plate.τ ∧ x ∈ frame.closedBox (ε / 2)}

variable {plate}

/-- The height of the plate changes continuously. -/
private theorem continuous_height : Continuous fun x => plate.h * plate.g x :=
  continuous_const.mul plate.smooth.continuous

/-- It is nowhere below the wall. -/
private theorem height_nonneg (x : ℝ³) : 0 ≤ plate.h * plate.g x :=
  mul_nonneg plate.h_pos.le (plate.share x).1

/-- Away from the frame it is nothing. -/
theorem height_eq_zero (x_off : x ∉ frame.closedBox (ε / 2)) : plate.h * plate.g x = 0 := by
  rw [(plate.zero x fun inside => x_off (box_subset_closedBox inside)).self_of_nhds, mul_zero]

/-- The plate holds its sides. -/
theorem isClosed_solid : IsClosed plate.solid := by
  have same : plate.solid = frame.closedBox (ε / 2) ∩ ((frame.core plate.τ)ᶜ ∩
      ({x | 0 ≤ frame.depth x} ∩ {x | frame.depth x ≤ plate.h * plate.g x})) := rfl
  rw [same]
  exact isClosed_closedBox.inter (isOpen_core.isClosed_compl.inter
    ((isClosed_le continuous_const continuous_depth).inter
      (isClosed_le continuous_depth continuous_height)))

/-- So what it leaves of an open set is open. -/
theorem isOpen_left (open_Ω : IsOpen Ω) : IsOpen (plate.left Ω) := by
  have same : plate.left Ω = Ω ∩ ({x | plate.h * plate.g x < frame.depth x} ∪
      (frame.core plate.τ ∪ (frame.closedBox (ε / 2))ᶜ)) := rfl
  rw [same]
  exact open_Ω.inter ((isOpen_lt continuous_height continuous_depth).union
    (isOpen_core.union isClosed_closedBox.isOpen_compl))

/-- Away from the plate it leaves everything. -/
theorem left_far (x_off : x ∉ frame.closedBox (ε / 2)) :
    ∀ᶠ y in 𝓝 x, y ∈ plate.left Ω ↔ y ∈ Ω := by
  filter_upwards [isClosed_closedBox.isOpen_compl.mem_nhds x_off] with y y_off
  exact ⟨fun y_mem => y_mem.1, fun y_mem => ⟨y_mem, .inr (.inr y_off)⟩⟩

/-- So it does beside the plate and over the hole. -/
theorem left_beside (x_off : x ∉ plate.solid)
    (before : x ∈ frame.closedBox (ε / 2) → 0 ≤ frame.depth x) :
    ∀ᶠ y in 𝓝 x, y ∈ plate.left Ω ↔ y ∈ Ω := by
  by_cases x_near : x ∈ frame.closedBox (ε / 2)
  swap
  · exact left_far x_near
  by_cases x_core : x ∈ frame.core plate.τ
  · filter_upwards [isOpen_core.mem_nhds x_core] with y y_core
    exact ⟨fun y_mem => y_mem.1, fun y_mem => ⟨y_mem, .inr (.inl y_core)⟩⟩
  · have above : plate.h * plate.g x < frame.depth x := by
      by_contra below
      exact x_off ⟨x_near, x_core, before x_near, not_lt.mp below⟩
    filter_upwards [(isOpen_lt continuous_height continuous_depth).mem_nhds above] with y y_above
    exact ⟨fun y_mem => y_mem.1, fun y_mem => ⟨y_mem, .inl y_above⟩⟩

variable (margin : frame.Margin Ω S U ε)
include margin

omit margin in
/-- The plate lies within the margin. -/
theorem _root_.MicroSimulator.Frame.closedBox_half_subset (ε_pos : 0 < ε) :
    frame.closedBox (ε / 2) ⊆ frame.box ε := closedBox_subset_box (by linarith)

/-- **Near the frame the plate leaves** what is above it and what is over the hole. -/
theorem mem_left (y_mem : y ∈ frame.box ε) : y ∈ plate.left Ω ↔
    0 < frame.depth y ∧ y ∈ S ∧
      (plate.h * plate.g y < frame.depth y ∨ y ∈ frame.core plate.τ) := by
  constructor
  · rintro ⟨inside, cases⟩
    obtain ⟨deep, y_S⟩ := (margin.fluid y y_mem).mp inside
    refine ⟨deep, y_S, ?_⟩
    rcases cases with above | over | far
    · exact .inl above
    · exact .inr over
    · exact .inl (by rwa [height_eq_zero far])
  · rintro ⟨deep, y_S, cases⟩
    exact ⟨(margin.fluid y y_mem).mpr ⟨deep, y_S⟩, cases.imp_right .inl⟩

/-- **The same behind the port**, where the fluid goes on. -/
theorem mem_onward (flat : frame.IsFlat) (same : ∀ y ∈ frame.box ε, y ∈ Ω' ↔ y ∈ Ω)
    (y_mem : y ∈ frame.box ε) (before : -(ε / 2) < frame.depth y) : y ∈ plate.onward Ω' S ↔
      y ∈ S ∧ (plate.h * plate.g y < frame.depth y ∨ y ∈ frame.core plate.τ) := by
  constructor
  · rintro (⟨inside, cases⟩ | ⟨y_S, over, -⟩)
    · obtain ⟨deep, y_S⟩ := (margin.fluid y y_mem).mp ((same y y_mem).mp inside)
      exact ⟨y_S, .inl (cases.elim id fun far => by rwa [height_eq_zero far])⟩
    · exact ⟨y_S, .inr over⟩
  · rintro ⟨y_S, above | over⟩
    · exact .inl ⟨(same y y_mem).mpr ((margin.fluid y y_mem).mpr
        ⟨(height_nonneg y).trans_lt above, y_S⟩), .inl above⟩
    · by_cases near : y ∈ frame.closedBox (ε / 2)
      · exact .inr ⟨y_S, over, near⟩
      · refine .inl ⟨(same y y_mem).mpr ((margin.fluid y y_mem).mpr ⟨?_, y_S⟩), .inr near⟩
        -- it is farther off along the axis alone
        by_contra shallow
        refine near fun j => ?_
        by_cases along : j = frame.axis
        · subst along
          have level := flat.flat
          have := margin.pos
          unfold depth at before shallow
          rcases flat.side with side | side <;> rw [side] at before shallow <;>
            constructor <;> linarith
        · have := over j along
          have := plate.τ_pos
          have := margin.pos
          constructor <;> linarith

/-- The fluid lies on one side of the frame. -/
theorem depth_nonneg (x_mem : x ∈ closure Ω) (x_box : x ∈ frame.box ε) : 0 ≤ frame.depth x := by
  by_contra! behind
  obtain ⟨y, ⟨y_box, y_behind⟩, y_mem⟩ := mem_closure_iff.mp x_mem _
    (isOpen_box.inter (isOpen_lt continuous_depth continuous_const)) ⟨x_box, behind⟩
  exact y_behind.not_gt ((margin.fluid y y_box).mp y_mem).1

/-! ### Directions that lead out -/

/-- **Beside the hole some direction leads out** along the plate. -/
private theorem exists_across (x_mem : x ∈ frame.closedBox (ε / 2)) :
    ∃ v, v frame.axis = 0 ∧ LeadsOut S x v ∧ LeadsOut (frame.core plate.τ) x v := by
  have ε_pos := margin.pos
  have x_box := closedBox_half_subset ε_pos x_mem
  have τ_lt := plate.τ_lt
  -- one axis after the other
  have turn (j : Fin 3) (v : ℝ³) (out : LeadsOut S x v) : ∃ a, (j = frame.axis → a = 0) ∧
      LeadsOut S x (shift j a v) ∧ (j ≠ frame.axis →
        (frame.high j - plate.τ ≤ x j → 0 < shift j a v j) ∧
          (x j ≤ frame.low j + plate.τ → shift j a v j < 0)) := by
    by_cases same : j = frame.axis
    · exact ⟨0, fun _ => rfl, by simpa [shift] using out, fun ne => absurd same ne⟩
    have wide := margin.wide j same
    have near : ∀ᶠ p : ℝ³ × ℝ³ in 𝓝 (x, x), p.1 ∈ frame.box ε ∧ p.2 ∈ frame.box ε :=
      (continuous_fst.continuousAt.eventually (isOpen_box.mem_nhds x_box)).and
        (continuous_snd.continuousAt.eventually (isOpen_box.mem_nhds x_box))
    have moved {p : ℝ³ × ℝ³} (agree : ∀ k ≠ j, p.1 k = p.2 k) :
        shift j (p.2 j - p.1 j) p.1 = p.2 := by
      ext k
      by_cases here : k = j
      · subst here
        simp [shift_apply]
      · simp [shift_apply, here, agree k here]
    have line : Continuous fun p : ℝ³ × ℝ³ => p.1 j := by fun_prop
    by_cases high : frame.high j - plate.τ ≤ x j
    · refine ⟨|v j| + 1, fun h => absurd h same, out.add_keeps (.inl ⟨?_, by positivity⟩),
        fun _ => ⟨fun _ => ?_, fun low => ?_⟩⟩
      · filter_upwards [near, line.continuousAt.eventually
          (lt_mem_nhds (show frame.high j - ε < x j by linarith))]
          with p both edge agree order inside
        exact margin.upper j same p.1 both.1 (p.2 j - p.1 j) (by simpa using order) edge
          ((moved agree).symm ▸ both.2) ((moved agree).symm ▸ inside)
      · simp only [shift_apply, ite_true]
        linarith [neg_abs_le (v j)]
      · linarith
    by_cases low : x j ≤ frame.low j + plate.τ
    · refine ⟨-(|v j| + 1), fun h => absurd h same, out.add_keeps (.inr ⟨?_, ?_⟩),
        fun _ => ⟨fun high' => absurd high' high, fun _ => ?_⟩⟩
      · filter_upwards [near, line.continuousAt.eventually
          (gt_mem_nhds (show x j < frame.low j + ε by linarith))]
          with p both edge agree order inside
        refine margin.lower j same p.1 both.1 (p.1 j - p.2 j) (by simpa using order) edge ?_ ?_
        · rw [neg_sub, moved agree]
          exact both.2
        · rw [neg_sub, moved agree]
          exact inside
      · have := abs_nonneg (v j)
        linarith
      · simp only [shift_apply, ite_true]
        linarith [le_abs_self (v j)]
    · exact ⟨0, fun _ => rfl, by simpa [shift] using out, fun _ =>
        ⟨fun h => absurd h high, fun h => absurd h low⟩⟩
  obtain ⟨v, along, out⟩ := margin.out x x_box
  obtain ⟨a, a_axis, out₀, signs₀⟩ := turn 0 v out
  obtain ⟨b, b_axis, out₁, signs₁⟩ := turn 1 _ out₀
  obtain ⟨c, c_axis, out₂, signs₂⟩ := turn 2 _ out₁
  let w := shift 2 c (shift 1 b (shift 0 a v))
  have signs (j : Fin 3) (ne : j ≠ frame.axis) :
      (frame.high j - plate.τ ≤ x j → 0 < w j) ∧ (x j ≤ frame.low j + plate.τ → w j < 0) := by
    fin_cases j
    · simpa [w, shift_apply] using signs₀ ne
    · simpa [w, shift_apply] using signs₁ ne
    · simpa [w, shift_apply] using signs₂ ne
  refine ⟨w, ?_, out₂, ?_⟩
  · simp only [w, shift_apply, along, zero_add]
    split_ifs with one two three two three three <;> simp_all
  · -- a place out of the hole is so along some axis, and stays so
    have start (j : Fin 3) : Continuous fun p : ℝ³ × ℝ³ × ℝ => p.1 j := by fun_prop
    have ways (j : Fin 3) : Continuous fun p : ℝ³ × ℝ³ × ℝ => p.2.1 j := by fun_prop
    have each (j : Fin 3) : ∀ᶠ p : ℝ³ × ℝ³ × ℝ in 𝓝 (x, w, 0), j ≠ frame.axis →
        (frame.high j - plate.τ ≤ p.1 j → 0 < p.2.1 j) ∧
          (p.1 j ≤ frame.low j + plate.τ → p.2.1 j < 0) := by
      by_cases ne : j ≠ frame.axis
      swap
      · exact .of_forall fun _ h => absurd h ne
      have one : ∀ᶠ p : ℝ³ × ℝ³ × ℝ in 𝓝 (x, w, 0),
          frame.high j - plate.τ ≤ p.1 j → 0 < p.2.1 j := by
        by_cases high : frame.high j - plate.τ ≤ x j
        · exact ((ways j).continuousAt.eventually (lt_mem_nhds ((signs j ne).1 high))).mono
            fun _ pos _ => pos
        · exact ((start j).continuousAt.eventually (gt_mem_nhds (not_le.mp high))).mono
            fun _ lt le => absurd le (not_le.mpr lt)
      have two : ∀ᶠ p : ℝ³ × ℝ³ × ℝ in 𝓝 (x, w, 0),
          p.1 j ≤ frame.low j + plate.τ → p.2.1 j < 0 := by
        by_cases low : x j ≤ frame.low j + plate.τ
        · exact ((ways j).continuousAt.eventually (gt_mem_nhds ((signs j ne).2 low))).mono
            fun _ neg _ => neg
        · exact ((start j).continuousAt.eventually (lt_mem_nhds (not_le.mp low))).mono
            fun _ lt le => absurd le (not_le.mpr lt)
      filter_upwards [one, two] with p one two _
      exact ⟨one, two⟩
    filter_upwards [eventually_all.mpr each] with ⟨y, u, t⟩ each t_pos off inside
    refine off fun j ne => ?_
    have within := inside j ne
    have := each j ne
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at within t_pos this
    by_contra out
    rcases not_and_or.mp out with low | high
    · have := mul_neg_of_pos_of_neg t_pos (this.2 (not_lt.mp low))
      linarith [not_lt.mp low]
    · have := mul_pos t_pos (this.1 (not_lt.mp high))
      linarith [not_lt.mp high]

/-- **At each place near the plate some direction leads out** of what it leaves, and below its top
one that runs along the port. -/
theorem exists_leadsOut (flat : frame.IsFlat)
    (upright : ∀ x a, MicroSimulator.shift frame.axis a x ∈ S ↔ x ∈ S)
    (same : ∀ y ∈ frame.box ε, y ∈ Ω' ↔ y ∈ Ω) (x_mem : x ∈ frame.closedBox (ε / 2))
    (before : 0 ≤ frame.depth x) : ∃ v, LeadsOut (plate.onward Ω' S) x v ∧
      (frame.depth x < plate.h * plate.g x → v frame.axis = 0) := by
  have ε_pos := margin.pos
  have near : ∀ᶠ y in 𝓝 x, y ∈ plate.onward Ω' S ↔
      y ∈ S ∧ (plate.h * plate.g y < frame.depth y ∨ y ∈ frame.core plate.τ) := by
    filter_upwards [isOpen_box.mem_nhds (closedBox_half_subset ε_pos x_mem),
      continuous_depth.continuousAt.eventually
        (lt_mem_nhds (show -(ε / 2) < frame.depth x by linarith))] with y y_box y_before
    exact mem_onward margin flat same y_box y_before
  obtain ⟨v, along, out, out'⟩ := exists_across (plate := plate) margin x_mem
  rcases lt_trichotomy (frame.depth x) (plate.h * plate.g x) with below | on | above
  · refine ⟨v, (out.inter out').congr ?_, fun _ => along⟩
    filter_upwards [near, (isOpen_lt continuous_depth continuous_height).mem_nhds below]
      with y y_iff y_below
    rw [y_iff]
    exact ⟨fun both => ⟨both.1, .inr both.2⟩, fun both =>
      ⟨both.1, both.2.resolve_left (not_lt.mpr (le_of_lt y_below))⟩⟩
  · -- on the plate the direction also goes down
    let m := ‖v‖ + 1
    let w := MicroSimulator.shift frame.axis (-(frame.side * m)) v
    have square : frame.side * frame.side = 1 := by
      rcases flat.side with side | side <;> simp [side]
    have size : ‖w‖ ≤ ‖v‖ + m := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul]
      have : |frame.side| = 1 := by rcases flat.side with side | side <;> simp [side]
      simp [this, abs_of_nonneg (show 0 ≤ m by positivity)]
    have falls : frame.side * w frame.axis + ‖w‖ / 2 < 0 := by
      have : frame.side * w frame.axis = -m := by
        simp only [w, shift_apply, along, ite_true, zero_add]
        linear_combination (-m) * square
      rw [this]
      simp only [m] at size ⊢
      linarith
    have down : LeadsOut {y | plate.h * plate.g y < frame.depth y} x w := by
      have line : Continuous fun p : ℝ³ × ℝ³ × ℝ =>
          frame.side * p.2.1 frame.axis + ‖p.2.1‖ / 2 := by fun_prop
      filter_upwards [line.continuousAt.eventually (gt_mem_nhds falls)]
        with ⟨y, u, t⟩ falls t_pos off inside
      simp only [not_lt] at off inside t_pos falls
      have rises := plate.gentle y (y + t • u)
      have step : ‖y - (y + t • u)‖ = t * ‖u‖ := by
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg t_pos.le]
      rw [step] at rises
      have change := mul_le_mul_of_nonneg_left (le_abs_self (plate.g y - plate.g (y + t • u)))
        plate.h_pos.le
      have deeper : frame.depth (y + t • u) =
          frame.depth y + t * (frame.side * u frame.axis) := by
        simp only [depth, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [deeper] at inside
      have := mul_neg_of_pos_of_neg t_pos falls
      nlinarith
    have hole : LeadsOut (frame.core plate.τ) x w := out'.shift (fun y a => by
      refine forall₂_congr fun j ne => ?_
      simp [shift_apply, ne]) _
    have either : LeadsOut
        ({y | plate.h * plate.g y < frame.depth y} ∪ frame.core plate.τ) x w := by
      filter_upwards [down, hole] with p one two t_pos off
      exact fun inside => inside.elim (one t_pos fun h => off (.inl h))
        (two t_pos fun h => off (.inr h))
    exact ⟨w, ((out.shift upright _).inter either).congr (near.mono fun _ h => h.symm),
      fun below => absurd below on.not_lt⟩
  · refine ⟨v, out.congr ?_, fun below => absurd below above.not_gt⟩
    filter_upwards [near, (isOpen_lt continuous_height continuous_depth).mem_nhds above]
      with y y_iff y_above
    rw [y_iff]
    exact ⟨fun h => ⟨h, .inl y_above⟩, fun both => both.1⟩

end Plate

end Frame

/-! ### The device that is left -/

namespace Device

variable {σ : Type*} (device : Device σ) {frame : Frame} {ε : ℝ} {S U : Set ℝ³}

open Classical in
/-- **The device with a plate** around the port `p`. -/
def plated (p : σ) (plate : frame.Plate ε) : Device σ where
  Ω := plate.left device.Ω
  port i := (if i = p then frame.rect ∩ frame.closedCore plate.τ else device.port i) ∩
    frontier (plate.left device.Ω)
  n := device.n
  area := device.area
  open_Ω := Frame.Plate.isOpen_left device.open_Ω
  port_subset _ := inter_subset_right

variable {device} {p : σ} {plate : frame.Plate ε} {x : ℝ³}

/-- **A port that fills its frame**, with the other ports farther off. -/
structure Fills (device : Device σ) (p : σ) (frame : Frame) (ε : ℝ) : Prop where
  /-- the port is what the fluid touches of the frame -/
  port_eq : device.port p = frame.rect ∩ closure device.Ω
  /-- the others are not near -/
  others : ∀ i ≠ p, ∀ x ∈ device.port i, x ∉ frame.box ε

/-- A place of the frame lies in its plane. -/
theorem depth_eq_zero (flat : frame.IsFlat) (x_mem : x ∈ frame.rect) : frame.depth x = 0 := by
  have := x_mem frame.axis
  have : x frame.axis = frame.low frame.axis :=
    le_antisymm (this.2.trans_eq flat.flat.symm) this.1
  rw [Frame.depth, this, sub_self, mul_zero]

variable (fills : device.Fills p frame ε) (margin : frame.Margin device.Ω S U ε)
include fills margin

/-- The other ports are what they were. -/
theorem port_plated {i : σ} (ne : i ≠ p) :
    (device.plated p plate).port i = device.port i := by
  refine (inter_eq_left.mpr fun x x_mem => ?_).trans (ite_eq_right ne)
  rw [ite_eq_right ne] at x_mem
  have far : x ∉ frame.closedBox (ε / 2) := fun near =>
    fills.others i ne x x_mem (Frame.closedBox_half_subset margin.pos near)
  exact (mem_frontier_congr_nhds (Frame.Plate.left_far far)).mpr (device.port_subset i x_mem)

omit fills in
/-- The port of the hole is what the fluid touches there. -/
theorem mem_port_plated (flat : frame.IsFlat) (x_mem : x ∈ frame.rect)
    (x_core : x ∈ frame.closedCore plate.τ) (x_closure : x ∈ closure (plate.left device.Ω)) :
    x ∈ (device.plated p plate).port p := by
  refine ⟨by simpa using ⟨x_mem, x_core⟩, ?_⟩
  rw [(Frame.Plate.isOpen_left device.open_Ω).frontier_eq]
  refine ⟨x_closure, fun inside => ?_⟩
  have := ((margin.fluid x (Frame.rect_subset_box margin.pos x_mem)).mp inside.1).1
  exact this.ne' (depth_eq_zero flat x_mem)

/-- **The device with the plate is inside the other.** -/
theorem inside_plated (flat : frame.IsFlat) :
    Inside device (device.plated p plate) plate.solid := by
  have ε_pos := margin.pos
  have τ_lt := plate.τ_lt
  have sub : (device.plated p plate).Ω ⊆ device.Ω := fun x x_mem => x_mem.1
  have port_sub (i : σ) : (device.plated p plate).port i ⊆ device.port i := by
    intro x x_mem
    by_cases same : i = p
    · subst same
      rw [fills.port_eq]
      have := x_mem.1
      simp only [ite_true] at this
      exact ⟨this.1, closure_mono sub (frontier_subset_closure x_mem.2)⟩
    · rwa [port_plated fills margin same] at x_mem
  have near {x : ℝ³} (x_mem : x ∈ closure device.Ω) (x_off : x ∉ plate.solid) :
      ∀ᶠ y in 𝓝 x, y ∈ plate.left device.Ω ↔ y ∈ device.Ω :=
    Frame.Plate.left_beside x_off fun x_box =>
      Frame.Plate.depth_nonneg margin x_mem (Frame.closedBox_half_subset ε_pos x_box)
  refine ⟨Frame.Plate.isClosed_solid, sub, fun x x_mem x_out => ?_, port_sub, fun i x x_mem => ?_,
    rfl, ?_, fun x x_solid x_closure => ?_, rfl⟩
  · by_contra off
    exact x_out ((near (subset_closure x_mem) off).self_of_nhds.mpr x_mem)
  · by_cases same : i = p
    · subst same
      have x_mem' := x_mem
      rw [fills.port_eq] at x_mem
      by_cases x_solid : x ∈ plate.solid
      · exact .inr (.inr x_solid)
      refine .inl (mem_port_plated margin flat x_mem.1 (fun j ne => ?_) ?_)
      · have shallow := depth_eq_zero flat x_mem.1
        by_contra out
        refine x_solid ⟨Frame.box_subset_closedBox (Frame.rect_subset_box (by positivity) x_mem.1),
          fun core => out ⟨(core j ne).1.le, (core j ne).2.le⟩, shallow.ge, ?_⟩
        rw [shallow]
        exact mul_nonneg plate.h_pos.le (plate.share x).1
      · exact (mem_closure_congr_nhds (near x_mem.2 x_solid)).mpr x_mem.2
    · exact .inl (by rwa [port_plated fills margin same])
  · have closed : IsClosed (closure (device.plated p plate).wall ∪ plate.solid) :=
      isClosed_closure.union Frame.Plate.isClosed_solid
    refine closure_minimal (fun x x_mem => ?_) closed
    by_cases x_solid : x ∈ plate.solid
    · exact .inr x_solid
    refine .inl (subset_closure ⟨?_, fun x_port => x_mem.2 ?_⟩)
    · exact (mem_frontier_congr_nhds (near (frontier_subset_closure x_mem.1) x_solid)).mpr x_mem.1
    · exact iUnion_mono port_sub x_port
  · -- the rim of the hole is a limit of its sides
    have x_box := Frame.closedBox_half_subset ε_pos x_solid.1
    have x_on : x ∈ frontier (device.plated p plate).Ω := by
      rw [(device.plated p plate).open_Ω.frontier_eq]
      refine ⟨x_closure, fun inside => ?_⟩
      rcases ((Frame.Plate.mem_left margin x_box).mp inside).2.2 with above | over
      · exact absurd above (not_lt.mpr x_solid.2.2.2)
      · exact x_solid.2.1 over
    by_cases x_port : x ∈ ⋃ i, (device.plated p plate).port i
    swap
    · exact subset_closure ⟨x_on, x_port⟩
    obtain ⟨i, x_port⟩ := mem_iUnion.mp x_port
    by_cases same : i = p
    swap
    · exact absurd x_box (fills.others i same x (port_sub i x_port))
    subst same
    have x_rect := x_port.1
    simp only [ite_true] at x_rect
    obtain ⟨x_rect, x_core⟩ := x_rect
    obtain ⟨j, ne, edge⟩ : ∃ j ≠ frame.axis,
        ¬(frame.low j + plate.τ < x j ∧ x j < frame.high j - plate.τ) := by
      have := x_solid.2.1
      simp only [Frame.core, mem_ofPred_eq, not_forall] at this
      obtain ⟨j, ne, out⟩ := this
      exact ⟨j, ne, out⟩
    refine Metric.mem_closure_iff.mpr fun δ δ_pos => ?_
    have around : ∀ᶠ y in 𝓝 x, y ∈ frame.box (ε / 4) ∧ frame.depth y < plate.h :=
      Filter.Eventually.and
        (Frame.isOpen_box.mem_nhds (Frame.rect_subset_box (by positivity) x_rect))
        (Frame.continuous_depth.continuousAt.eventually
          (gt_mem_nhds ((depth_eq_zero flat x_rect).trans_lt plate.h_pos)))
    obtain ⟨r, r_pos, ball⟩ := Metric.eventually_nhds_iff_ball.mp around
    let r' := min r δ
    have r'_pos : 0 < r' := lt_min r_pos δ_pos
    have ball {y : ℝ³} (y_mem : y ∈ Metric.ball x r') := ball y
      (Metric.ball_subset_ball (min_le_left _ _) y_mem)
    have low {y : ℝ³} (y_mem : y ∈ Metric.ball x r') (inside : y ∈ plate.left device.Ω) :
        y ∈ frame.core plate.τ := by
      obtain ⟨y_box, shallow⟩ := ball y_mem
      refine ((Frame.Plate.mem_left margin (Frame.box_subset (by linarith) y_box)).mp
        inside).2.2.resolve_left ?_
      rw [(plate.one y (Frame.box_subset_closedBox y_box)).self_of_nhds, mul_one]
      exact not_lt.mpr shallow.le
    obtain ⟨z, z_mem, z_near⟩ := Metric.mem_closure_iff.mp x_closure (r' / 2) (by positivity)
    have z_ball : z ∈ Metric.ball x r' := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    let w := shift j (x j - z j) z
    have w_ball : w ∈ Metric.ball x r' := by
      have moved : dist w z ≤ dist x z := by
        have : dist w z = |x j - z j| := by simp [w, shift, dist_eq_norm, norm_smul]
        rw [this, dist_eq_norm, ← PiLp.sub_apply, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (x - z) j
      have := dist_triangle w z x
      rw [dist_comm z x] at this
      rw [Metric.mem_ball]
      linarith
    have w_off : w ∉ plate.left device.Ω := fun inside => edge <| by
      simpa [w, shift_apply] using low w_ball inside j ne
    obtain ⟨y, y_segment, y_on⟩ :=
      exists_mem_frontier (Frame.Plate.isOpen_left device.open_Ω) z_mem w_off
    have y_ball : y ∈ Metric.ball x r' :=
      (convex_ball x r').segment_subset z_ball w_ball y_segment
    refine ⟨y, ⟨y_on, fun y_port => ?_⟩, ?_⟩
    · obtain ⟨k, y_port⟩ := mem_iUnion.mp y_port
      have y_box := Frame.box_subset (ε := ε) (by linarith) (ball y_ball).1
      by_cases here : k = i
      · subst here
        have y_rect := y_port.1
        simp only [ite_true] at y_rect
        have shallow := depth_eq_zero flat y_rect.1
        have level : y frame.axis = z frame.axis := by
          obtain ⟨a, b, -, -, sum, rfl⟩ := y_segment
          have : w frame.axis = z frame.axis := by simp [w, shift_apply, Ne.symm ne]
          change a * z frame.axis + b * w frame.axis = _
          rw [this, ← add_mul, sum, one_mul]
        have deep := ((Frame.Plate.mem_left margin
          (Frame.box_subset (by linarith) (ball z_ball).1)).mp z_mem).1
        rw [Frame.depth, ← level] at deep
        exact deep.ne' shallow
      · exact fills.others k here y (port_sub k y_port) y_box
    · rw [dist_comm]
      exact (Metric.mem_ball.mp y_ball).trans_le (min_le_right _ _)

end Device

end MicroSimulator

module

public import MicroSimulator.Coupling.Corners.LatticeSides /- coordinate_shift, step_sideOf -/

/-!
# A grid of stairs

A device whose fluid lies in a box, with its ports in the sides of the box, has fine grids that are
laid over it, whatever walls stand in the fluid. The box is cut into equal sites, and a site is
fluid if it lies in the device whole, `FluidGrid.stairs`. A face between two fluid sites is open,
and so is one on the side of the box that lies whole in a port.

Everything that `IsLaidOver` asks follows from one fact. A line from a place in the fluid to one
outside of it crosses the boundary of the device, and does so in the box, where there is no port. So
it crosses a wall. A site that is not fluid holds a place outside of the device, and so there is a
wall near every fluid site beside it. No wall has to lie along the sides of the sites, and a round
one is followed by stairs.
-/

@[expose] public section

open Set
open MicroSimulator.Lattice (Direction shift)

/-- The unit interval. -/
local notation "I" => unitInterval

namespace MicroSimulator

variable {σ : Type*}

/-- **A device in a box**: its fluid lies in the box, and each port in the two sides of the box
across an axis `axis`. -/
structure Device.IsBoxed (device : Device σ) (low high : Fin 3 → ℝ) (axis : σ → Fin 3) : Prop where
  /-- the box is not flat -/
  ordered : ∀ a, low a < high a
  /-- the fluid lies in it -/
  inside : device.Ω ⊆ boxRegion low high
  /-- the ports lie in its sides -/
  flat : ∀ i, ∀ x ∈ device.port i, x (axis i) = low (axis i) ∨ x (axis i) = high (axis i)

variable {device : Device σ} {low high : Fin 3 → ℝ} {axis : σ → Fin 3}

/-- A box is convex. -/
theorem convex_boxRegion : Convex ℝ (boxRegion low high) := by
  rw [boxRegion_eq_preimage]
  exact (convex_pi fun _ _ => convex_Ioo _ _).affine_preimage toCoordinates.toLinearMap.toAffineMap

/-- **Between a place in the fluid and one in the box outside of it there is a wall.** -/
theorem Device.IsBoxed.exists_wall_between (boxed : device.IsBoxed low high axis) {x y : ℝ³}
    (x_mem : x ∈ device.Ω) (y_mem : y ∈ boxRegion low high) (y_out : y ∉ device.Ω) :
    ∃ w ∈ segment ℝ x y, w ∈ device.wall := by
  obtain ⟨w, w_mem, on⟩ : ∃ w ∈ segment ℝ x y, w ∈ frontier device.Ω := by
    by_contra! none
    have y_far : y ∉ closure device.Ω := fun near =>
      none y (right_mem_segment ℝ x y) (device.open_Ω.frontier_eq ▸ ⟨near, y_out⟩)
    obtain ⟨w, -, inside, outside⟩ := (convex_segment x y).isPreconnected device.Ω
      (closure device.Ω)ᶜ device.open_Ω isClosed_closure.isOpen_compl (fun w w_mem => by
        by_cases inside : w ∈ device.Ω
        · exact .inl inside
        · exact .inr fun near =>
            none w w_mem (device.open_Ω.frontier_eq ▸ ⟨near, inside⟩))
      ⟨x, left_mem_segment ℝ x y, x_mem⟩ ⟨y, right_mem_segment ℝ x y, y_far⟩
    exact outside (subset_closure inside)
  have w_box := convex_boxRegion.segment_subset (boxed.inside x_mem) y_mem w_mem
  refine ⟨w, w_mem, on, fun opens => ?_⟩
  obtain ⟨i, w_port⟩ := mem_iUnion.mp opens
  obtain ⟨above, below⟩ := w_box (axis i)
  exact (boxed.flat i w w_port).elim above.ne' below.ne

/-- **What is connected and in finitely many ports is in one of them**, if the ports are apart. -/
theorem Device.exists_port_of_subset (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsClosed (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {S : Set ℝ³}
    (connected : IsConnected S) (covered : S ⊆ ⋃ i, device.port i) : ∃ i, S ⊆ device.port i := by
  obtain ⟨x, x_mem⟩ := connected.nonempty
  obtain ⟨i, x_port⟩ := mem_iUnion.mp (covered x_mem)
  let others : Set ℝ³ := ⋃ k ∈ {k | (device.port k).Nonempty} \ {i}, device.port k
  have others_closed : IsClosed others := (few.subset sdiff_subset).isClosed_biUnion fun k _ =>
    closed k
  have off : Disjoint (device.port i) others := disjoint_iUnion₂_right.mpr fun k k_mem =>
    apart i k (Ne.symm k_mem.2)
  have both : S ⊆ device.port i ∪ others := fun y y_mem => by
    obtain ⟨k, y_port⟩ := mem_iUnion.mp (covered y_mem)
    by_cases same : k = i
    · exact .inl (same ▸ y_port)
    · exact .inr (mem_iUnion₂.mpr ⟨k, ⟨⟨y, y_port⟩, same⟩, y_port⟩)
  refine ⟨i, (isPreconnected_iff_subset_of_disjoint_closed.mp connected.isPreconnected _ _
    (closed i) others_closed both (by rw [off.inter_eq, inter_empty])).resolve_right fun sub => ?_⟩
  exact disjoint_left.mp off x_port (sub x_mem)

namespace FluidGrid

/-! ### Sites and faces beside each other -/

section Sides

variable {g : FluidGrid ℝ} {o : ℝ³}

/-- Two sites whose coordinates differ by at most one are near each other. -/
theorem dist_le_of_beside (h_pos : ∀ a, 0 < g.h a) {t t' : g.shape.Sites} {x y : ℝ³}
    (beside : ∀ a, |(Lattice.coordinate t a : ℤ) - Lattice.coordinate t' a| ≤ 1)
    (x_mem : x ∈ closure (g.tile o t)) (y_mem : y ∈ closure (g.tile o t')) :
    dist x y ≤ 2 * ∑ a, g.h a := by
  have ordered (t : g.shape.Sites) (a : Fin 3) : o a + Lattice.coordinate t a * g.h a <
      o a + (Lattice.coordinate t a + 1) * g.h a := by linarith [h_pos a]
  rw [tile, closure_boxRegion (ordered _)] at x_mem y_mem
  have each (a : Fin 3) : |x a - y a| ≤ 2 * g.h a := by
    have near : |(Lattice.coordinate t a : ℝ) - Lattice.coordinate t' a| ≤ 1 := by
      exact_mod_cast beside a
    obtain ⟨below, above⟩ := abs_le.mp near
    have x_low : o a + Lattice.coordinate t a * g.h a ≤ x a := x_mem.1 a
    have x_high : x a ≤ o a + (Lattice.coordinate t a + 1) * g.h a := x_mem.2 a
    have y_low : o a + Lattice.coordinate t' a * g.h a ≤ y a := y_mem.1 a
    have y_high : y a ≤ o a + (Lattice.coordinate t' a + 1) * g.h a := y_mem.2 a
    have one := mul_le_mul_of_nonneg_right below (h_pos a).le
    have two := mul_le_mul_of_nonneg_right above (h_pos a).le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [dist_eq_norm, Finset.mul_sum]
  refine (EuclideanSpace.norm_eq _).trans_le ((Real.sqrt_le_sqrt
    (Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => norm_nonneg _)).trans ?_)
  rw [Real.sqrt_sq (Finset.sum_nonneg fun a _ => norm_nonneg _)]
  exact Finset.sum_le_sum fun a _ => each a

/-- **The face beside a face** across its axis is on the same side of the next site. -/
theorem step_sideOf_across (t : g.shape.Sites) {e d : Direction} (across : d.1 ≠ e.1) :
    Shape.step (g.sideOf t e) d = (shift t d.1 d.2).map (g.sideOf · e) := by
  cases next : shift t d.1 d.2 with
  | none =>
    refine Option.map_eq_none_iff.mpr (Option.eq_none_iff_forall_ne_some.mpr fun y some => ?_)
    obtain ⟨⟨a0, a0_lt⟩, ⟨a1, a1_lt⟩, ⟨a2, a2_lt⟩⟩ := t
    obtain ⟨⟨k0, k0_lt⟩, ⟨k1, k1_lt⟩, ⟨k2, k2_lt⟩⟩ := y
    obtain ⟨b, up⟩ := d
    obtain ⟨c, up'⟩ := e
    fin_cases b <;> fin_cases c <;> first
      | exact absurd rfl across
      | cases up <;> cases up' <;>
          simp only [shift, Option.map_eq_some_iff, finShift_eq_some, Prod.mk.injEq] at some <;>
          obtain ⟨⟨k, k_lt⟩, moved, -⟩ := some <;>
          simp [shift, finShift, sideOf, Shape.upperFace, Shape.lowerFace, Shape.faceDim,
            Shape.dim] at next moved k_lt <;> omega
  | some t' =>
    obtain ⟨⟨a0, a0_lt⟩, ⟨a1, a1_lt⟩, ⟨a2, a2_lt⟩⟩ := t
    obtain ⟨⟨b0, b0_lt⟩, ⟨b1, b1_lt⟩, ⟨b2, b2_lt⟩⟩ := t'
    obtain ⟨b, up⟩ := d
    obtain ⟨c, up'⟩ := e
    refine Option.map_eq_some_iff.mpr ⟨_, ?_, rfl⟩
    fin_cases b <;> fin_cases c <;> first
      | exact absurd rfl across
      | cases up <;> cases up' <;>
          simp only [shift, Option.map_eq_some_iff, finShift_eq_some, Prod.mk.injEq] at next <;>
          obtain ⟨⟨k, k_lt⟩, moved, same⟩ := next <;>
          simp only [↓reduceIte, Bool.false_eq_true, Fin.mk.injEq] at moved same <;>
          obtain ⟨rfl, rfl, rfl⟩ := same <;>
          refine Option.map_eq_some_iff.mpr ⟨_, finShift_eq_some.mpr ?_, rfl⟩ <;>
          simpa [sideOf, Shape.upperFace, Shape.lowerFace] using moved

/-- From one side of a site a step leads to the other. -/
theorem step_sideOf_through (t : g.shape.Sites) (d : Direction) :
    Shape.step (g.sideOf t (d.1, !d.2)) d = some (g.sideOf t d) := by
  have upward (b : Fin 3) : Shape.step (g.sideOf t (b, false)) (b, true) =
      some (g.sideOf t (b, true)) := by
    obtain ⟨⟨a0, a0_lt⟩, ⟨a1, a1_lt⟩, ⟨a2, a2_lt⟩⟩ := t
    refine Option.map_eq_some_iff.mpr ⟨_, ?_, rfl⟩
    fin_cases b <;> refine Option.map_eq_some_iff.mpr ⟨_, ?_, rfl⟩ <;>
      exact finShift_eq_some.mpr ((ite_eq_left rfl).mpr rfl)
  obtain ⟨b, _ | _⟩ := d
  · exact Shape.step_symm.mpr (upward b)
  · exact upward b

/-- **Between a face and the next along its axis there is one site.** -/
theorem exists_between {x y : g.shape.Face} {d : Direction} (same : d.1 = x.1)
    (next : Shape.step x d = some y) :
    ∃ t, g.sideOf t (d.1, !d.2) = x ∧ g.sideOf t d = y := by
  suffices ∃ t, g.sideOf t (d.1, !d.2) = x by
    obtain ⟨t, rfl⟩ := this
    exact ⟨t, rfl, Option.some.inj ((step_sideOf_through t d).symm.trans next)⟩
  obtain ⟨c, k⟩ := x
  obtain ⟨b, up⟩ := d
  obtain rfl : b = c := same
  obtain ⟨m, moved, -⟩ := Option.map_eq_some_iff.mp next
  obtain ⟨⟨k0, k0_lt⟩, ⟨k1, k1_lt⟩, ⟨k2, k2_lt⟩⟩ := k
  obtain ⟨⟨m0, m0_lt⟩, ⟨m1, m1_lt⟩, ⟨m2, m2_lt⟩⟩ := m
  have moves (j : Fin 3) := coordinate_shift moved j
  have zero := moves 0
  have one := moves 1
  have two := moves 2
  simp only [Lattice.coordinate] at zero one two
  cases up
  · have bounds : m0 < g.shape.nx ∧ m1 < g.shape.ny ∧ m2 < g.shape.nz := by
      fin_cases b <;> simp [Shape.faceDim, Shape.dim] at zero one two k0_lt k1_lt k2_lt <;> omega
    refine ⟨(⟨m0, bounds.1⟩, ⟨m1, bounds.2.1⟩, ⟨m2, bounds.2.2⟩), ?_⟩
    fin_cases b <;> simp [sideOf, Shape.upperFace] at zero one two ⊢ <;> omega
  · have bounds : k0 < g.shape.nx ∧ k1 < g.shape.ny ∧ k2 < g.shape.nz := by
      fin_cases b <;> simp [Shape.faceDim, Shape.dim] at zero one two m0_lt m1_lt m2_lt <;> omega
    exact ⟨(⟨k0, bounds.1⟩, ⟨k1, bounds.2.1⟩, ⟨k2, bounds.2.2⟩), rfl⟩

/-- A site is fluid if a face on its side is clear. -/
theorem fluid_of_isClear_side {t : g.shape.Sites} {d : Direction}
    (clear : g.isClear (g.sideOf t d)) : g.fluid t := by
  obtain ⟨a, up⟩ := d
  cases up <;> simp only [isClear, sideOf, ↓reduceIte,
    Bool.false_eq_true, Shape.upperSite_lowerFace, Shape.lowerSite_upperFace, Option.all_some,
    Bool.and_eq_true] at clear
  exacts [clear.2, clear.1]

/-- At the edge of the lattice the coordinate is the first or the last. -/
theorem coordinate_of_last {t : g.shape.Sites} {d : Direction} (last : shift t d.1 d.2 = none) :
    if d.2 then Lattice.coordinate t d.1 + 1 = g.shape.dim d.1 else
      Lattice.coordinate t d.1 = 0 := by
  obtain ⟨⟨a0, a0_lt⟩, ⟨a1, a1_lt⟩, ⟨a2, a2_lt⟩⟩ := t
  obtain ⟨b, up⟩ := d
  fin_cases b <;> cases up <;> simp [shift, finShift, Lattice.coordinate, Shape.dim] at last ⊢ <;>
    omega

/-- **A place on the side of a site**, by the coordinates in the site. -/
theorem onFace_sideOf (t : g.shape.Sites) (d : Direction) (θ : Fin 3 → I) :
    g.onFace o (g.sideOf t d) θ = placeIn g.h o (Lattice.coordinate t)
      (Function.update θ d.1 (if d.2 then 1 else 0)) := by
  obtain ⟨a, _ | _⟩ := d
  · rfl
  · simp only [sideOf, ↓reduceIte, onFace_upperFace]

end Sides

/-! ### The grid -/

open Classical in
variable (device low high) in
/-- **The grid of stairs** with `n` sites along each axis of a box. A site is fluid if it lies in
the device whole. A face between two fluid sites is open, and so is one on a side of the box that
lies whole in a port. -/
noncomputable def stairs (n : ℕ) : FluidGrid ℝ :=
  let h (a : Fin 3) : ℝ := (high a - low a) / n
  let bare : FluidGrid ℝ := ⟨⟨n, n, n⟩, h, fun _ => true, fun _ => true⟩
  .around ⟨n, n, n⟩ h (fun t => decide ¬bare.tile (WithLp.toLp 2 low) t ⊆ device.Ω)
    fun x => decide (∃ i, ∀ θ, bare.onFace (WithLp.toLp 2 low) x θ ∈ device.port i)

namespace Stairs

variable {n : ℕ}

/-- The lower corner of the box. -/
local notation "corner" => (WithLp.toLp 2 low : ℝ³)

/-- The grid of stairs in the box. -/
local notation "grid" => stairs device low high n

/-- It has `n` sites along each axis. -/
theorem dim_eq (a : Fin 3) : (grid).shape.dim a = n := by
  fin_cases a <;> rfl

/-- **A site is fluid if it lies in the device whole.** -/
theorem fluid_iff {t : (grid).shape.Sites} :
    (grid).fluid t ↔ (grid).tile corner t ⊆ device.Ω := by
  classical
  change (!decide ¬_) = true ↔ _
  simp only [decide_not, Bool.not_not, decide_eq_true_eq]
  exact Iff.rfl

open Classical in
/-- Which faces are open, by the sites beside them. -/
private theorem carries_eq (x : (grid).shape.Face) : (grid).carries x =
    match (grid).shape.lowerSite x.1 x.2, (grid).shape.upperSite x.1 x.2 with
    | some below, some above => (grid).fluid below && (grid).fluid above
    | some t, none | none, some t =>
      decide (∃ i, ∀ θ, (grid).onFace corner x θ ∈ device.port i) && (grid).fluid t
    | none, none => false := by
  unfold stairs around
  dsimp only
  split <;> simp_all <;> rfl

/-- **The side between two sites is open** if both are fluid. -/
theorem carries_between {t t' : (grid).shape.Sites} {d : Direction}
    (step : shift t d.1 d.2 = some t') :
    (grid).carries ((grid).sideOf t d) = ((grid).fluid t && (grid).fluid t') := by
  have other := sideOf_shift step
  rw [carries_eq]
  obtain ⟨a, up⟩ := d
  cases up
  · have below : (grid).shape.lowerSite a ((grid).shape.lowerFace a t) = some t' :=
      (Shape.lowerSite_eq_some _).mpr (by simpa [sideOf] using other.symm)
    simp only [sideOf, Bool.false_eq_true, ↓reduceIte, below, Shape.upperSite_lowerFace]
    exact Bool.and_comm _ _
  · have above : (grid).shape.upperSite a ((grid).shape.upperFace a t) = some t' :=
      (Shape.upperSite_eq_some _).mpr (by simpa [sideOf] using other.symm)
    simp only [sideOf, ↓reduceIte, above, Shape.lowerSite_upperFace]

/-- **A side on the edge is open** if its site is fluid and it lies in a port. -/
theorem carries_last {t : (grid).shape.Sites} {d : Direction}
    (last : shift t d.1 d.2 = none) : (grid).carries ((grid).sideOf t d) ↔ (grid).fluid t ∧
      ∃ i, ∀ θ, (grid).onFace corner ((grid).sideOf t d) θ ∈ device.port i := by
  classical
  have none := side_eq_none (step_sideOf last)
  rw [carries_eq]
  obtain ⟨a, up⟩ := d
  cases up
  · replace none : (grid).shape.lowerSite a ((grid).shape.lowerFace a t) = .none := none
    simp only [sideOf, Bool.false_eq_true, ↓reduceIte, none, Shape.upperSite_lowerFace,
      Bool.and_eq_true, decide_eq_true_eq]
    exact and_comm
  · replace none : (grid).shape.upperSite a ((grid).shape.upperFace a t) = .none := none
    simp only [sideOf, ↓reduceIte, none, Shape.lowerSite_upperFace, Bool.and_eq_true,
      decide_eq_true_eq]
    exact and_comm

/-- What carries flow is clear of solids. -/
theorem isClear_of_carries {x : (grid).shape.Face} (carries : (grid).carries x) :
    (grid).isClear x := by
  classical
  rw [carries_eq] at carries
  unfold isClear
  cases below : (grid).shape.lowerSite x.1 x.2 <;>
    cases above : (grid).shape.upperSite x.1 x.2 <;> rw [below, above] at carries <;> simp_all

section Boxed

variable (boxed : device.IsBoxed low high axis) (n_pos : 0 < n)
include boxed n_pos

/-- Every spacing is positive. -/
theorem h_pos (a : Fin 3) : 0 < (grid).h a :=
  div_pos (sub_pos.mpr (boxed.ordered a)) (Nat.cast_pos.mpr n_pos)

omit boxed in
/-- The sites of a line fill it. -/
theorem n_mul_h (a : Fin 3) : (n : ℝ) * (grid).h a = high a - low a :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr n_pos.ne')

/-- Every site lies in the box. -/
theorem tile_subset (t : (grid).shape.Sites) :
    (grid).tile corner t ⊆ boxRegion low high := by
  intro x x_mem a
  obtain ⟨above, below⟩ := x_mem a
  have h_pos := h_pos boxed n_pos a
  have last : (Lattice.coordinate t a : ℝ) + 1 ≤ n := by
    have : Lattice.coordinate t a < n := by
      obtain ⟨t0, t1, t2⟩ := t
      fin_cases a
      exacts [t0.isLt, t1.isLt, t2.isLt]
    exact_mod_cast this
  have whole := n_mul_h (device := device) (low := low) (high := high) n_pos a
  have := mul_le_mul_of_nonneg_right last h_pos.le
  change low a + _ < x a at above
  change x a < low a + _ at below
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) above, by linarith⟩

/-- **Every place of the box is in a site** or on its sides. -/
theorem exists_mem_closure_tile {x : ℝ³} (x_mem : x ∈ boxRegion low high) :
    ∃ t, x ∈ closure ((grid).tile corner t) := by
  have each (a : Fin 3) : ∃ k : Fin n, (k : ℝ) * (grid).h a ≤ x a - low a ∧
      x a - low a ≤ (k + 1) * (grid).h a := by
    have h_pos := h_pos boxed n_pos a
    have inside : 0 ≤ (x a - low a) / (grid).h a :=
      div_nonneg (sub_nonneg.mpr (x_mem a).1.le) h_pos.le
    have below := Nat.floor_le inside
    have above := Nat.lt_floor_add_one ((x a - low a) / (grid).h a)
    rw [le_div_iff₀ h_pos] at below
    rw [div_lt_iff₀ h_pos] at above
    refine ⟨⟨⌊(x a - low a) / (grid).h a⌋₊, ?_⟩, below, above.le⟩
    rw [Nat.floor_lt inside, div_lt_iff₀ h_pos, n_mul_h n_pos]
    linarith [(x_mem a).2]
  choose k below above using each
  refine ⟨(k 0, k 1, k 2), ?_⟩
  have same (a : Fin 3) : Lattice.coordinate (k 0, k 1, k 2) a = k a := by
    fin_cases a <;> rfl
  have ordered (a : Fin 3) := h_pos boxed n_pos a
  rw [tile, closure_boxRegion fun a => by linarith [ordered a]]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · change low a + (Lattice.coordinate (k 0, k 1, k 2) a : ℝ) * (grid).h a ≤ x a
    rw [same]
    linarith [below a]
  · change x a ≤ low a + ((Lattice.coordinate (k 0, k 1, k 2) a : ℝ) + 1) * (grid).h a
    rw [same]
    linarith [above a]

/-- **There is a wall near a fluid place beside a site that is not fluid.** -/
theorem isNearWall_of_solid {t : (grid).shape.Sites} (solid : ¬(grid).fluid t) {x z : ℝ³}
    (x_mem : x ∈ device.Ω) (near : dist z x ≤ 2 * ∑ a, (grid).h a)
    (beside : ∀ y ∈ (grid).tile corner t, dist z y ≤ 2 * ∑ a, (grid).h a) :
    (grid).IsNearWall device z := by
  rw [fluid_iff, not_subset] at solid
  obtain ⟨y, y_mem, y_out⟩ := solid
  obtain ⟨w, w_mem, wall⟩ := boxed.exists_wall_between x_mem
    (tile_subset boxed n_pos t y_mem) y_out
  refine ⟨w, subset_closure wall, ?_⟩
  have ball := (convex_closedBall z (2 * ∑ a, (grid).h a)).segment_subset
    (Metric.mem_closedBall'.mpr near) (Metric.mem_closedBall'.mpr (beside y y_mem)) w_mem
  exact Metric.mem_closedBall'.mp ball

omit boxed in
/-- A place on the edge of the lattice is on a side of the box. -/
theorem onFace_last {t : (grid).shape.Sites} {d : Direction} (last : shift t d.1 d.2 = none)
    (θ : Fin 3 → I) : (grid).onFace corner ((grid).sideOf t d) θ d.1 =
      if d.2 then high d.1 else low d.1 := by
  have at_edge := coordinate_of_last last
  rw [onFace_sideOf]
  change low d.1 + (Lattice.coordinate t d.1 + (Function.update θ d.1 _ d.1 : ℝ)) *
    (grid).h d.1 = _
  rw [Function.update_self]
  obtain ⟨a, _ | _⟩ := d
  · simp only [Bool.false_eq_true, ↓reduceIte] at at_edge ⊢
    simp [at_edge]
  · simp only [↓reduceIte] at at_edge ⊢
    have whole := n_mul_h (device := device) (low := low) (high := high) n_pos a
    have : (Lattice.coordinate t a : ℝ) + 1 = n := by
      rw [dim_eq] at at_edge
      exact_mod_cast at_edge
    change low a + ((Lattice.coordinate t a : ℝ) + 1) * (grid).h a = _
    rw [this, whole]
    ring

variable (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsClosed (device.port i))
  (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))

include few closed apart in
/-- **There is a wall near a side on the edge that no port holds whole.** -/
theorem isNearWall_of_last {t : (grid).shape.Sites} {d : Direction} (fluid : (grid).fluid t)
    (last : shift t d.1 d.2 = none)
    (open_none : ¬∃ i, ∀ θ, (grid).onFace corner ((grid).sideOf t d) θ ∈ device.port i) {z : ℝ³}
    (beside : ∀ y ∈ closure ((grid).tile corner t), dist z y ≤ 2 * ∑ a, (grid).h a) :
    (grid).IsNearWall device z := by
  have h_pos := h_pos boxed n_pos
  by_contra far
  refine open_none ?_
  have connected : IsConnected (range ((grid).onFace corner ((grid).sideOf t d))) :=
    isConnected_range (by
      unfold onFace
      exact (continuous_placeIn _ _ _).comp (continuous_id.update _ continuous_const))
  obtain ⟨i, sub⟩ := Device.exists_port_of_subset few closed apart connected (by
    rintro _ ⟨θ, rfl⟩
    have y_mem := onFace_sideOf_mem (o := corner) h_pos t d θ
    by_contra shut
    refine far ⟨_, subset_closure ⟨?_, shut⟩, beside _ y_mem⟩
    rw [device.open_Ω.frontier_eq]
    refine ⟨closure_mono (fluid_iff.mp fluid) y_mem, fun inside => ?_⟩
    have within := boxed.inside inside d.1
    rw [onFace_last n_pos last] at within
    split_ifs at within
    exacts [within.2.false, within.1.false])
  exact ⟨i, fun θ => sub ⟨θ, rfl⟩⟩

/-- **A face in a port lies across the axis of the port.** -/
theorem axis_eq {x : (grid).shape.Face} {i : σ}
    (inside : ∀ θ, (grid).onFace corner x θ ∈ device.port i) : axis i = x.1 := by
  by_contra other
  have h_pos := h_pos boxed n_pos (axis i)
  have value (s : I) : (grid).onFace corner x (fun _ => s) (axis i) =
      low (axis i) + (Lattice.coordinate x.2 (axis i) + (s : ℝ)) * (grid).h (axis i) := by
    change low (axis i) + (Lattice.coordinate x.2 (axis i) +
      (Function.update (fun _ => s) x.1 0 (axis i) : ℝ)) * _ = _
    rw [Function.update_of_ne other]
  have first := boxed.flat i _ (inside fun _ => 0)
  have half := boxed.flat i _ (inside fun _ => ⟨1 / 2, by norm_num, by norm_num⟩)
  have one := boxed.flat i _ (inside fun _ => 1)
  rw [value] at first half one
  simp only [Icc.coe_zero, Icc.coe_one] at first half one
  rcases first with first | first <;> rcases half with half | half <;>
    rcases one with one | one <;> nlinarith

include few closed apart

/-- **The grid of stairs is laid over the device.** -/
theorem isLaidOver (many : 1 < n) : (grid).IsLaidOver corner device axis 0 0 := by
  have h_pos := h_pos boxed n_pos
  have H_nonneg : 0 ≤ ∑ a, (grid).h a := Finset.sum_nonneg fun a _ => (h_pos a).le
  have deep (a : Fin 3) : 1 < (grid).shape.dim a := (dim_eq a).symm ▸ many
  have center (t : (grid).shape.Sites) : ((grid).tile corner t).Nonempty :=
    closure_nonempty_iff.mp ⟨_, placeIn_mem_closure_tile h_pos t 0⟩
  -- two sites are beside each other if steps along different axes lead from one to the other
  have none_apart (t : (grid).shape.Sites) (a : Fin 3) :
      |(Lattice.coordinate t a : ℤ) - Lattice.coordinate t a| ≤ 1 := by simp
  have one_apart {t t' : (grid).shape.Sites} {d : Direction} (step : shift t d.1 d.2 = some t')
      (a : Fin 3) : |(Lattice.coordinate t a : ℤ) - Lattice.coordinate t' a| ≤ 1 := by
    rw [coordinate_shift step a]
    split_ifs <;> simp
  -- a closed side of a fluid site has a wall near every place of the sites beside it
  have near {s t : (grid).shape.Sites} {d : Direction}
      (beside : ∀ a, |(Lattice.coordinate s a : ℤ) - Lattice.coordinate t a| ≤ 1)
      (beyond : ∀ t', shift t d.1 d.2 = some t' →
        ∀ a, |(Lattice.coordinate s a : ℤ) - Lattice.coordinate t' a| ≤ 1)
      (fluid : (grid).fluid t) (shut : ¬(grid).carries ((grid).sideOf t d)) {z : ℝ³}
      (z_mem : z ∈ closure ((grid).tile corner s)) : (grid).IsNearWall device z := by
    cases step : shift t d.1 d.2 with
    | some t' =>
      rw [carries_between step, fluid, Bool.true_and] at shut
      obtain ⟨x, x_mem⟩ := center t
      exact isNearWall_of_solid boxed n_pos shut (fluid_iff.mp fluid x_mem)
        (dist_le_of_beside h_pos beside z_mem (subset_closure x_mem)) fun y y_mem =>
          dist_le_of_beside h_pos (beyond t' step) z_mem (subset_closure y_mem)
    | none =>
      exact isNearWall_of_last boxed n_pos few closed apart fluid step
        (fun some => shut ((carries_last step).mpr ⟨fluid, some⟩)) fun y y_mem =>
          dist_le_of_beside h_pos beside z_mem y_mem
  refine
    { clear := fun x => isClear_of_carries
      inside := fun t => fluid_iff.mp
      covers := fun x x_mem => ?_
      closed := fun t d fluid shut θ => near (none_apart t) (fun t' step => one_apart step) fluid
        (d := d) (by simp [shut]) (onFace_sideOf_mem h_pos t d θ)
      port := fun x up carries edge => ?_
      deep := deep
      beside := fun x d y carries step shut θ => ?_
      rim := fun x d carries last across => ?_
      along := fun x i _ inside => axis_eq boxed n_pos inside }
  · obtain ⟨t, x_near⟩ := exists_mem_closure_tile boxed n_pos (boxed.inside x_mem)
    by_cases fluid : (grid).fluid t
    · exact .inl ⟨t, fluid, x_near⟩
    · exact .inr (isNearWall_of_solid boxed n_pos fluid x_mem
        (by rw [dist_self]; positivity) fun y y_mem =>
          dist_le_of_beside h_pos (none_apart t) x_near (subset_closure y_mem))
  · obtain ⟨t, d, fluid, rfl⟩ := exists_side (fun a => one_pos.trans (deep a))
      (isClear_of_carries carries)
    have last : shift t d.1 d.2 = none := by
      refine Option.eq_none_iff_forall_ne_some.mpr fun t' step => ?_
      have other := sideOf_shift step
      obtain ⟨a, _ | _⟩ := d <;> cases up
      · exact Option.some_ne_none _ (((Shape.lowerSite_eq_some _).mpr
          (by simpa [sideOf] using other.symm)).symm.trans edge)
      · exact Option.some_ne_none _ (((grid).shape.upperSite_lowerFace a t).symm.trans edge)
      · exact Option.some_ne_none _ (((grid).shape.lowerSite_upperFace a t).symm.trans edge)
      · exact Option.some_ne_none _ (((Shape.upperSite_eq_some _).mpr
          (by simpa [sideOf] using other.symm)).symm.trans edge)
    obtain ⟨-, i, inside⟩ := (carries_last last).mp carries
    exact ⟨i, rfl, inside⟩
  · obtain ⟨t, e, fluid, rfl⟩ := exists_side (fun a => one_pos.trans (deep a))
      (isClear_of_carries carries)
    by_cases across : d.1 = e.1
    · obtain ⟨s, first, second⟩ := exists_between across step
      have s_fluid : (grid).fluid s :=
        fluid_of_isClear_side (first ▸ isClear_of_carries carries)
      rw [← first]
      exact near (none_apart s) (fun t' step => one_apart step) s_fluid
        (d := d) (by simp [second, shut]) (onFace_sideOf_mem h_pos s _ θ)
    · rw [step_sideOf_across t across] at step
      obtain ⟨t', moved, rfl⟩ := Option.map_eq_some_iff.mp step
      have z_mem := onFace_sideOf_mem (o := corner) h_pos t e θ
      by_cases wet : (grid).fluid t'
      · refine near (one_apart moved) (fun t'' moved' a => ?_) wet (d := e) (by simp [shut])
          z_mem
        rw [coordinate_shift moved' a, coordinate_shift moved a]
        by_cases first : a = d.1
        · simp only [first, across, ↓reduceIte]
          split_ifs <;> simp
        · simp only [first, ↓reduceIte]
          split_ifs <;> simp
      · refine near (none_apart t) (fun t' step => one_apart step) fluid (d := d) ?_ z_mem
        simp [carries_between moved, wet]
  · obtain ⟨t, e, fluid, rfl⟩ := exists_side (fun a => one_pos.trans (deep a))
      (isClear_of_carries carries)
    rw [step_sideOf_across t across, Option.map_eq_none_iff] at last
    by_cases opens : (grid).carries ((grid).sideOf t d)
    · obtain ⟨-, i, inside⟩ := (carries_last last).mp opens
      refine .inr ⟨i, axis_eq boxed n_pos inside, fun θ => ?_⟩
      have := inside (Function.update θ e.1 (if e.2 then 1 else 0))
      rw [onFace_sideOf] at this ⊢
      rwa [Function.update_comm (show d.1 ≠ e.1 from across)]
    · exact .inl fun θ => near (none_apart t) (fun t' step => one_apart step) fluid opens
        (onFace_sideOf_mem h_pos t e θ)

omit boxed n_pos few closed apart in
/-- **Every face between two fluid sites is open**, as a mesh of a document asks. -/
theorem carries_sideFace (a b : (grid).FluidSite) (d : Direction)
    (step : shift a.1 d.1 d.2 = some b.1) : (grid).carries ((grid).sideFace a d) := by
  change (grid).carries ((grid).sideOf a.1 d) = true
  rw [carries_between step, a.2, b.2]
  rfl

end Boxed

end Stairs

/-- **An axis along which no port lies is sheltered** on a grid that is laid over the device. -/
theorem IsLaidOver.isSheltered {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ}
    (laid : g.IsLaidOver o device axis P held) {a : Fin 3}
    (shut : ∀ i, (device.port i).Nonempty → axis i ≠ a) : g.IsSheltered a where
  deep := (laid.deep a).ne'
  closed x carries along up edge := by
    subst along
    obtain ⟨i, -, inside⟩ := laid.port x up carries (side_eq_none edge)
    exact shut i ⟨_, inside 0⟩ (laid.along x i carries inside)

end FluidGrid

end MicroSimulator

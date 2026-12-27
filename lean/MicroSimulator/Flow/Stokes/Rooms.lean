module

public import Mathlib.Geometry.Manifold.PartitionOfUnity /- a smooth function between two sets -/
public import MicroSimulator.Flow.Stokes.Squeeze /- isSnug_of_drawsOff -/

/-!
# A channel with rooms is snug

A common device is a straight channel with rooms that open off its sides: traps in which a colony
grows, or the narrow dead ends of a mother machine. At the mouth of a room the walls form an edge
that points into the fluid. This module proves that such a device is snug,
`Rooms.IsDevice.isSnug`, and with no rooms at all a straight channel, `isSnug_box`.

The channel runs along the first axis. A room is a stretch of the channel that is wider than the
rest along the second axis, on one side or on both. The third axis is the height, which is the same
everywhere.

The field along which the walls leave the device points away from the middle of the channel along
the second and the third axis. That moves every wall but the sides of the rooms off the fluid.
Along the first axis the field points out of each room at its two sides, and it is zero near the
ports. How it changes in between does not matter: a small displacement keeps the order of places
along an axis, so what lies before the side of a room stays before the place to which the side is
moved.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace MicroSimulator

/-- **Rooms** off a channel that fills the box from `a` to `b`. -/
structure Rooms (a b : Fin 3 → ℝ) (ι : Type*) where
  /-- where a room begins along the channel -/
  first : ι → ℝ
  /-- where it ends -/
  last : ι → ℝ
  /-- how far it reaches to one side -/
  low : ι → ℝ
  /-- how far it reaches to the other -/
  high : ι → ℝ
  /-- it begins after the port at one end of the channel -/
  after : ∀ k, a 0 < first k
  /-- it has some length -/
  ordered : ∀ k, first k < last k
  /-- it ends before the port at the other -/
  before : ∀ k, last k < b 0
  /-- it is as wide as the channel at least -/
  low_le : ∀ k, low k ≤ a 1
  /-- on both sides -/
  le_high : ∀ k, b 1 ≤ high k
  /-- no room begins where one ends -/
  apart : ∀ j k, first j ≠ last k

/-- **The ends of a channel.** -/
def channelEnd (a b : Fin 3 → ℝ) (i : Fin 2) : Set ℝ³ :=
  {x ∈ closure (boxRegion a b) | x 0 = (![a 0, b 0] : Fin 2 → ℝ) i}

namespace Rooms

variable {a b : Fin 3 → ℝ} {ι : Type*} (rooms : Rooms a b ι)

/-- The box of one room, across the whole width of the channel. -/
def box (k : ι) : Set ℝ³ :=
  boxRegion ![rooms.first k, rooms.low k, a 2] ![rooms.last k, rooms.high k, b 2]

/-- **The fluid** in the channel and its rooms. -/
def region : Set ℝ³ := boxRegion a b ∪ ⋃ k, rooms.box k

/-- **A push along the channel** that points out of every room at its two sides, and is zero near
the ends of the channel. -/
theorem exists_push [Finite ι] : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 (a 0)] 0 ∧
    f =ᶠ[𝓝 (b 0)] 0 ∧ ∀ k, f (rooms.first k) < 0 ∧ 0 < f (rooms.last k) := by
  have ends : ({a 0, b 0} : Set ℝ).Finite := by simp
  have starts := finite_range rooms.first
  have stops := finite_range rooms.last
  have between {s t : Set ℝ} (s_finite : s.Finite) (t_finite : t.Finite) (clear : Disjoint s t) :
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ s, f =ᶠ[𝓝 x] 0) ∧ ∀ x ∈ t, f x = 1 := by
    obtain ⟨f, zero, one, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ)
      (n := (⊤ : ℕ∞)) s_finite.isClosed t_finite.isClosed clear
    exact ⟨f, f.contMDiff.contDiff, fun x x_mem => eventually_nhdsSet_iff_forall.mp zero x x_mem,
      fun x x_mem => (eventually_nhdsSet_iff_forall.mp one x x_mem).self_of_nhds⟩
  have off (k : ι) : rooms.first k ∉ ({a 0, b 0} : Set ℝ) ∧
      rooms.last k ∉ ({a 0, b 0} : Set ℝ) := by
    have one := rooms.after k
    have two := rooms.ordered k
    have three := rooms.before k
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨⟨one.ne', (two.trans three).ne⟩, ⟨(one.trans two).ne', three.ne⟩⟩
  obtain ⟨f, f_smooth, f_zero, f_one⟩ := between (ends.union starts) stops
    (disjoint_left.mpr fun x x_mem ⟨k, x_eq⟩ => by
      rcases x_mem with x_mem | ⟨j, x_eq'⟩
      · exact (off k).2 (x_eq ▸ x_mem)
      · exact rooms.apart j k (x_eq'.trans x_eq.symm))
  obtain ⟨g, g_smooth, g_zero, g_one⟩ := between (ends.union stops) starts
    (disjoint_left.mpr fun x x_mem ⟨k, x_eq⟩ => by
      rcases x_mem with x_mem | ⟨j, x_eq'⟩
      · exact (off k).1 (x_eq ▸ x_mem)
      · exact rooms.apart k j (x_eq.trans x_eq'.symm))
  have rest {x : ℝ} (x_mem : x ∈ ({a 0, b 0} : Set ℝ)) : f - g =ᶠ[𝓝 x] 0 := by
    filter_upwards [f_zero x (.inl x_mem), g_zero x (.inl x_mem)] with y one two
    simp [one, two]
  refine ⟨f - g, f_smooth.sub g_smooth, rest (by simp), rest (by simp), fun k => ⟨?_, ?_⟩⟩
  · have one := (f_zero (rooms.first k) (.inr (mem_range_self k))).self_of_nhds
    simp [one, g_one _ (mem_range_self k)]
  · have one := (g_zero (rooms.last k) (.inr (mem_range_self k))).self_of_nhds
    simp [one, f_one _ (mem_range_self k)]

variable {rooms}

/-- A place of the closed box. -/
private theorem mem_closure_box {a b : Fin 3 → ℝ} (ordered : ∀ i, a i < b i) {x : ℝ³} :
    x ∈ closure (boxRegion a b) ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  rw [closure_boxRegion ordered]
  exact ⟨fun inside i => ⟨inside.1 i, inside.2 i⟩,
    fun inside => ⟨fun i => (inside i).1, fun i => (inside i).2⟩⟩

/-- A place of the fluid. -/
private theorem mem_region {x : ℝ³} : x ∈ rooms.region ↔ (∀ i, a i < x i ∧ x i < b i) ∨
    ∃ k, (rooms.first k < x 0 ∧ x 0 < rooms.last k) ∧
      (rooms.low k < x 1 ∧ x 1 < rooms.high k) ∧ a 2 < x 2 ∧ x 2 < b 2 := by
  simp [region, box, boxRegion, Fin.forall_fin_succ]

/-- A place of the fluid or of its boundary. -/
private theorem mem_closure_region [Finite ι] (ordered : ∀ i, a i < b i) {x : ℝ³} :
    x ∈ closure rooms.region ↔ (∀ i, a i ≤ x i ∧ x i ≤ b i) ∨
      ∃ k, (rooms.first k ≤ x 0 ∧ x 0 ≤ rooms.last k) ∧
        (rooms.low k ≤ x 1 ∧ x 1 ≤ rooms.high k) ∧ a 2 ≤ x 2 ∧ x 2 ≤ b 2 := by
  have each (k : ι) : ∀ i, (![rooms.first k, rooms.low k, a 2] : Fin 3 → ℝ) i <
      (![rooms.last k, rooms.high k, b 2] : Fin 3 → ℝ) i := by
    have wide := ((rooms.low_le k).trans_lt (ordered 1)).trans_le (rooms.le_high k)
    intro i
    fin_cases i
    exacts [rooms.ordered k, wide, ordered 2]
  rw [region, closure_union, closure_iUnion_of_finite, mem_union, mem_iUnion,
    mem_closure_box ordered]
  refine or_congr_right (exists_congr fun k => ?_)
  rw [box, mem_closure_box (each k)]
  simp [Fin.forall_fin_succ]

variable (rooms) in
/-- **The ends of the channel lie in the boundary** of the fluid. -/
theorem channelEnd_subset (ordered : ∀ i, a i < b i) (i : Fin 2) :
    channelEnd a b i ⊆ frontier rooms.region := by
  rintro x ⟨x_mem, on⟩
  have isOpen : IsOpen rooms.region :=
    isOpen_boxRegion.union (isOpen_iUnion fun _ => isOpen_boxRegion)
  rw [isOpen.frontier_eq]
  refine ⟨closure_mono subset_union_left x_mem, fun inside => ?_⟩
  have wide := ordered 0
  rcases mem_region.mp inside with channel | ⟨k, along, _⟩
  · have := channel 0
    fin_cases i <;> simp at on <;> linarith
  · have := rooms.after k
    have := rooms.before k
    have := rooms.ordered k
    fin_cases i <;> simp at on <;> linarith

/-- The fluid is bounded. -/
theorem isBounded_region [Finite ι] : Bornology.IsBounded rooms.region :=
  (isBounded_boxRegion _ _).union (Bornology.isBounded_iUnion.mpr fun _ => isBounded_boxRegion _ _)

variable (rooms) in
/-- **A device that is a channel with rooms**, with a port at each end of the channel. -/
structure IsDevice (device : Device (Fin 2)) : Prop where
  /-- the fluid fills the channel and the rooms -/
  region_eq : device.Ω = rooms.region
  /-- a port is the whole end of the channel -/
  port_eq : ∀ i, device.port i = channelEnd a b i
  /-- it lies across the channel -/
  lies : device.LiesAcross fun _ => 0

variable {device : Device (Fin 2)}

/-- **Near an end of the channel there is no room.** -/
private theorem eventually_channel [Finite ι] (ordered : ∀ i, a i < b i) (i : Fin 2) {x : ℝ³}
    (on : x 0 = (![a 0, b 0] : Fin 2 → ℝ) i) :
    ∀ᶠ y in 𝓝 x, y ∈ closure rooms.region → ∀ i, a i ≤ y i ∧ y i ≤ b i := by
  have clear (k : ι) : ∀ᶠ y : ℝ³ in 𝓝 x, y 0 < rooms.first k ∨ rooms.last k < y 0 := by
    have continuous : ContinuousAt (fun y : ℝ³ => y 0) x :=
      (contDiff_coordinate 0).continuous.continuousAt
    fin_cases i
    · have here : x 0 < rooms.first k := on.trans_lt (rooms.after k)
      exact (continuous.eventually (gt_mem_nhds here)).mono fun y => .inl
    · have here : rooms.last k < x 0 := (rooms.before k).trans_eq on.symm
      exact (continuous.eventually (lt_mem_nhds here)).mono fun y => .inr
  filter_upwards [eventually_all.mpr clear] with y off y_mem
  rcases (mem_closure_region ordered).mp y_mem with inside | ⟨k, along, _⟩
  · exact inside
  · rcases off k with before | after
    · exact absurd along.1 before.not_ge
    · exact absurd along.2 after.not_ge

/-- **Its ports are flush.** -/
theorem IsDevice.flush [Finite ι] (is : rooms.IsDevice device) (ordered : ∀ i, a i < b i) :
    device.Flush (fun _ => 0) ![a 0, b 0] where
  closed i := by
    rw [is.port_eq]
    exact (isBounded_boxRegion a b).isCompact_closure.inter_right
      (isClosed_eq (contDiff_coordinate 0).continuous continuous_const)
  apart i k ne := by
    rw [is.port_eq, is.port_eq]
    refine disjoint_left.mpr fun x x_i x_k => ?_
    have same := x_i.2.symm.trans x_k.2
    have := ordered 0
    fin_cases i <;> fin_cases k <;> simp at ne same <;> linarith
  on i x x_mem := by
    rw [is.port_eq] at x_mem
    exact x_mem.2
  across := is.lies
  few := toFinite _
  inward i := by
    refine ⟨(![1, -1] : Fin 2 → ℝ) i, by fin_cases i <;> simp,
      eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_⟩
    rw [is.port_eq] at x_mem
    filter_upwards [eventually_channel (rooms := rooms) ordered i x_mem.2] with y channel y_mem
    rw [is.region_eq] at y_mem
    have inside := channel y_mem
    refine ⟨?_, fun on => ?_⟩
    · have := inside 0
      fin_cases i <;> simp <;> linarith
    · rw [is.port_eq]
      exact ⟨(mem_closure_box ordered).mpr inside, on⟩

/-- **A wall is not in the fluid, and not in the middle of a port.** -/
private theorem IsDevice.not_middle [Finite ι] (is : rooms.IsDevice device)
    (ordered : ∀ i, a i < b i) {x : ℝ³} (x_mem : x ∈ closure device.wall) :
    x ∈ closure rooms.region ∧ x ∉ rooms.region ∧
      ∀ i, x 0 = (![a 0, b 0] : Fin 2 → ℝ) i →
        ¬(a 1 < x 1 ∧ x 1 < b 1 ∧ a 2 < x 2 ∧ x 2 < b 2) := by
  have on : x ∈ frontier device.Ω := closure_minimal sdiff_subset isClosed_frontier x_mem
  rw [device.open_Ω.frontier_eq, is.region_eq] at on
  refine ⟨on.1, on.2, fun i level middle => ?_⟩
  -- about the middle of a port the boundary is the port
  have coordinate (j : Fin 3) : ContinuousAt (fun y : ℝ³ => y j) x :=
    (contDiff_coordinate j).continuous.continuousAt
  have near : ∀ᶠ y in 𝓝 x, y ∉ device.wall := by
    filter_upwards [eventually_channel (rooms := rooms) ordered i level,
      (coordinate 1).eventually (lt_mem_nhds middle.1),
      (coordinate 1).eventually (gt_mem_nhds middle.2.1),
      (coordinate 2).eventually (lt_mem_nhds middle.2.2.1),
      (coordinate 2).eventually (gt_mem_nhds middle.2.2.2)] with y channel y₁ y₂ y₃ y₄ y_wall
    have y_on := y_wall.1
    rw [device.open_Ω.frontier_eq, is.region_eq] at y_on
    have inside := channel y_on.1
    have at_end : y 0 = a 0 ∨ y 0 = b 0 := by
      by_contra off
      rw [not_or] at off
      refine y_on.2 (mem_region.mpr (.inl fun j => ?_))
      fin_cases j
      exacts [⟨lt_of_le_of_ne (inside 0).1 (Ne.symm off.1), lt_of_le_of_ne (inside 0).2 off.2⟩,
        ⟨y₁, y₂⟩, ⟨y₃, y₄⟩]
    refine y_wall.2 (mem_iUnion.mpr ?_)
    rcases at_end with one | two
    · exact ⟨0, by rw [is.port_eq]; exact ⟨(mem_closure_box ordered).mpr inside, one⟩⟩
    · exact ⟨1, by rw [is.port_eq]; exact ⟨(mem_closure_box ordered).mpr inside, two⟩⟩
  obtain ⟨y, off, y_mem⟩ := (mem_closure_iff_frequently.mp x_mem).and_eventually near |>.exists
  exact y_mem off

/-- What lies within bounds after it is spread from their middle lay strictly within them. -/
private theorem spread_inside {l m u t s : ℝ} (t_pos : 0 < t) (l_m : l < m) (m_u : m < u)
    (inside : l ≤ s + t * (s - m) ∧ s + t * (s - m) ≤ u) : l < s ∧ s < u := by
  constructor
  · by_contra! below
    nlinarith [mul_neg_of_pos_of_neg t_pos (by linarith : s - m < 0), inside.1]
  · by_contra! above
    nlinarith [mul_pos t_pos (by linarith : 0 < s - m), inside.2]

/-- **The walls can be drawn off** a channel with rooms. -/
theorem IsDevice.exists_drawsOff [Finite ι] (is : rooms.IsDevice device)
    (ordered : ∀ i, a i < b i) : ∃ ν, device.DrawsOff (fun _ => 0) ν := by
  obtain ⟨f, f_smooth, f_first, f_last, f_rooms⟩ := rooms.exists_push
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ :=
    exists_cutoff (isBounded_region (rooms := rooms)).closure
  let away (x : ℝ³) : ℝ³ :=
    WithLp.toLp 2 ![f (x 0), x 1 - (a 1 + b 1) / 2, x 2 - (a 2 + b 2) / 2]
  have away_smooth : ContDiff ℝ ∞ away := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    exacts [f_smooth.comp (contDiff_coordinate 0), (contDiff_coordinate 1).sub contDiff_const,
      (contDiff_coordinate 2).sub contDiff_const]
  have near {x : ℝ³} (x_mem : x ∈ closure rooms.region) :
      (fun x => χ x • away x) =ᶠ[𝓝 x] away := by
    filter_upwards [χ_one x x_mem] with y one
    simp [one]
  have port_mem {i : Fin 2} {x : ℝ³} (x_mem : x ∈ device.port i) :
      x ∈ closure rooms.region ∧ f =ᶠ[𝓝 (x 0)] 0 := by
    refine ⟨is.region_eq ▸ frontier_subset_closure (device.port_subset i x_mem), ?_⟩
    rw [is.port_eq] at x_mem
    rw [x_mem.2]
    fin_cases i
    exacts [f_first, f_last]
  have flat {i : Fin 2} {x : ℝ³} (x_mem : x ∈ device.port i) :
      ∀ᶠ y : ℝ³ in 𝓝 x, f (y 0) = 0 :=
    (contDiff_coordinate 0).continuous.continuousAt.eventually (port_mem x_mem).2
  -- a small displacement keeps the order of places along the channel
  obtain ⟨T, T_pos, keeps⟩ : ∃ T > 0, ∀ t ∈ Ioc 0 T, ∀ x y : ℝ, x ∈ Icc (a 0) (b 0) →
      y ∈ Icc (a 0) (b 0) → x ≤ y → x + t * f x ≤ y + t * f y := by
    obtain ⟨K, K_le⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (a 0) (b 0))
      (f_smooth.continuous_deriv (by simp)).continuousOn
    have K_nonneg : 0 ≤ K := (norm_nonneg _).trans (K_le (a 0) (left_mem_Icc.mpr (ordered 0).le))
    refine ⟨1 / (K + 1), by positivity, fun t t_mem x y x_mem y_mem le => ?_⟩
    have change := (convex_Icc (a 0) (b 0)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f)
      (C := K) (fun z _ => f_smooth.differentiable (by simp) z) K_le x_mem y_mem
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.mpr le)] at change
    have small : t * K ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < K + 1)).mp t_mem.2
      nlinarith [t_mem.1]
    have fall := (abs_le.mp change).1
    have scaled := mul_le_mul_of_nonneg_left fall t_mem.1.le
    have bound := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr le)
    linarith
  refine ⟨fun x => χ x • away x, χ_smooth.smul away_smooth, χ_compact.smul_right,
    ⟨T, T_pos, fun t t_mem x x_mem inside => ?_⟩, fun i => ?_, fun i x x_mem j => ?_⟩
  · obtain ⟨x_closure, x_out, not_middle⟩ := is.not_middle ordered x_mem
    have t_pos := t_mem.1
    have moved : nudge (fun x => χ x • away x) t x = x + t • away x := by
      rw [nudge, (near x_closure).eq_of_nhds]
    rw [moved, is.region_eq, mem_closure_region ordered] at inside
    have along : (x + t • away x) 0 = x 0 + t * f (x 0) := rfl
    have across : (x + t • away x) 1 = x 1 + t * (x 1 - (a 1 + b 1) / 2) := rfl
    have up : (x + t • away x) 2 = x 2 + t * (x 2 - (a 2 + b 2) / 2) := rfl
    have width := ordered 1
    have height := ordered 2
    have x_along : x 0 ∈ Icc (a 0) (b 0) := by
      rcases (mem_closure_region ordered).mp x_closure with inside | ⟨k, inside, _⟩
      · exact inside 0
      · exact ⟨(rooms.after k).le.trans inside.1, inside.2.trans (rooms.before k).le⟩
    rcases inside with inside | ⟨k, inside₀, inside₁, inside₂⟩
    · have middle₁ := inside 1
      have middle₂ := inside 2
      rw [across] at middle₁
      rw [up] at middle₂
      have one := spread_inside t_pos (by linarith) (by linarith) middle₁
      have two := spread_inside t_pos (by linarith) (by linarith) middle₂
      refine x_out (mem_region.mpr (.inl fun j => ?_))
      fin_cases j
      exacts [⟨lt_of_le_of_ne x_along.1 fun same =>
          not_middle 0 same.symm ⟨one.1, one.2, two.1, two.2⟩,
        lt_of_le_of_ne x_along.2 fun same => not_middle 1 same ⟨one.1, one.2, two.1, two.2⟩⟩,
        one, two]
    · rw [along] at inside₀
      rw [across] at inside₁
      rw [up] at inside₂
      have low := rooms.low_le k
      have high := rooms.le_high k
      have one := spread_inside t_pos (by linarith) (by linarith) inside₁
      have two := spread_inside t_pos (by linarith) (by linarith) inside₂
      have first_mem : rooms.first k ∈ Icc (a 0) (b 0) :=
        ⟨(rooms.after k).le, ((rooms.ordered k).trans (rooms.before k)).le⟩
      have last_mem : rooms.last k ∈ Icc (a 0) (b 0) :=
        ⟨((rooms.after k).trans (rooms.ordered k)).le, (rooms.before k).le⟩
      refine x_out (mem_region.mpr (.inr ⟨k, ⟨?_, ?_⟩, one, two⟩))
      · by_contra! before
        have := keeps t t_mem _ _ x_along first_mem before
        linarith [mul_neg_of_pos_of_neg t_pos (f_rooms k).1, inside₀.1]
      · by_contra! after
        have := keeps t t_mem _ _ last_mem x_along after
        linarith [mul_pos t_pos (f_rooms k).2, inside₀.2]
  · refine eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_
    filter_upwards [flat x_mem] with y none
    have value : away y 0 = f (y 0) := rfl
    simp [value, none]
  · have slope : HasFDerivAt away (fderiv ℝ away x) x :=
      (away_smooth.differentiable (by simp) x).hasFDerivAt
    rw [stretch, (near (port_mem x_mem).1).fderiv_eq]
    have part := (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x slope
    change ((EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).comp (fderiv ℝ away x))
      (EuclideanSpace.single 0 1) = 0
    have coordinate (j : Fin 3) :
        HasFDerivAt (fun y : ℝ³ => y j) (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).hasFDerivAt
    fin_cases j
    · have none : (fun y => away y 0) =ᶠ[𝓝 x] fun _ => 0 := flat x_mem
      rw [part.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq none)]
      rfl
    · rw [part.unique ((coordinate 1).sub_const ((a 1 + b 1) / 2))]
      simp
    · rw [part.unique ((coordinate 2).sub_const ((a 2 + b 2) / 2))]
      simp

/-- **A channel with rooms is snug**, whatever number of rooms open off it. -/
theorem IsDevice.isSnug [Finite ι] (is : rooms.IsDevice device) (ordered : ∀ i, a i < b i) :
    device.IsSnug fun _ => 0 := by
  obtain ⟨ν, draws⟩ := is.exists_drawsOff ordered
  exact Device.isSnug_of_drawsOff (is.flush ordered) draws (is.region_eq ▸ isBounded_region)

end Rooms

/-! ### A straight channel -/

/-- A channel without rooms. -/
def noRooms (a b : Fin 3 → ℝ) : Rooms a b Empty where
  first := nofun
  last := nofun
  low := nofun
  high := nofun
  after := nofun
  ordered := nofun
  before := nofun
  low_le := nofun
  le_high := nofun
  apart := nofun

/-- They lie in its boundary. -/
theorem channelEnd_subset {a b : Fin 3 → ℝ} (i : Fin 2) :
    channelEnd a b i ⊆ frontier (boxRegion a b) := by
  rintro x ⟨x_mem, on⟩
  rw [isOpen_boxRegion.frontier_eq]
  refine ⟨x_mem, fun inside => ?_⟩
  have := inside 0
  fin_cases i <;> simp at on <;> linarith

/-- **A straight channel** is a channel without rooms. -/
theorem isDevice_box {a b : Fin 3 → ℝ} (ordered : ∀ i, a i < b i) :
    (noRooms a b).IsDevice (.box a b (channelEnd a b) channelEnd_subset) where
  region_eq := by
    rw [Rooms.region, iUnion_of_empty, union_empty]
    rfl
  port_eq _ := rfl
  lies i x x_mem x_off := by
    -- at an edge of the port the wall begins
    have inside := (Rooms.mem_closure_box ordered).mp x_mem.1
    have strict (j : Fin 3) (j_ne : j ≠ 0) : a j < x j ∧ x j < b j := by
      by_contra touches
      refine x_off ?_
      let m : ℝ := (a 0 + b 0) / 2
      have wide := ordered 0
      -- the places from the edge toward the middle of the channel
      let way (s : ℝ) : ℝ³ := x + (s * (m - x 0)) • EuclideanSpace.single 0 1
      have way_continuous : Continuous way := by fun_prop
      have start : way 0 = x := by simp [way]
      have there : ∀ s ∈ Ioo (0 : ℝ) 1, way s ∈ Device.wall
          (.box a b (channelEnd a b) channelEnd_subset : Device (Fin 2)) := by
        intro s s_mem
        have along : way s 0 = x 0 + s * (m - x 0) := by simp [way]
        have other (l : Fin 3) (l_ne : l ≠ 0) : way s l = x l := by simp [way, l_ne]
        have strictly : a 0 < way s 0 ∧ way s 0 < b 0 := by
          rw [along]
          have m_eq : m = (a 0 + b 0) / 2 := rfl
          obtain ⟨low, high⟩ := inside 0
          constructor
          · nlinarith [mul_nonneg (by linarith [s_mem.2] : 0 ≤ 1 - s) (sub_nonneg.mpr low),
              mul_pos s_mem.1 (by linarith : 0 < m - a 0)]
          · nlinarith [mul_nonneg (by linarith [s_mem.2] : 0 ≤ 1 - s) (sub_nonneg.mpr high),
              mul_pos s_mem.1 (by linarith : 0 < b 0 - m)]
        refine ⟨?_, fun in_port => ?_⟩
        · change way s ∈ frontier (boxRegion a b)
          rw [isOpen_boxRegion.frontier_eq]
          refine ⟨(Rooms.mem_closure_box ordered).mpr fun l => ?_, fun within => touches ?_⟩
          · by_cases first : l = 0
            · subst first
              exact ⟨strictly.1.le, strictly.2.le⟩
            · rw [other l first]
              exact inside l
          · rw [← other j j_ne]
            exact within j
        · obtain ⟨k, _, on⟩ := mem_iUnion.mp in_port
          fin_cases k <;> simp at on <;> linarith [strictly.1, strictly.2]
      rw [← start]
      refine mem_closure_of_tendsto (way_continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds : Tendsto way (𝓝[>] 0) _) ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s s_mem using there s s_mem
    have normal : boxNormal a b x = ((if x 0 = b 0 then (1 : ℝ) else 0) -
        (if x 0 = a 0 then (1 : ℝ) else 0)) • EuclideanSpace.single 0 1 := by
      refine (Finset.sum_eq_single 0 (fun j _ ne => ?_) (by simp)).trans rfl
      have := strict j ne
      simp [this.1.ne', this.2.ne]
    have on : x 0 = (![a 0, b 0] : Fin 2 → ℝ) i := x_mem.2
    change ∃ k : ℝ, (EuclideanSpace.single 0 1 : ℝ³) = k • boxNormal a b x
    rw [normal]
    have wide := ordered 0
    fin_cases i
    · have on : x 0 = a 0 := on
      exact ⟨-1, by simp [on, wide.ne]⟩
    · have on : x 0 = b 0 := on
      exact ⟨1, by simp [on, wide.ne']⟩

/-- **A straight channel is snug.** -/
theorem isSnug_box {a b : Fin 3 → ℝ} (ordered : ∀ i, a i < b i) :
    (.box a b (channelEnd a b) channelEnd_subset : Device (Fin 2)).IsSnug fun _ => 0 :=
  (isDevice_box ordered).isSnug ordered

end MicroSimulator

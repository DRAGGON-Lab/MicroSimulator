module

public import MicroSimulator.Device.Boundless /- space, overFloor, nearestInBox -/
public import MicroSimulator.Device.Channel /- integral_inner_gradient_box -/
public import MicroSimulator.Device.Cut /- carve, within -/
public import MicroSimulator.Device.Dish /- dish, nearestInDish -/
public import MicroSimulator.Document.Check.Valid /- Shape.isClear -/

/-!
# The region of a device

`Shape.region` is the part of space that the fluid of a device fills, with a port for each side that
is open. That of a chamber is the box that the sites of its lattice fill, without the walls that
block signals, `Wall.cut`. That of a dish is a cylinder. A chamber without a lattice carries no
signals and is all of space, and a floor has the space above it.

A device with walls inside it is smaller than the box, and its cells still feel their surroundings
where they did, at the *seat* of their place.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

open Document

/-! ### The region of a device -/

/-- **A region** for cells and signals, with a port for each side, which is empty where the side is
closed. A cell at a place feels its surroundings at the `seat` of that place: the nearest point of
the region without the walls that stand inside it. -/
structure Region where
  /-- the device that the region is -/
  device : Device Side
  /-- where a cell at a place feels its surroundings -/
  seat : ℝ³ → ℝ³
  /-- a cell in the fluid feels them where it is, or at a point of the region -/
  seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω

namespace Document

namespace Lattice

variable (lattice : Lattice)

/-- How long the lattice is along each axis. -/
def length (axis : Fin 3) : ℚ := (lattice.shape axis : ℕ) * lattice.spacing axis

/-- The lattice has a length. -/
theorem length_pos (axis : Fin 3) : 0 < lattice.length axis :=
  mul_pos (Nat.cast_pos.mpr (lattice.shape axis).pos) (lattice.spacing axis).2

/-- The lower corner of the box that the sites of the lattice fill. -/
noncomputable def low (axis : Fin 3) : ℝ :=
  lattice.origin axis - (lattice.spacing axis : ℚ) / 2

/-- The upper corner of the box. -/
noncomputable def high (axis : Fin 3) : ℝ := lattice.low axis + lattice.length axis

/-- A lattice spans the box between its corners. -/
theorem low_eq (i : Fin 3) : lattice.low i = lattice.bottom i := by
  unfold low bottom
  push_cast
  ring

/-- The same for the upper corner. -/
theorem high_eq (i : Fin 3) : lattice.high i = lattice.top i := by
  unfold high top length
  rw [low_eq]
  push_cast
  ring

/-- The lower corner is below the upper. -/
theorem low_lt_high (axis : Fin 3) : lattice.low axis < lattice.high axis :=
  lt_add_of_pos_right _ (Rat.cast_pos.mpr (lattice.length_pos axis))

/-- **A side of the box**, with its edges. -/
def face (side : Side) : Set ℝ³ :=
  {x ∈ closure (boxRegion lattice.low lattice.high) |
    x side.axis = if side.upper then lattice.high side.axis else lattice.low side.axis}

/-- A side lies in the boundary. -/
theorem face_subset (side : Side) :
    lattice.face side ⊆ frontier (boxRegion lattice.low lattice.high) := by
  rintro x ⟨x_mem, x_eq⟩
  refine ⟨x_mem, fun inside => ?_⟩
  rw [isOpen_boxRegion.interior_eq] at inside
  have between := inside side.axis
  split_ifs at x_eq
  · exact between.2.ne x_eq
  · exact between.1.ne' x_eq

/-- **The region of a lattice**: the box that its sites fill, each the center of a cell of the
lattice, with the sides open that `isOpen` names. -/
noncomputable def region (isOpen : Side → Bool) : Region :=
  ⟨.box lattice.low lattice.high (fun side => if isOpen side then lattice.face side else ∅)
      fun side => by
        split_ifs
        exacts [lattice.face_subset side, empty_subset _],
    nearestInBox lattice.low lattice.high, fun x _ => nearestInBox_mem lattice.low_lt_high x⟩

end Lattice

/-! ### Walls that block signals -/

namespace Wall

/-- **What a wall leaves of a device** to the signals: what lies outside of a box or a cylinder that
keeps cells out, and what lies inside of one that holds them. Flat walls and spheres take nothing
away. -/
noncomputable def cut (device : Device Side) : Wall → Device Side
  | .plane .. | .sphere .. => device
  | .box center half holdsCells =>
    let shape : Device Empty := .box (fun i => (center i : ℝ) - (half i : ℚ))
      (fun i => (center i : ℝ) + (half i : ℚ)) nofun nofun
    if holdsCells then device.within shape else device.carve shape
  | .cylinder center radius halfHeight holdsCells =>
    let shape : Device Empty :=
      .dish (WithLp.toLp 2 fun i => (center i : ℝ)) (radius : ℚ) (halfHeight : ℚ)
    if holdsCells then device.within shape else device.carve shape

variable {device : Device Side} (wall : Wall)

/-- A wall leaves a part of a device. -/
theorem cut_subset : (wall.cut device).Ω ⊆ device.Ω := by
  cases wall with
  | plane | sphere => exact subset_rfl
  | box | cylinder =>
    simp only [cut]
    split_ifs
    exacts [device.within_subset _, device.carve_subset _]

/-- A wall leaves a part of each port. -/
theorem port_cut_subset (side : Side) : (wall.cut device).port side ⊆ device.port side := by
  cases wall with
  | plane | sphere => exact subset_rfl
  | box | cylinder =>
    simp only [cut]
    split_ifs <;> exact device.port_cut_subset _ side

variable {wall} {lattice : Lattice}

/-- **A wall that leaves a lattice takes nothing away** from a device in it. -/
theorem cut_eq (leaves : wall.leaves lattice)
    (inside : device.Ω ⊆ boxRegion lattice.low lattice.high) :
    (wall.cut device).Ω = device.Ω ∧
      (∀ side, (wall.cut device).port side = device.port side) ∧
        ∀ side, (wall.cut device).portArea side = device.portArea side := by
  cases wall with
  | plane | sphere => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | cylinder => simp [Wall.leaves] at leaves
  | box center half holdsCells =>
    cases holdsCells with
    | false => simp [Wall.leaves] at leaves
    | true =>
      simp only [Wall.leaves, spans, decide_eq_true_eq] at leaves
      have whole : (device.within (Device.box (σ := Empty) (fun i => (center i : ℝ) - (half i : ℚ))
          (fun i => (center i : ℝ) + (half i : ℚ)) nofun nofun)).Ω = device.Ω := by
        refine inter_eq_left.mpr fun x x_mem axis => ?_
        obtain ⟨above, below⟩ := inside x_mem axis
        obtain ⟨low, high⟩ := leaves axis
        have low' : (center axis : ℝ) - (half axis : ℚ) ≤ lattice.low axis := by
          rw [Lattice.low_eq]
          exact_mod_cast low
        have high' : lattice.high axis ≤ (center axis : ℝ) + (half axis : ℚ) := by
          rw [Lattice.high_eq]
          exact_mod_cast high
        exact ⟨low'.trans_lt above, below.trans_le high'⟩
      exact ⟨whole, device.port_cut _ whole, device.portArea_cut _ whole⟩

/-- **What several walls leave** of a device. -/
noncomputable def cutAll (device : Device Side) (walls : List Wall) : Device Side :=
  walls.foldr (fun wall left => wall.cut left) device

/-- Walls leave a part of a device. -/
theorem cutAll_subset (walls : List Wall) : (cutAll device walls).Ω ⊆ device.Ω := by
  induction walls with
  | nil => exact subset_rfl
  | cons wall walls subset => exact (wall.cut_subset).trans subset

/-- Walls leave a part of each port. -/
theorem port_cutAll_subset (walls : List Wall) (side : Side) :
    (cutAll device walls).port side ⊆ device.port side := by
  induction walls with
  | nil => exact subset_rfl
  | cons wall walls subset => exact (wall.port_cut_subset side).trans subset

/-- **Walls that leave a lattice take nothing away.** -/
theorem cutAll_eq {walls : List Wall} (leaves : walls.all (·.leaves lattice))
    (inside : device.Ω ⊆ boxRegion lattice.low lattice.high) :
    (cutAll device walls).Ω = device.Ω ∧
      (∀ side, (cutAll device walls).port side = device.port side) ∧
        ∀ side, (cutAll device walls).portArea side = device.portArea side := by
  induction walls with
  | nil => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | cons wall walls whole =>
    simp only [List.all_cons, Bool.and_eq_true] at leaves
    obtain ⟨region, port, area⟩ := whole leaves.2
    obtain ⟨region', port', area'⟩ := cut_eq leaves.1 (region.trans_subset inside)
    exact ⟨region'.trans region, fun side => (port' side).trans (port side),
      fun side => (area' side).trans (area side)⟩

end Wall

/-- **A region with walls inside it.** Cells feel their surroundings where they did without the
walls. -/
noncomputable def _root_.MicroSimulator.Region.cutAll (region : Region) (walls : List Wall)
    (seat_eq : ∀ x ∈ region.device.Ω, region.seat x = x) : Region :=
  ⟨Wall.cutAll region.device walls, region.seat, fun x x_mem => by
    rw [seat_eq x (Wall.cutAll_subset walls x_mem)]
    exact subset_closure x_mem⟩

namespace Shape

variable {names : Vocabulary}

/-- **The port of a side**, where it has one. The ports of a chamber open onto its lattice. -/
def portAt : Shape names → Side → Option (Port names)
  | .chamber _ (some _) _ ports, side => ports.find? (·.side = side)
  | _, _ => none

/-- **The depth of the fluid** between the floor of a chamber and its ceiling. -/
def depth : Shape names → ℚ
  | .chamber walls (some lattice) blocks _ =>
    let gap := lattice.gap (if blocks then walls else [])
    gap.2 - gap.1
  | _ => 0

/-- How long the region of a device is along an axis. -/
def length : Shape names → Fin 3 → ℚ
  | .chamber _ (some lattice) _ _, axis => lattice.length axis
  | _, _ => 0

/-- **How fast a pressure drives the fluid** along an axis, `H² / (12 μ L)`. -/
def conductance (μ : ℚ) (shape : Shape names) (axis : Fin 3) : ℚ :=
  shape.depth ^ 2 / (12 * μ * shape.length axis)

/-- **The region of a device.** A chamber without a lattice carries no signals, and is all of
space. -/
noncomputable def region : Shape names → Region
  | .chamber walls (some lattice) blocks ports =>
    let whole := lattice.region fun side =>
      (portAt (.chamber walls (some lattice) blocks ports) side).isSome
    whole.cutAll (if blocks then walls else []) fun _ => nearestInBox_eq
  | .substrate => ⟨.overFloor, nearestOverFloor, fun x _ => nearestOverFloor_mem x⟩
  | .dish radius height center =>
    let o := WithLp.toLp 2 fun i => (center i : ℝ)
    let half : ℝ := (height : ℚ) / 2
    ⟨.dish o (radius : ℚ) half, nearestInDish o (radius : ℚ) half,
      fun x _ => nearestInDish_mem (Rat.cast_pos.mpr radius.2)
        (half_pos (Rat.cast_pos.mpr height.2)) x⟩
  | _ => ⟨.space, id, fun _ _ => subset_closure trivial⟩

/-- A concentration stands at any levels where no port is. -/
private theorem nonempty_solutes_of_closed {device : Device Side}
    (closed : ∀ side, device.port side = ∅) (level : Side → ℝ) :
    (device.solutes level).Nonempty := by
  refine ⟨0, subset_closure ⟨0, ⟨contDiff_const, .zero, fun side => ?_⟩, Lp.coeFn_zero _ _ _, ?_⟩⟩
  · rw [closed side, nhdsSet_empty]
    exact eventually_bot
  · filter_upwards [Lp.coeFn_zero ℝ³ 2 device.volume] with x zero
    exact zero.trans (gradient_const x (0 : ℝ)).symm

/-- **A concentration stands at any levels** of a device whose open sides lie across one axis. -/
theorem nonempty_solutes (shape : Shape names) (axis : Fin 3)
    (straight : ∀ side, (shape.portAt side).isSome → side.axis = axis) (level : Side → ℝ) :
    (shape.region.device.solutes level).Nonempty := by
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    refine Device.nonempty_solutes_of_sides _ axis (lattice.low_lt_high axis) (level ⟨axis, false⟩)
      (level ⟨axis, true⟩) (fun side x x_mem => ?_) (isBounded_boxRegion _ _).closure
      fun side => ((Wall.port_cutAll_subset _ side).trans (Device.port_subset _ side)).trans
        frontier_subset_closure
    have x_mem := Wall.port_cutAll_subset _ side x_mem
    simp only [Lattice.region, Device.box] at x_mem
    split_ifs at x_mem with isOpen
    · obtain ⟨on, upper⟩ := side
      obtain rfl : on = axis := straight _ isOpen
      have x_eq := x_mem.2
      cases upper
      · exact .inl ⟨x_eq, rfl⟩
      · exact .inr ⟨x_eq, rfl⟩
    · exact x_mem.elim
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    exact nonempty_solutes_of_closed (fun _ => rfl) level

/-- **A chamber with an open side and no wall in its way** is all of its lattice. -/
theorem cutAll_eq_of_isClear {walls : List Wall} {lattice : Lattice} {blocks : Bool}
    {ports : List (Port names)}
    (clear : isClear (.chamber walls (some lattice) blocks ports)) {side : Side}
    (isOpen : (portAt (.chamber walls (some lattice) blocks ports) side).isSome) :
    let device := (lattice.region fun side =>
      (portAt (.chamber walls (some lattice) blocks ports) side).isSome).device
    let left := (region (.chamber walls (some lattice) blocks ports)).device
    left.Ω = device.Ω ∧ (∀ side, left.port side = device.port side) ∧
      ∀ side, left.portArea side = device.portArea side := by
  refine Wall.cutAll_eq (lattice := lattice) ?_ subset_rfl
  have some_port : ports.isEmpty = false := by
    cases ports with
    | nil => simp [portAt] at isOpen
    | cons => rfl
  cases blocks with
  | false => rfl
  | true => simpa [isClear, some_port] using clear

/-- **Fluid that moves from one open side to the other** carries as much out as in, where no wall
stands in its way. -/
theorem integral_inner_gradient (shape : Shape names) (axis : Fin 3) {s : ℝ}
    (clear : s ≠ 0 → shape.isClear)
    (isOpen : s ≠ 0 → ∀ upper, (shape.portAt ⟨axis, upper⟩).isSome) {φ : ℝ³ → ℝ}
    (test : shape.region.device.IsTestSolute 0 φ) :
    ∫ x in shape.region.device.Ω, ⟪EuclideanSpace.single axis s, ∇ φ x⟫ = 0 := by
  by_cases still : s = 0
  · have none : EuclideanSpace.single axis (0 : ℝ) = 0 := by
      ext
      simp
    simp only [still, none, inner_zero_left, integral_zero]
  replace isOpen := isOpen still
  replace clear := clear still
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    obtain ⟨region_eq, port_eq, _⟩ := cutAll_eq_of_isClear clear (isOpen true)
    rw [region_eq]
    refine integral_inner_gradient_box lattice.low_lt_high axis test.smooth
      (fun x x_mem on => ?_) s
    have zero (upper : Bool) (x_eq : x axis = if upper then lattice.high axis
        else lattice.low axis) : φ x = 0 := by
      refine (eventually_nhdsSet_iff_forall.mp (test.at_port ⟨axis, upper⟩) x ?_).self_of_nhds
      rw [port_eq]
      change x ∈ if _ then _ else _
      rw [ite_eq_left (isOpen upper)]
      exact ⟨x_mem, x_eq⟩
    exact on.elim (zero false) (zero true)
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    exact absurd (isOpen true) (by simp [portAt])

end Shape

end Document

end MicroSimulator

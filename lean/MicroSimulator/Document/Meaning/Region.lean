module

public import MicroSimulator.Device.Boundless /- space, overFloor, nearestInBox -/
public import MicroSimulator.Device.Cut /- carve, within -/
public import MicroSimulator.Device.Dish /- dish, nearestInDish -/
public import MicroSimulator.Document.Check.Supply /- Shape.openings -/
public import MicroSimulator.Document.Check.Passage /- opening, Shape.solid -/
public import MicroSimulator.Transport.Signals.Apart /- exists_isTestSolute -/

/-!
# The region of a device

`Shape.region` is the part of space that the fluid of a device fills, with its ports, which go by
their numbers in the list of the document. That of a chamber is the box that the sites of its
lattice fill, without the walls that block signals, `Wall.cut`. That of a dish is a cylinder. A
chamber without a lattice carries no signals and is all of space, and a floor has the space above
it.

A port opens a rectangle in a side of the lattice, `Lattice.rectangle`. Where no two of these touch,
a smooth field stands at any levels near the ports, `Shape.exists_isTestSolute`.

A device with walls inside it is smaller than the box, and its cells still feel their surroundings
where they did, at the *seat* of their place.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

open Document

/-! ### The region of a device -/

/-- **A region** for cells and signals. The ports go by numbers, and those that the document does
not list are empty. A cell at a place feels its surroundings at the `seat` of that place: the
nearest point of the region without the walls that stand inside it. -/
structure Region where
  /-- the device that the region is -/
  device : Device ℕ
  /-- where a cell at a place feels its surroundings -/
  seat : ℝ³ → ℝ³
  /-- a cell in the fluid feels them where it is, or at a point of the region -/
  seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω

namespace Document

namespace Lattice

variable (lattice : Lattice)

/-- The lower corner of the box that the sites of the lattice fill. -/
noncomputable def low (axis : Fin 3) : ℝ :=
  lattice.bottom axis

/-- The upper corner of the box. -/
noncomputable def high (axis : Fin 3) : ℝ := lattice.top axis

/-- The lower corner is below the upper. -/
theorem low_lt_high (axis : Fin 3) : lattice.low axis < lattice.high axis :=
  Rat.cast_lt.mpr (lt_add_of_pos_right _
    (mul_pos (Nat.cast_pos.mpr (lattice.shape axis).pos) (lattice.spacing axis).2))

variable {names : Vocabulary}

/-- **The rectangle that a port opens** in a side of the box, with its edges. -/
def rectangle (port : Port names) : Set ℝ³ :=
  {x ∈ closure (boxRegion lattice.low lattice.high) |
    ∀ axis, ((lattice.opening port axis).1 : ℝ) ≤ x axis ∧ x axis ≤ (lattice.opening port axis).2}

/-- It lies in the boundary. -/
theorem rectangle_subset (port : Port names) :
    lattice.rectangle port ⊆ frontier (boxRegion lattice.low lattice.high) := by
  rintro x ⟨x_mem, within⟩
  refine ⟨x_mem, fun inside => ?_⟩
  rw [isOpen_boxRegion.interior_eq] at inside
  have between := inside port.side.axis
  have on := within port.side.axis
  simp only [opening, ite_true] at on
  split_ifs at on
  · exact (between.2.trans_le on.1).false
  · exact (between.1.trans_le on.2).false

/-- It is compact. -/
theorem isCompact_rectangle (port : Port names) : IsCompact (lattice.rectangle port) := by
  have coordinate (axis : Fin 3) : Continuous fun x : ℝ³ => x axis := PiLp.continuous_apply 2 _ axis
  have closed := isClosed_iInter fun axis => (isClosed_le
    (continuous_const (y := ((lattice.opening port axis).1 : ℝ))) (coordinate axis)).inter
      (isClosed_le (coordinate axis) (continuous_const (y := ((lattice.opening port axis).2 : ℝ))))
  have same : lattice.rectangle port = closure (boxRegion lattice.low lattice.high) ∩
      ⋂ axis, {x : ℝ³ | ((lattice.opening port axis).1 : ℝ) ≤ x axis} ∩
        {x : ℝ³ | x axis ≤ ((lattice.opening port axis).2 : ℝ)} := by
    ext x
    simp [rectangle]
  rw [same]
  exact (isBounded_boxRegion _ _).isCompact_closure.inter_right closed

/-- **Ports that do not touch have rectangles that do not meet.** -/
theorem disjoint_rectangle {port other : Port names} (apart : lattice.areApart port other) :
    Disjoint (lattice.rectangle port) (lattice.rectangle other) := by
  obtain ⟨axis, apart⟩ := of_decide_eq_true apart
  refine disjoint_left.mpr fun x x_mem x_mem' => ?_
  obtain ⟨low, high⟩ := x_mem.2 axis
  obtain ⟨low', high'⟩ := x_mem'.2 axis
  rcases apart with apart | apart
  · exact absurd (high.trans_lt (Rat.cast_lt.mpr apart)) (not_lt.mpr low')
  · exact absurd (high'.trans_lt (Rat.cast_lt.mpr apart)) (not_lt.mpr low)

/-- What the port of a number opens, which is nothing where none is listed. -/
def opened (ports : List (Port names)) (n : ℕ) : Set ℝ³ :=
  ports[n]?.elim ∅ lattice.rectangle

/-- **The region of a lattice**: the box that its sites fill, each the center of a cell of the
lattice, with the ports that are listed. -/
noncomputable def region (ports : List (Port names)) : Region :=
  ⟨.box lattice.low lattice.high (lattice.opened ports) fun n => by
      unfold opened
      cases ports[n]? with
      | none => exact empty_subset _
      | some port => exact lattice.rectangle_subset port,
    nearestInBox lattice.low lattice.high, fun x _ => nearestInBox_mem lattice.low_lt_high x⟩

end Lattice

/-! ### Walls that block signals -/

namespace Wall

/-- **What a wall leaves of a device** to the signals: what lies outside of a box or a cylinder that
keeps cells out, and what lies inside of one that holds them. Flat walls and spheres take nothing
away. -/
noncomputable def cut (device : Device ℕ) : Wall → Device ℕ
  | .plane .. | .sphere .. => device
  | .box center half holdsCells =>
    let shape : Device Empty := .box (fun i => (center i : ℝ) - (half i : ℚ))
      (fun i => (center i : ℝ) + (half i : ℚ)) nofun nofun
    if holdsCells then device.within shape else device.carve shape
  | .cylinder center radius halfHeight holdsCells =>
    let shape : Device Empty :=
      .dish (WithLp.toLp 2 fun i => (center i : ℝ)) (radius : ℚ) (halfHeight : ℚ)
    if holdsCells then device.within shape else device.carve shape

variable {device : Device ℕ} (wall : Wall)

/-- A wall leaves a part of a device. -/
theorem cut_subset : (wall.cut device).Ω ⊆ device.Ω := by
  cases wall with
  | plane | sphere => exact subset_rfl
  | box | cylinder =>
    simp only [cut]
    split_ifs
    exacts [device.within_subset _, device.carve_subset _]

/-- A wall leaves a part of each port. -/
theorem port_cut_subset (n : ℕ) : (wall.cut device).port n ⊆ device.port n := by
  cases wall with
  | plane | sphere => exact subset_rfl
  | box | cylinder =>
    simp only [cut]
    split_ifs <;> exact device.port_cut_subset _ n

/-- What a wall leaves of a compact port is compact. -/
theorem isCompact_port_cut {n : ℕ} (compact : IsCompact (device.port n)) :
    IsCompact ((wall.cut device).port n) := by
  cases wall with
  | plane | sphere => exact compact
  | box | cylinder =>
    simp only [cut]
    split_ifs <;> exact compact.inter_right isClosed_frontier

/-- **What several walls leave** of a device. -/
noncomputable def cutAll (device : Device ℕ) (walls : List Wall) : Device ℕ :=
  walls.foldr (fun wall left => wall.cut left) device

/-- Walls leave a part of a device. -/
theorem cutAll_subset (walls : List Wall) : (cutAll device walls).Ω ⊆ device.Ω := by
  induction walls with
  | nil => exact subset_rfl
  | cons wall walls subset => exact (wall.cut_subset).trans subset

/-- Walls leave a part of each port. -/
theorem port_cutAll_subset (walls : List Wall) (n : ℕ) :
    (cutAll device walls).port n ⊆ device.port n := by
  induction walls with
  | nil => exact subset_rfl
  | cons wall walls subset => exact (wall.port_cut_subset n).trans subset

/-- What walls leave of a compact port is compact. -/
theorem isCompact_port_cutAll (walls : List Wall) {n : ℕ} (compact : IsCompact (device.port n)) :
    IsCompact ((cutAll device walls).port n) := by
  induction walls with
  | nil => exact compact
  | cons wall walls left => exact wall.isCompact_port_cut left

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

/-- **The region of a device.** A chamber without a lattice carries no signals, and is all of
space. -/
noncomputable def region : Shape names → Region
  | .chamber walls (some lattice) blocks ports =>
    (lattice.region ports).cutAll (if blocks then walls else []) fun _ => nearestInBox_eq
  | .substrate => ⟨.overFloor, nearestOverFloor, fun x _ => nearestOverFloor_mem x⟩
  | .dish radius height center =>
    let o := WithLp.toLp 2 fun i => (center i : ℝ)
    let half : ℝ := (height : ℚ) / 2
    ⟨.dish o (radius : ℚ) half, nearestInDish o (radius : ℚ) half,
      fun x _ => nearestInDish_mem (Rat.cast_pos.mpr radius.2)
        (half_pos (Rat.cast_pos.mpr height.2)) x⟩
  | _ => ⟨.space, id, fun _ _ => subset_closure trivial⟩

/-- A number that the document does not list is no port. -/
theorem port_eq_empty (shape : Shape names) {n : ℕ} (n_notMem : n ∉ Finset.range
    shape.openings.length) : shape.region.device.port n = ∅ := by
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    refine subset_empty_iff.mp ((Wall.port_cutAll_subset _ n).trans ?_)
    change (ports[n]?.elim ∅ lattice.rectangle) ⊆ ∅
    rw [List.getElem?_eq_none (by simpa [openings] using n_notMem)]
    exact subset_rfl
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. => rfl

/-- Every port is compact. -/
theorem isCompact_port (shape : Shape names) (n : ℕ) : IsCompact (shape.region.device.port n) := by
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    refine Wall.isCompact_port_cutAll _ ?_
    change IsCompact (ports[n]?.elim ∅ lattice.rectangle)
    cases ports[n]? with
    | none => exact isCompact_empty
    | some port => exact lattice.isCompact_rectangle port
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. => exact isCompact_empty

/-- **A smooth field stands at any levels** near the ports of a device, where no two touch, and as
far as some small distance around them. -/
theorem exists_isTestSolute (shape : Shape names) (apart : ∀ walls lattice blocks ports,
      shape = .chamber walls (some lattice) blocks ports → ports.Pairwise (lattice.areApart · ·)) :
    ∃ δ > 0, ∀ level : ℕ → ℝ, ∃ φ, shape.region.device.untied.IsTestSolute level φ ∧
      ∀ walls lattice blocks ports, shape = .chamber walls (some lattice) blocks ports →
        ∀ n port, ports[n]? = some port →
          ∀ᶠ x in 𝓝ˢ (Metric.cthickening δ (lattice.rectangle port)), φ x = level n := by
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    have apart := List.pairwise_iff_getElem.mp (apart _ _ _ _ rfl)
    have compact (n : ℕ) : IsCompact (lattice.opened ports n) := by
      unfold Lattice.opened
      cases ports[n]? with
      | none => exact isCompact_empty
      | some port => exact lattice.isCompact_rectangle port
    have disjoint : ∀ m ∈ Finset.range ports.length, ∀ n ∈ Finset.range ports.length, m ≠ n →
        Disjoint (lattice.opened ports m) (lattice.opened ports n) := fun m m_mem n n_mem ne => by
      rw [Finset.mem_range] at m_mem n_mem
      simp only [Lattice.opened, List.getElem?_eq_getElem m_mem, List.getElem?_eq_getElem n_mem,
        Option.elim_some]
      rcases ne.lt_or_gt with lt | gt
      · exact lattice.disjoint_rectangle (apart m n m_mem n_mem lt)
      · exact (lattice.disjoint_rectangle (apart n m n_mem m_mem gt)).symm
    -- ports that do not touch stay apart if each is a little thicker
    have room : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ m ∈ Finset.range ports.length,
        ∀ n ∈ Finset.range ports.length, m ≠ n → Disjoint
          (Metric.cthickening δ (lattice.opened ports m))
            (Metric.cthickening δ (lattice.opened ports n)) := by
      refine (eventually_all_finset _).mpr fun m m_mem =>
        (eventually_all_finset _).mpr fun n n_mem => ?_
      by_cases ne : m = n
      · exact .of_forall fun _ other => absurd ne other
      obtain ⟨δ, δ_pos, clear⟩ :=
        (disjoint m m_mem n n_mem ne).exists_cthickenings (compact m) (compact n).isClosed
      filter_upwards [Ioo_mem_nhdsGT δ_pos] with ε ε_mem _
      exact clear.mono (Metric.cthickening_mono ε_mem.2.le _) (Metric.cthickening_mono ε_mem.2.le _)
    obtain ⟨δ, clear, δ_pos⟩ := (room.and self_mem_nhdsWithin).exists
    refine ⟨δ, δ_pos, fun level => ?_⟩
    obtain ⟨φ, test, near⟩ := Device.exists_isTestSolute
      (device := (Shape.chamber walls (some lattice) blocks ports).region.device.untied)
      (s := fun n => Metric.cthickening δ (lattice.opened ports n)) (Finset.range ports.length)
      (fun n => port_eq_empty (.chamber walls (some lattice) blocks ports))
        (fun n => (Wall.port_cutAll_subset _ n).trans (Metric.self_subset_cthickening _))
          (fun n => (compact n).cthickening) clear level
    refine ⟨φ, test, ?_⟩
    rintro _ _ _ _ ⟨⟩ n port port_eq
    have n_mem : n ∈ Finset.range ports.length :=
      Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp port_eq).1
    have same : lattice.opened ports n = lattice.rectangle port := by
      rw [Lattice.opened, port_eq, Option.elim_some]
    exact same ▸ near n n_mem
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    exact ⟨1, one_pos, fun level =>
      (Device.exists_isTestSolute (device := (Shape.region _).device.untied) (s := fun _ => ∅) ∅
        (fun _ _ => rfl) (fun _ => subset_rfl) (fun _ => isCompact_empty) (by simp) level).imp
          fun _ found => ⟨found.1, by simp⟩⟩

end Shape

end Document

end MicroSimulator

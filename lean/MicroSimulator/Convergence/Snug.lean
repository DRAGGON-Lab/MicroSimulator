module

public import MicroSimulator.Convergence.GivesWay /- IsFramed.isFit -/
public import MicroSimulator.Convergence.Round /- Round, Round.exists_leadsOut -/
public import MicroSimulator.Document.Meaning.Reservoirs /- Model.device, pairwise_areApart -/
public import MicroSimulator.Flow.Stokes.Blocks /- Blocks, exists_corner -/

/-!
# Snug chambers

A run is compared with the weak flow of the model in a device that is fit for it, `Device.IsFit`.
This module decides it for the device of a document, `Shape.facesOneWay`, by arithmetic on the
bounds of its walls and ports.

The fluid of a chamber is a box without the boxes and the cylinders of its walls, and behind each
port it is taken to go on along the axis of the port. Without the cylinders that is a region made of
`Blocks`. The check asks at each of its corners that moving along an axis leads into the fluid from
one side at most, so no wall is without thickness and no two walls touch in an edge alone. A
cylinder has to stand apart from the others, and across its width the blocks look the same,
`Round.Stands`.

Beside a port the fluid may go straight through, `Lattice.IsStraight`. Then the port is as wide as
the channel that it ends. A port that is narrower stands in a frame, `Lattice.HasFrame`. Seen along
the axis of the port, the fluid right before it is a region of blocks as well, `Lattice.across`, and
the check asks at the corners of that region that moving outward from an edge of the port leads into
no fluid. So there the port ends in the wall or at the side of the channel. No cylinder reaches a
narrow port.

A dish is convex and has no ports, and at its walls what goes away from its middle leads out.
-/

@[expose] public section

open Set Filter Topology

namespace MicroSimulator

open Document

namespace Block

/-- All places up to a number along an axis. -/
def upTo (i : Fin 3) (c : ℚ) : Block where
  low _ := none
  high j := if j = i then some c else none

/-- All places from a number on. -/
def onward (i : Fin 3) (c : ℚ) : Block where
  low j := if j = i then some c else none
  high _ := none

/-- A place in the first. -/
theorem mem_full_upTo {i : Fin 3} {c : ℚ} {x : ℝ³} : x ∈ (upTo i c).full ↔ x i ≤ c := by
  simp [full, upTo]

/-- A place in the second. -/
theorem mem_full_onward {i : Fin 3} {c : ℚ} {x : ℝ³} : x ∈ (onward i c).full ↔ (c : ℝ) ≤ x i := by
  simp [full, onward]

end Block

/-! ### What the walls take from a chamber -/

namespace Document.Wall

/-- **The closed boxes that a wall takes** from the fluid. The ends of a cylinder that holds the
fluid are two. -/
def solids : Wall → List Block
  | .plane .. | .sphere .. | .cylinder _ _ _ false => []
  | .box center half true => (List.finRange 3).flatMap fun i =>
      [.upTo i (center i - half i), .onward i (center i + half i)]
  | .box center half false =>
      [⟨fun i => some (center i - half i), fun i => some (center i + half i)⟩]
  | .cylinder center _ halfHeight true =>
      [.upTo 2 (center 2 - halfHeight), .onward 2 (center 2 + halfHeight)]

/-- **The round bodies that it takes.** -/
def rounds : Wall → List Round
  | .cylinder center radius halfHeight holdsCells => [⟨center, radius, halfHeight, holdsCells⟩]
  | _ => []

variable {device : Device ℕ}

/-- What is in the boundary of a region and of a part of it is in the boundary of all between. -/
private theorem mem_frontier_between {A B C : Set ℝ³} (open_A : IsOpen A) (open_B : IsOpen B)
    (open_C : IsOpen C) (A_sub : A ⊆ B) (B_sub : B ⊆ C) {x : ℝ³} (in_A : x ∈ frontier A)
    (in_C : x ∈ frontier C) : x ∈ frontier B := by
  rw [open_A.frontier_eq] at in_A
  rw [open_C.frontier_eq] at in_C
  rw [open_B.frontier_eq]
  exact ⟨closure_mono A_sub in_A.1, fun x_mem => in_C.2 (B_sub x_mem)⟩

/-- **A wall takes its boxes and its round body** from the fluid, and leaves of a port what is still
in the boundary, with the normal that it had. -/
private theorem cut_eq (wall : Wall) :
    (wall.cut device).Ω = {x ∈ device.Ω | (∀ solid ∈ wall.solids, x ∉ solid.full) ∧
      ∀ round ∈ wall.rounds, x ∉ round.body} ∧
      (∀ n, (wall.cut device).port n = device.port n ∩ frontier (wall.cut device).Ω) ∧
        ∀ x ∈ frontier device.Ω, (wall.cut device).n x = device.n x := by
  match wall with
  | .plane .. | .sphere .. =>
    exact ⟨by simp [cut, solids, rounds],
      fun n => (inter_eq_left.mpr (device.port_subset n)).symm, fun _ _ => rfl⟩
  | .box center half false =>
    have ordered (i : Fin 3) : (center i : ℝ) - (half i : ℚ) < center i + (half i : ℚ) := by
      have : (0 : ℝ) < (half i : ℚ) := Rat.cast_pos.mpr (half i).2
      linarith
    refine ⟨?_, fun n => rfl, fun x x_mem => ite_eq_left x_mem⟩
    ext x
    change x ∈ device.Ω \ closure (boxRegion _ _) ↔ _
    rw [closure_boxRegion ordered]
    simp [solids, rounds, Block.full, toCoordinates, Pi.le_def, forall_and]
  | .box center half true =>
    refine ⟨?_, fun n => rfl, fun x x_mem => ite_eq_left x_mem⟩
    ext x
    change x ∈ device.Ω ∩ boxRegion _ _ ↔ _
    simp [solids, rounds, boxRegion, Block.mem_full_upTo, Block.mem_full_onward, or_imp, forall_and]
    tauto
  | .cylinder center radius half false =>
    refine ⟨?_, fun n => rfl, fun x x_mem => ite_eq_left x_mem⟩
    ext x
    change x ∈ device.Ω \ closure (dishRegion _ _ _) ↔ _
    rw [closure_dishRegion (Rat.cast_pos.mpr radius.2) (Rat.cast_pos.mpr half.2)]
    simp [solids, rounds, Round.body, Round.away]
  | .cylinder center radius half true =>
    refine ⟨?_, fun n => rfl, fun x x_mem => ite_eq_left x_mem⟩
    ext x
    change x ∈ device.Ω ∩ dishRegion _ _ _ ↔ _
    simp only [solids, rounds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Block.mem_full_upTo, Block.mem_full_onward, Round.body, ite_true, not_le,
      mem_ofPred_eq, Rat.cast_sub, Rat.cast_add]
    change x ∈ device.Ω ∧ ‖planar _‖ < _ ∧ |x 2 - (center 2 : ℝ)| < _ ↔
      x ∈ device.Ω ∧ _ ∧ ‖planar _‖ < _
    rw [abs_lt]
    constructor
    · rintro ⟨inside, side, low, high⟩
      exact ⟨inside, ⟨by linarith, by linarith⟩, side⟩
    · rintro ⟨inside, ⟨low, high⟩, side⟩
      exact ⟨inside, side, by linarith, by linarith⟩

/-- **So do several.** -/
theorem cutAll_eq (walls : List Wall) :
    (cutAll device walls).Ω = {x ∈ device.Ω | (∀ solid ∈ walls.flatMap solids, x ∉ solid.full) ∧
      ∀ round ∈ walls.flatMap rounds, x ∉ round.body} ∧
      (∀ n, (cutAll device walls).port n = device.port n ∩ frontier (cutAll device walls).Ω) ∧
        ∀ x ∈ frontier device.Ω, x ∈ frontier (cutAll device walls).Ω →
          (cutAll device walls).n x = device.n x := by
  induction walls with
  | nil =>
    exact ⟨by simp [cutAll], fun n => (inter_eq_left.mpr (device.port_subset n)).symm,
      fun _ _ _ => rfl⟩
  | cons wall walls hyp =>
    obtain ⟨Ω_eq, port_eq, n_eq⟩ := hyp
    obtain ⟨Ω_eq', port_eq', n_eq'⟩ := cut_eq (device := cutAll device walls) wall
    have between {x : ℝ³} (inner : x ∈ frontier (wall.cut (cutAll device walls)).Ω)
        (outer : x ∈ frontier device.Ω) : x ∈ frontier (cutAll device walls).Ω :=
      mem_frontier_between (Device.open_Ω _) (Device.open_Ω _) device.open_Ω (cut_subset wall)
        (cutAll_subset walls) inner outer
    refine ⟨?_, fun n => ?_, fun x outer inner => ?_⟩
    · change (wall.cut (cutAll device walls)).Ω = _
      rw [Ω_eq', Ω_eq]
      ext x
      simp only [mem_ofPred_eq, List.flatMap_cons, List.mem_append, or_imp, forall_and]
      tauto
    · change (wall.cut (cutAll device walls)).port n = _ ∩ frontier (wall.cut _).Ω
      rw [port_eq', port_eq]
      ext x
      exact ⟨fun x_mem => ⟨x_mem.1.1, x_mem.2⟩, fun x_mem =>
        ⟨⟨x_mem.1, between x_mem.2 (device.port_subset n x_mem.1)⟩, x_mem.2⟩⟩
    · exact (n_eq' x (between inner outer)).trans (n_eq x outer (between inner outer))

end Document.Wall

/-! ### The chamber as blocks -/

namespace Document.Lattice

variable (lattice : Lattice) {names : Vocabulary}

/-- What a port opens within the box of the lattice, along each axis. -/
def clip (port : Port names) (i : Fin 3) : ℚ × ℚ :=
  (max (lattice.bottom i) (lattice.opening port i).1,
    min (lattice.top i) (lattice.opening port i).2)

/-- **Where the fluid goes on behind a port**: straight along the axis of the port. -/
def door (port : Port names) : Block where
  low i := if i = port.side.axis then if port.side.upper then some (lattice.bottom i) else none
    else some (lattice.clip port i).1
  high i := if i = port.side.axis then if port.side.upper then none else some (lattice.top i)
    else some (lattice.clip port i).2

/-- A solid that touches the box of the lattice. -/
def Meets (solid : Block) : Prop :=
  ∀ i, (∀ c ∈ solid.low i, c < lattice.top i) ∧ ∀ c ∈ solid.high i, lattice.bottom i < c

instance (solid : Block) : Decidable (lattice.Meets solid) := inferInstanceAs (Decidable (∀ _, _))

/-- A solid that reaches a side of the box goes on behind it. -/
def stretch (solid : Block) : Block where
  low i := (solid.low i).filter (lattice.bottom i < ·)
  high i := (solid.high i).filter (· < lattice.top i)

/-- **The fluid of a chamber**, which goes on behind its ports. -/
def blocks (ports : List (Port names)) (solids : List Block) : Blocks where
  rooms := ⟨fun i => some (lattice.bottom i), fun i => some (lattice.top i)⟩ ::
    ports.map lattice.door
  solids := (solids.filter (lattice.Meets ·)).map lattice.stretch

/-- **Every wall faces one way along each axis**, at the corners of the blocks. -/
def FacesOneWay (ports : List (Port names)) (solids : List Block) : Prop :=
  ∀ a ∈ (lattice.blocks ports solids).cuts 0, ∀ b ∈ (lattice.blocks ports solids).cuts 1,
    ∀ c ∈ (lattice.blocks ports solids).cuts 2, ∀ i,
      (lattice.blocks ports solids).KeepsAt ![a, b, c] i true ∨
        (lattice.blocks ports solids).KeepsAt ![a, b, c] i false

instance (ports : List (Port names)) (solids : List Block) :
    Decidable (lattice.FacesOneWay ports solids) := inferInstanceAs (Decidable (∀ _, _))

/-- **The cylinders stand apart**, each so that some direction leads out of the fluid at each of its
places. -/
def StandApart (ports : List (Port names)) (solids : List Block) (rounds : List Round) : Prop :=
  rounds.Pairwise Round.Apart ∧ ∀ round ∈ rounds, round.Stands (lattice.blocks ports solids)

instance (ports : List (Port names)) (solids : List Block) (rounds : List Round) :
    Decidable (lattice.StandApart ports solids rounds) := inferInstanceAs (Decidable (_ ∧ _))

/-- The number at which a port stands along its axis. -/
def level (port : Port names) : ℚ :=
  if port.side.upper then lattice.top port.side.axis else lattice.bottom port.side.axis

/-- **The fluid goes straight through a port**, at the corners of the blocks. A cylinder that
reaches the port runs straight through it. -/
def IsStraight (ports : List (Port names)) (solids : List Block) (rounds : List Round)
    (port : Port names) : Prop :=
  (∀ a ∈ (lattice.blocks ports solids).cuts 0, ∀ b ∈ (lattice.blocks ports solids).cuts 1,
    ∀ c ∈ (lattice.blocks ports solids).cuts 2,
      (∀ i, (lattice.clip port i).1 ≤ ![a, b, c] i ∧ ![a, b, c] i ≤ (lattice.clip port i).2) →
        ∀ up, (lattice.blocks ports solids).KeepsAt ![a, b, c] port.side.axis up) ∧
    ∀ round ∈ rounds, round.Misses (fun i => (lattice.clip port i).1)
        (fun i => (lattice.clip port i).2) ∨
      port.side.axis = 2 ∧ round.Passes (lattice.blocks ports solids) (lattice.level port)

instance (ports : List (Port names)) (solids : List Block) (rounds : List Round)
    (port : Port names) : Decidable (lattice.IsStraight ports solids rounds port) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The fluid right before a port**, seen along its axis. An empty room marks the port. -/
def across (ports : List (Port names)) (solids : List Block) (port : Port names) : Blocks where
  rooms := [⟨fun i => if i = port.side.axis then none else some (lattice.bottom i),
      fun i => if i = port.side.axis then none else some (lattice.top i)⟩,
    ⟨fun i => some (lattice.clip port i).1, fun i => some (lattice.clip port i).2⟩]
  solids := ((lattice.blocks ports solids).solids.filter fun solid =>
      decide ((∀ c ∈ solid.low port.side.axis, c ≤ lattice.level port) ∧
        ∀ c ∈ solid.high port.side.axis, lattice.level port ≤ c)).map fun solid =>
    ⟨fun i => if i = port.side.axis then none else solid.low i,
      fun i => if i = port.side.axis then none else solid.high i⟩

/-- **A port has a frame**: it opens some of the side, and outward from its edges nothing leads into
the fluid, at the corners of what is before it. No cylinder reaches it. -/
def HasFrame (ports : List (Port names)) (solids : List Block) (rounds : List Round)
    (port : Port names) : Prop :=
  (∀ i, i ≠ port.side.axis → (lattice.clip port i).1 < (lattice.clip port i).2) ∧
    (∀ a ∈ (lattice.across ports solids port).cuts 0,
      ∀ b ∈ (lattice.across ports solids port).cuts 1,
        ∀ c ∈ (lattice.across ports solids port).cuts 2,
          (∀ i, (lattice.clip port i).1 ≤ ![a, b, c] i ∧ ![a, b, c] i ≤ (lattice.clip port i).2) →
            ∀ i, i ≠ port.side.axis →
              ((lattice.across ports solids port).KeepsAt ![a, b, c] i true ∨
                (lattice.across ports solids port).KeepsAt ![a, b, c] i false) ∧
              (![a, b, c] i = (lattice.clip port i).2 →
                (lattice.across ports solids port).KeepsAt ![a, b, c] i true) ∧
              (![a, b, c] i = (lattice.clip port i).1 →
                (lattice.across ports solids port).KeepsAt ![a, b, c] i false)) ∧
      ∀ round ∈ rounds, round.holds = false ∧
        round.Misses (fun i => (lattice.clip port i).1) fun i => (lattice.clip port i).2

instance (ports : List (Port names)) (solids : List Block) (rounds : List Round)
    (port : Port names) : Decidable (lattice.HasFrame ports solids rounds port) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ### It is what the device is -/

variable {lattice} {ports : List (Port names)} {solids : List Block}

/-- A place in the box of the lattice. -/
private theorem mem_box {x : ℝ³} : x ∈ boxRegion lattice.low lattice.high ↔
    ∀ i, (lattice.bottom i : ℝ) < x i ∧ x i < lattice.top i := Iff.rfl

/-- And with its sides. -/
private theorem mem_closure_box {x : ℝ³} : x ∈ closure (boxRegion lattice.low lattice.high) ↔
    ∀ i, (lattice.bottom i : ℝ) ≤ x i ∧ x i ≤ lattice.top i := by
  rw [closure_boxRegion lattice.low_lt_high]
  exact ⟨fun inside i => ⟨inside.1 i, inside.2 i⟩,
    fun inside => ⟨fun i => (inside i).1, fun i => (inside i).2⟩⟩

/-- A place in the rectangle of a port. -/
private theorem mem_rectangle {port : Port names} {x : ℝ³} : x ∈ lattice.rectangle port ↔
    ∀ i, ((lattice.clip port i).1 : ℝ) ≤ x i ∧ x i ≤ (lattice.clip port i).2 := by
  change x ∈ closure (boxRegion lattice.low lattice.high) ∧ _ ↔ _
  rw [mem_closure_box, ← forall_and]
  refine forall_congr' fun i => ?_
  simp only [clip, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
  tauto

/-- The rectangle of a port stands there. -/
private theorem apply_of_mem_rectangle {port : Port names} {x : ℝ³}
    (x_mem : x ∈ lattice.rectangle port) : x port.side.axis = lattice.level port := by
  have within := x_mem.2 port.side.axis
  simp only [opening, ite_true] at within
  unfold level
  split_ifs at within ⊢ <;> exact le_antisymm within.2 within.1

/-- A place behind a port or before it. -/
private theorem mem_door {port : Port names} {x : ℝ³} : x ∈ (lattice.door port).inside ↔
    (if port.side.upper then (lattice.bottom port.side.axis : ℝ) < x port.side.axis
      else x port.side.axis < lattice.top port.side.axis) ∧
    ∀ i ≠ port.side.axis, ((lattice.clip port i).1 : ℝ) < x i ∧ x i < (lattice.clip port i).2 := by
  constructor
  · intro inside
    refine ⟨?_, fun i ne => ?_⟩
    · have := inside port.side.axis
      simp only [door, ite_true] at this
      split_ifs at this ⊢ <;> simpa using this
    · simpa [door, ne] using inside i
  · intro ⟨along, across⟩ i
    by_cases same : i = port.side.axis
    · subst same
      simp only [door, ite_true]
      split_ifs at along ⊢ <;> simpa using along
    · simpa [door, same] using across i same

/-- A solid takes from the box what it takes when it goes on behind the sides. -/
private theorem mem_full_iff {x : ℝ³} (x_mem : x ∈ boxRegion lattice.low lattice.high) :
    (∃ solid ∈ solids, x ∈ solid.full) ↔
      ∃ solid ∈ (lattice.blocks ports solids).solids, x ∈ solid.full := by
  rw [mem_box] at x_mem
  constructor
  · rintro ⟨solid, solid_mem, inside⟩
    refine ⟨lattice.stretch solid, List.mem_map.mpr ⟨solid, List.mem_filter.mpr
      ⟨solid_mem, decide_eq_true fun i => ⟨fun c c_mem => ?_, fun c c_mem => ?_⟩⟩, rfl⟩,
        fun i => ⟨fun c c_mem => ?_, fun c c_mem => ?_⟩⟩
    · exact Rat.cast_lt.mp (((inside i).1 c c_mem).trans_lt (x_mem i).2)
    · exact Rat.cast_lt.mp ((x_mem i).1.trans_le ((inside i).2 c c_mem))
    · exact (inside i).1 c (Option.mem_filter_iff.mp c_mem).1
    · exact (inside i).2 c (Option.mem_filter_iff.mp c_mem).1
  · rintro ⟨_, mem, inside⟩
    obtain ⟨solid, solid_mem, rfl⟩ := List.mem_map.mp mem
    refine ⟨solid, (List.mem_filter.mp solid_mem).1, fun i =>
      ⟨fun c c_mem => ?_, fun c c_mem => ?_⟩⟩
    · by_cases above : lattice.bottom i < c
      · exact (inside i).1 c (Option.mem_filter_iff.mpr ⟨c_mem, by simpa using above⟩)
      · exact (Rat.cast_le.mpr (not_lt.mp above)).trans (x_mem i).1.le
    · by_cases below : c < lattice.top i
      · exact (inside i).2 c (Option.mem_filter_iff.mpr ⟨c_mem, by simpa using below⟩)
      · exact (x_mem i).2.le.trans (Rat.cast_le.mpr (not_lt.mp below))

variable (lattice) in
/-- **The fluid with what is behind the ports.** -/
def reach (ports : List (Port names)) (solids : List Block) (rounds : List Round) : Set ℝ³ :=
  (lattice.blocks ports solids).region \ ⋃ round ∈ rounds, round.body

/-- **What a chamber is**: the box of a lattice without some blocks and some round bodies, with the
parts of its rectangles that are in the boundary of the fluid as ports. -/
structure IsChamber (lattice : Lattice) (ports : List (Port names)) (solids : List Block)
    (rounds : List Round) (device : Device ℕ) : Prop where
  /-- the fluid -/
  Ω_eq : device.Ω = {x ∈ boxRegion lattice.low lattice.high |
    (∀ solid ∈ solids, x ∉ solid.full) ∧ ∀ round ∈ rounds, x ∉ round.body}
  /-- the ports -/
  port_eq : ∀ n, device.port n = lattice.opened ports n ∩ frontier device.Ω
  /-- the normal on the sides of the box -/
  n_eq : ∀ x ∈ frontier (boxRegion lattice.low lattice.high), x ∈ frontier device.Ω →
    device.n x = boxNormal lattice.low lattice.high x

namespace IsChamber

variable {rounds : List Round} {device : Device ℕ}
  (is : IsChamber lattice ports solids rounds device)
include is

/-- The fluid is in the box. -/
theorem subset_box : device.Ω ⊆ boxRegion lattice.low lattice.high := by
  rw [is.Ω_eq]
  exact fun x x_mem => x_mem.1

/-- Within the box it is the fluid. -/
private theorem mem_reach_iff {x : ℝ³} (x_mem : x ∈ boxRegion lattice.low lattice.high) :
    x ∈ lattice.reach ports solids rounds ↔ x ∈ device.Ω := by
  have same := (mem_full_iff (ports := ports) (solids := solids) x_mem).not
  push Not at same
  have within : ∃ room ∈ (lattice.blocks ports solids).rooms, x ∈ room.inside :=
    ⟨_, List.mem_cons_self, fun i => by simpa using mem_box.mp x_mem i⟩
  rw [is.Ω_eq]
  simp only [reach, Blocks.region, Set.mem_sdiff, mem_ofPred_eq, mem_iUnion, exists_prop,
    not_exists, not_and, within, x_mem, true_and, same]

omit is in
/-- It is open. -/
private theorem isOpen_reach : IsOpen (lattice.reach ports solids rounds) :=
  (Blocks.isOpen_region _).sdiff ((List.finite_toSet rounds).isClosed_biUnion fun _ _ =>
    Round.isClosed_body)

/-- What is in the port of a number is in the rectangle of a port that is listed. -/
private theorem exists_port {n : ℕ} {x : ℝ³} (x_mem : x ∈ device.port n) :
    ∃ port, ports[n]? = some port ∧ x ∈ lattice.rectangle port ∧ x ∈ frontier device.Ω := by
  rw [is.port_eq] at x_mem
  obtain ⟨opens, on⟩ := x_mem
  unfold opened at opens
  cases listed : ports[n]? with
  | none => simp [listed] at opens
  | some port => exact ⟨port, rfl, by simpa [listed] using opens, on⟩

/-- What is in the rectangle and the boundary is in the port. -/
private theorem mem_port {n : ℕ} {port : Port names} (listed : ports[n]? = some port) {x : ℝ³}
    (x_mem : x ∈ lattice.rectangle port) (on : x ∈ frontier device.Ω) : x ∈ device.port n := by
  rw [is.port_eq]
  exact ⟨by simpa [opened, listed] using x_mem, on⟩

/-- **The fluid behind the ports does not reach the walls.** -/
private theorem notMem_reach {x : ℝ³} (x_mem : x ∈ closure device.wall) :
    x ∉ lattice.reach ports solids rounds := by
  intro inside
  obtain ⟨y, y_region, y_wall, y_off⟩ :=
    mem_closure_iff.mp x_mem _ isOpen_reach inside
  have y_on := y_wall
  rw [device.open_Ω.frontier_eq] at y_on
  by_cases y_box : y ∈ boxRegion lattice.low lattice.high
  · exact y_on.2 ((is.mem_reach_iff y_box).mp y_region)
  have y_closure := mem_closure_box.mp (closure_mono is.subset_box y_on.1)
  obtain ⟨⟨⟨room, room_mem, y_room⟩, -⟩, -⟩ := y_region
  rcases List.mem_cons.mp room_mem with rfl | room_mem
  · exact y_box (mem_box.mpr fun i => by simpa using y_room i)
  obtain ⟨port, port_mem, rfl⟩ := List.mem_map.mp room_mem
  obtain ⟨n, listed⟩ := List.mem_iff_getElem?.mp port_mem
  refine y_off (mem_iUnion.mpr ⟨n, is.mem_port listed (mem_rectangle.mpr fun i => ?_) y_wall⟩)
  obtain ⟨along, across⟩ := mem_door.mp y_room
  by_cases same : i = port.side.axis
  · subst same
    -- it stands on the side, since it would be in the box otherwise
    have level_eq : y port.side.axis = lattice.level port := by
      by_contra ne
      refine y_box (mem_box.mpr fun j => ?_)
      by_cases here : j = port.side.axis
      · subst here
        unfold level at ne
        have := y_closure port.side.axis
        split_ifs at along ne
        · exact ⟨along, lt_of_le_of_ne this.2 ne⟩
        · exact ⟨lt_of_le_of_ne this.1 (Ne.symm ne), along⟩
      · have := across j here
        simp only [clip, Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff] at this
        exact ⟨this.1.1, this.2.1⟩
    have order : (lattice.bottom port.side.axis : ℚ) ≤ lattice.top port.side.axis :=
      Rat.cast_le.mp (lattice.low_lt_high port.side.axis).le
    rw [level_eq]
    simp only [clip, level, opening, ite_true]
    split_ifs <;> simp [order]
  · exact ⟨(across i same).1.le, (across i same).2.le⟩

omit is in
/-- **The check at the corners holds at every place**: moving along an axis leads into the fluid
from one side at most, and at a straight port neither way along its axis. -/
private theorem keeps (x : ℝ³) :
    (lattice.FacesOneWay ports solids → ∀ i, Keeps (lattice.blocks ports solids).region i true x ∨
      Keeps (lattice.blocks ports solids).region i false x) ∧
    ∀ port ∈ ports, lattice.IsStraight ports solids rounds port → x ∈ lattice.rectangle port →
      ∀ up, Keeps (lattice.blocks ports solids).region port.side.axis up x := by
  have window (i : Fin 3) : lattice.bottom i ∈ (lattice.blocks ports solids).cuts i ∧
      lattice.top i ∈ (lattice.blocks ports solids).cuts i :=
    ⟨Blocks.mem_cuts (.inl List.mem_cons_self) (.inl rfl),
      Blocks.mem_cuts (.inl List.mem_cons_self) (.inr rfl)⟩
  obtain ⟨q, q_mem, order, near⟩ := Blocks.exists_corner
    (fun i => List.ne_nil_of_mem (window i).1) x
  have q_eq : ![q 0, q 1, q 2] = q := by
    funext i
    fin_cases i <;> rfl
  refine ⟨fun faces i => ?_, fun port port_mem straight x_mem up => near _ up ?_⟩
  · have one := faces _ (q_mem 0) _ (q_mem 1) _ (q_mem 2)
    rw [q_eq] at one
    exact (one i).imp (near i true) (near i false)
  have two := straight.1 _ (q_mem 0) _ (q_mem 1) _ (q_mem 2)
  rw [q_eq] at two
  refine two (fun i => ?_) up
  have cut : (lattice.clip port i).1 ∈ (lattice.blocks ports solids).cuts i ∧
      (lattice.clip port i).2 ∈ (lattice.blocks ports solids).cuts i := by
    by_cases same : i = port.side.axis
    · subst same
      have le : lattice.bottom port.side.axis ≤ lattice.top port.side.axis :=
        Rat.cast_le.mp (lattice.low_lt_high port.side.axis).le
      simp only [clip, opening, ite_true]
      split_ifs <;> simp [le, window]
    · have mem : lattice.door port ∈ (lattice.blocks ports solids).rooms :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem port_mem)
      exact ⟨Blocks.mem_cuts (.inl mem) (.inl (by simp [door, same])),
        Blocks.mem_cuts (.inl mem) (.inr (by simp [door, same]))⟩
  have within := mem_rectangle.mp x_mem i
  exact ⟨(order i _ cut.1).1 within.1, (order i _ cut.2).2 within.2⟩

omit is in
/-- Near a place of one port there is no other. -/
private theorem eventually_notMem (apart : ∀ n m, n ≠ m →
    Disjoint (lattice.opened ports n) (lattice.opened ports m)) {n : ℕ} {x : ℝ³}
    (x_mem : x ∈ lattice.opened ports n) :
    ∀ᶠ y in 𝓝 x, ∀ m, y ∈ lattice.opened ports m → m = n := by
  have closed (m : ℕ) : IsClosed (lattice.opened ports m) := by
    unfold opened
    cases ports[m]? with
    | none => exact isClosed_empty
    | some port => exact (lattice.isCompact_rectangle port).isClosed
  have all : ∀ᶠ y in 𝓝 x, ∀ m ∈ Finset.range ports.length, y ∈ lattice.opened ports m → m = n := by
    refine (Filter.eventually_all_finset _).mpr fun m _ => ?_
    by_cases same : m = n
    · exact .of_forall fun _ _ => same
    · filter_upwards [(closed m).isOpen_compl.mem_nhds
        (disjoint_left.mp (apart n m (Ne.symm same)) x_mem)] with y off y_mem
      exact absurd y_mem off
  filter_upwards [all] with y one m y_mem
  refine one m (Finset.mem_range.mpr ?_) y_mem
  by_contra long
  simp [opened, List.getElem?_eq_none (not_lt.mp long)] at y_mem

/-- **Away from the walls a port ends the fluid along its axis alone.** -/
private theorem strict (apart : ∀ n m, n ≠ m →
    Disjoint (lattice.opened ports n) (lattice.opened ports m)) {n : ℕ} {port : Port names}
    (listed : ports[n]? = some port) {x : ℝ³} (x_mem : x ∈ device.port n)
    (x_off : x ∉ closure device.wall) {i : Fin 3} (ne : i ≠ port.side.axis) :
    (lattice.bottom i : ℝ) < x i ∧ x i < lattice.top i := by
  have x_closure : x ∈ closure device.Ω := frontier_subset_closure (device.port_subset n x_mem)
  have x_box := mem_closure_box.mp (closure_mono is.subset_box x_closure)
  -- otherwise the fluid beside the port has a wall between it and the side of the box
  have touches (e : ℝ) (e_eq : x i = e) (out : e = lattice.bottom i ∨ e = lattice.top i) :
      False := by
    have x_opened : x ∈ lattice.opened ports n := (is.port_eq n ▸ x_mem).1
    have off : ∀ᶠ y in 𝓝 x, y ∉ closure device.wall :=
      isClosed_closure.isOpen_compl.mem_nhds x_off
    have near := off.and (eventually_notMem (ports := ports) apart x_opened)
    obtain ⟨ε, ε_pos, sub⟩ := Metric.eventually_nhds_iff_ball.mp near
    obtain ⟨z, z_mem, z_near⟩ := Metric.mem_closure_iff.mp x_closure (ε / 2) (by positivity)
    have z_box := mem_box.mp (is.subset_box z_mem)
    let w : ℝ³ := z + (e - z i) • EuclideanSpace.single i 1
    have w_i : w i = e := by simp [w]
    have w_near : dist w x < ε := by
      have gap : |e - z i| ≤ dist x z := by
        rw [← e_eq, dist_eq_norm, ← PiLp.sub_apply, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (x - z) i
      have moved : dist w z = |e - z i| := by
        simp [w, dist_eq_norm, norm_smul]
      have := dist_triangle w z x
      rw [dist_comm z x] at this
      linarith
    have w_off : w ∉ device.Ω := fun w_mem => by
      have := mem_box.mp (is.subset_box w_mem) i
      rw [w_i] at this
      rcases out with rfl | rfl
      exacts [this.1.false, this.2.false]
    obtain ⟨y, y_segment, y_on⟩ := exists_mem_frontier device.open_Ω z_mem w_off
    have y_ball : y ∈ Metric.ball x ε := (convex_ball x ε).segment_subset
      (by rw [Metric.mem_ball, dist_comm]; linarith) w_near y_segment
    obtain ⟨y_off, alone⟩ := sub y y_ball
    -- on the way the other coordinates stay strictly within the box
    have y_axis : y port.side.axis = z port.side.axis := by
      obtain ⟨a, b, -, -, sum, rfl⟩ := y_segment
      have : w port.side.axis = z port.side.axis := by simp [w, ne.symm]
      change a * z port.side.axis + b * w port.side.axis = _
      rw [this, ← add_mul, sum, one_mul]
    by_cases y_port : y ∈ ⋃ m, device.port m
    · obtain ⟨m, y_mem⟩ := mem_iUnion.mp y_port
      obtain rfl := alone m (is.port_eq m ▸ y_mem).1
      obtain ⟨port', listed', y_rectangle, -⟩ := is.exists_port y_mem
      obtain rfl : port = port' := Option.some.inj (listed.symm.trans listed')
      have on := apply_of_mem_rectangle y_rectangle
      rw [y_axis] at on
      have := z_box port.side.axis
      rw [on] at this
      unfold level at this
      split_ifs at this
      exacts [this.2.false, this.1.false]
    · exact y_off (subset_closure ⟨y_on, y_port⟩)
  exact ⟨lt_of_le_of_ne (x_box i).1 fun same => touches _ rfl (.inl same.symm),
    lt_of_le_of_ne (x_box i).2 fun same => touches _ rfl (.inr same)⟩

omit is in
/-- **The axis across which a port lies**, by its number. -/
def _root_.MicroSimulator.Document.portAxis (ports : List (Port names)) (n : ℕ) : Fin 3 :=
  ports[n]?.elim 0 fun port => port.side.axis

/-- **A port lies across its axis.** -/
theorem liesAcross (apart : ∀ n m, n ≠ m →
    Disjoint (lattice.opened ports n) (lattice.opened ports m)) :
    device.LiesAcross (portAxis ports) := by
  intro n x x_mem x_off
  obtain ⟨port, listed, x_rectangle, x_on⟩ := is.exists_port x_mem
  have axis_eq : portAxis ports n = port.side.axis := by simp [portAxis, listed]
  rw [axis_eq, is.n_eq x (lattice.rectangle_subset port x_rectangle) x_on]
  have level_eq := apply_of_mem_rectangle x_rectangle
  have normal : boxNormal lattice.low lattice.high x =
      ((if x port.side.axis = lattice.high port.side.axis then (1 : ℝ) else 0) -
        (if x port.side.axis = lattice.low port.side.axis then (1 : ℝ) else 0)) •
          EuclideanSpace.single port.side.axis 1 := by
    refine (Finset.sum_eq_single port.side.axis (fun i _ ne => ?_) (by simp)).trans rfl
    have := is.strict apart listed x_mem x_off ne
    have high : x i ≠ lattice.high i := this.2.ne
    have low : x i ≠ lattice.low i := this.1.ne'
    simp [high, low]
  have wide := lattice.low_lt_high port.side.axis
  rw [normal]
  cases up : port.side.upper with
  | true =>
    have on : x port.side.axis = lattice.high port.side.axis := by
      rw [level_eq, level, ite_eq_left up]
      rfl
    exact ⟨1, by simp [on, wide.ne']⟩
  | false =>
    have on : x port.side.axis = lattice.low port.side.axis := by
      rw [level_eq, level, ite_eq_right (by simp [up])]
      rfl
    exact ⟨-1, by simp [on, wide.ne]⟩

/-- **A straight port is a whole end of the fluid**, which lies on one side of it. -/
private theorem inward (apart : ∀ n m, n ≠ m →
    Disjoint (lattice.opened ports n) (lattice.opened ports m)) {n : ℕ} {port : Port names}
    (listed : ports[n]? = some port) (straight : lattice.IsStraight ports solids rounds port) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ᶠ y in 𝓝ˢ (device.port n), y ∈ closure device.Ω →
      0 ≤ s * (y port.side.axis - lattice.level port) ∧
        (y port.side.axis = lattice.level port → y ∈ device.port n) := by
  refine ⟨if port.side.upper then -1 else 1, by split_ifs <;> norm_num,
    eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_⟩
  obtain ⟨port', listed', x_rectangle, -⟩ := is.exists_port x_mem
  obtain rfl : port = port' := Option.some.inj (listed.symm.trans listed')
  have port_mem := List.mem_of_getElem? listed
  have through := (keeps x).2 port port_mem straight x_rectangle (!port.side.upper)
  obtain ⟨U, U_mem, V, V_mem, step⟩ := mem_nhds_prod_iff.mp through
  obtain ⟨ε, ε_pos, near⟩ := exists_coordinates_near (inter_mem (inter_mem U_mem V_mem)
    (eventually_notMem (ports := ports) apart (is.port_eq n ▸ x_mem).1))
  have level_eq := apply_of_mem_rectangle x_rectangle
  -- fluid near the port lies before it
  have before (z : ℝ³) (z_mem : z ∈ device.Ω) (z_near : ∀ j, |z j - x j| < ε) :
      ∀ i ≠ port.side.axis, ((lattice.clip port i).1 : ℝ) < z i ∧
        z i < (lattice.clip port i).2 := by
    have z_box := mem_box.mp (is.subset_box z_mem)
    let past : ℝ := if port.side.upper then ε / 2 else -(ε / 2)
    let shifted (c : ℝ) : ℝ³ := WithLp.toLp 2 fun j => if j = port.side.axis then c else z j
    have shifted_near (c : ℝ) (c_near : |c - lattice.level port| < ε) (j : Fin 3) :
        |shifted c j - x j| < ε := by
      change |(if j = port.side.axis then c else z j) - x j| < ε
      split_ifs with same
      · rwa [same, level_eq]
      · exact z_near j
    have past_near : |((lattice.level port : ℝ) + past) - lattice.level port| < ε := by
      rw [add_sub_cancel_left]
      simp only [past]
      split_ifs
      · rw [abs_of_pos (by positivity)]
        linarith
      · rw [abs_neg, abs_of_pos (by positivity)]
        linarith
    have behind : shifted (lattice.level port + past) ∈ (lattice.blocks ports solids).region := by
      refine step (mk_mem_prod (near _ (shifted_near _ past_near)).1.1 (near z z_near).1.2)
        (fun j ne => by simp [shifted, ne]) ?_
        ((is.mem_reach_iff (is.subset_box z_mem)).mpr z_mem).1
      have := z_box port.side.axis
      cases up : port.side.upper
      · simp only [shifted, past, level, up, ite_true, Bool.not_false, Bool.false_eq_true,
          ite_false]
        linarith [this.1]
      · simp only [shifted, past, level, up, ite_true, Bool.not_true, Bool.false_eq_true,
          ite_false]
        linarith [this.2]
    obtain ⟨⟨room, room_mem, inside⟩, -⟩ := behind
    have outside : ¬((lattice.bottom port.side.axis : ℝ) < lattice.level port + past ∧
        (lattice.level port : ℝ) + past < lattice.top port.side.axis) := by
      simp only [past, level]
      split_ifs
      · exact fun both => by linarith [both.2]
      · exact fun both => by linarith [both.1]
    have at_axis : shifted (lattice.level port + past) port.side.axis =
        lattice.level port + past := by simp [shifted]
    rcases List.mem_cons.mp room_mem with rfl | room_mem
    · refine absurd ?_ outside
      simpa [at_axis] using inside port.side.axis
    obtain ⟨other, other_mem, rfl⟩ := List.mem_map.mp room_mem
    obtain ⟨m, listed_m⟩ := List.mem_iff_getElem?.mp other_mem
    obtain ⟨along, across⟩ := mem_door.mp inside
    -- the door behind which it lies is that of a port that is near, and so of this one
    by_cases same_axis : port.side.axis = other.side.axis
    swap
    · refine absurd ?_ outside
      have := across _ same_axis
      rw [at_axis] at this
      simp only [clip, Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff] at this
      exact ⟨this.1.1, this.2.1⟩
    have same_level : lattice.level other = lattice.level port := by
      rw [← same_axis, at_axis] at along
      have wide := lattice.low_lt_high port.side.axis
      have low_eq : lattice.low port.side.axis = lattice.bottom port.side.axis := rfl
      have high_eq : lattice.high port.side.axis = lattice.top port.side.axis := rfl
      rw [low_eq, high_eq] at wide
      simp only [level, past, ← same_axis] at along ⊢
      split_ifs at along ⊢ <;> first | rfl | (exfalso; linarith)
    have here : shifted (lattice.level port) ∈ lattice.rectangle other := by
      refine mem_rectangle.mpr fun j => ?_
      by_cases j_eq : j = port.side.axis
      · subst j_eq
        have le : lattice.bottom port.side.axis ≤ lattice.top port.side.axis :=
          Rat.cast_le.mp (lattice.low_lt_high port.side.axis).le
        have : shifted (lattice.level port) port.side.axis = lattice.level other := by
          simp [shifted, same_level]
        rw [this]
        simp only [level, clip, opening, same_axis, ite_true]
        rw [same_axis] at le
        split_ifs <;> simp [le]
      · have := across j (same_axis ▸ j_eq)
        simp only [shifted, j_eq, ite_false] at this ⊢
        exact ⟨this.1.le, this.2.le⟩
    have m_eq : m = n := (near _ (shifted_near (lattice.level port) (by simpa using ε_pos))).2 m
      (by simpa [opened, listed_m] using here)
    subst m_eq
    obtain rfl : port = other := Option.some.inj (listed.symm.trans listed_m)
    intro i ne
    have := across i ne
    simpa [shifted, ne] using this
  have around : ∀ᶠ y : ℝ³ in 𝓝 x, ∀ j, |y j - x j| < ε := by
    refine eventually_all.mpr fun j => ?_
    have := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).continuousAt.eventually
      (Metric.ball_mem_nhds (x j) ε_pos)
    exact this
  filter_upwards [eventually_eventually_nhds.mpr around] with y y_near y_mem
  have y_box := mem_closure_box.mp (closure_mono is.subset_box y_mem) port.side.axis
  refine ⟨?_, fun y_on => ?_⟩
  · unfold level
    split_ifs <;> linarith
  · refine is.mem_port listed (mem_rectangle.mpr fun i => ?_) ?_
    · by_cases same : i = port.side.axis
      · subst same
        rw [y_on, ← level_eq]
        exact mem_rectangle.mp x_rectangle _
      · have often := (mem_closure_iff_frequently.mp y_mem).and_eventually y_near
        have coordinate : Continuous fun z : ℝ³ => z i := PiLp.continuous_apply 2 _ i
        have closed : IsClosed {z : ℝ³ | ((lattice.clip port i).1 : ℝ) ≤ z i ∧
            z i ≤ (lattice.clip port i).2} :=
          (isClosed_le continuous_const coordinate).inter
            (isClosed_le coordinate continuous_const)
        refine closed.closure_subset (mem_closure_iff_frequently.mpr (often.mono ?_))
        rintro z ⟨z_mem, z_near⟩
        have := before z z_mem z_near i same
        exact ⟨this.1.le, this.2.le⟩
    · rw [device.open_Ω.frontier_eq]
      refine ⟨y_mem, fun inside => ?_⟩
      have := mem_box.mp (is.subset_box inside) port.side.axis
      rw [y_on] at this
      unfold level at this
      split_ifs at this
      exacts [this.2.false, this.1.false]

/-- **At each place of a wall some direction leads out of the fluid**, and it runs along a port that
is there, if the fluid goes straight through. -/
private theorem exists_leadsOut (faces : lattice.FacesOneWay ports solids)
    (stand : lattice.StandApart ports solids rounds) {x : ℝ³} (x_mem : x ∈ closure device.wall) :
    ∃ v, LeadsOut (lattice.reach ports solids rounds) x v ∧
      ∀ port ∈ ports, lattice.IsStraight ports solids rounds port → x ∈ lattice.rectangle port →
        v port.side.axis = 0 := by
  by_cases round : ∃ round ∈ rounds, x ∈ round.body
  · obtain ⟨round, mem, x_body⟩ := round
    have stands := stand.2 round mem
    have side : round.away x ≤ (round.radius : ℚ) := by
      by_cases holds : round.holds
      · have fluid : device.Ω ⊆ {y | round.away y ≤ (round.radius : ℚ)} := fun y y_mem => by
          rw [is.Ω_eq] at y_mem
          have := y_mem.2.2 round mem
          simp only [Round.body, holds, ite_true, mem_ofPred_eq, not_le] at this
          exact this.le
        exact closure_minimal fluid (isClosed_le Round.continuous_away continuous_const)
          (Device.closure_wall_subset x_mem)
      · rw [Round.body, ite_eq_right holds] at x_body
        exact x_body.1
    obtain ⟨v, out, rests⟩ := round.exists_leadsOut stands x_body side
    refine ⟨v, out.congr ?_, fun port _ straight x_port => ?_⟩
    · -- no other cylinder is near
      have others : IsClosed (⋃ other ∈ {other | other ∈ rounds ∧ other ≠ round}, other.body) :=
        ((List.finite_toSet rounds).subset fun _ both => both.1).isClosed_biUnion
          fun _ _ => Round.isClosed_body
      have off : x ∉ ⋃ other ∈ {other | other ∈ rounds ∧ other ≠ round}, other.body := by
        simp only [mem_iUnion, not_exists]
        intro other ⟨other_mem, ne⟩ x_other
        have pairs := stand.1.imp fun apart => Round.Apart.disjoint apart
        have : Std.Symm fun one two : Round => Disjoint one.body two.body := ⟨fun _ _ h => h.symm⟩
        exact disjoint_left.mp (pairs.forall other_mem mem ne) x_other x_body
      filter_upwards [others.isOpen_compl.mem_nhds off] with y y_off
      simp only [mem_iUnion, not_exists, mem_compl_iff, and_imp] at y_off
      refine and_congr_right fun _ => ⟨fun y_round => ?_, fun y_rounds => ?_⟩
      · simp only [mem_iUnion, not_exists]
        intro other other_mem
        by_cases same : other = round
        · exact same ▸ y_round
        · exact y_off other other_mem same
      · exact fun y_mem => y_rounds (mem_biUnion mem y_mem)
    · have within := mem_rectangle.mp x_port
      rcases straight.2 round mem with misses | ⟨axis_eq, passes⟩
      · exact (misses.elim within x_body side).elim
      · rw [axis_eq]
        refine rests _ ?_ passes
        rw [← axis_eq]
        exact apply_of_mem_rectangle x_port
  · obtain ⟨one_way, through⟩ := keeps (lattice := lattice) (ports := ports) (solids := solids)
      (rounds := rounds) x
    obtain ⟨v, out, rests⟩ := exists_leadsOut_of_keeps (one_way faces)
    refine ⟨v, out.congr ?_, fun port port_mem straight x_port =>
      rests _ (through port port_mem straight x_port)⟩
    have closed : IsClosed (⋃ round ∈ rounds, round.body) :=
      (List.finite_toSet rounds).isClosed_biUnion fun _ _ => Round.isClosed_body
    filter_upwards [closed.isOpen_compl.mem_nhds (by simpa using round)] with y y_off
    exact ⟨fun y_mem => ⟨y_mem, y_off⟩, fun y_mem => y_mem.1⟩

/-! ### Narrow ports -/

omit is in
/-- A place of the region before a port. -/
private theorem mem_across {port : Port names} {x : ℝ³} :
    x ∈ (lattice.across ports solids port).region ↔
      (∀ i ≠ port.side.axis, (lattice.bottom i : ℝ) < x i ∧ x i < lattice.top i) ∧
        ∀ solid ∈ (lattice.blocks ports solids).solids,
          ((∀ c ∈ solid.low port.side.axis, c ≤ lattice.level port) ∧
            ∀ c ∈ solid.high port.side.axis, lattice.level port ≤ c) →
              ¬∀ i ≠ port.side.axis, (∀ c ∈ solid.low i, (c : ℝ) ≤ x i) ∧
                ∀ c ∈ solid.high i, x i ≤ c := by
  have pin : ¬∀ i, ((lattice.clip port i).1 : ℝ) < x i ∧ x i < (lattice.clip port i).2 := by
    intro inside
    have := inside port.side.axis
    simp only [clip, opening, ite_true] at this
    split_ifs at this <;> simp only [Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff] at this <;>
      linarith [this.1.1, this.1.2, this.2.1, this.2.2]
  have solid_iff (solid : Block) : x ∈ Block.full
      ⟨fun i => if i = port.side.axis then none else solid.low i,
        fun i => if i = port.side.axis then none else solid.high i⟩ ↔
      ∀ i ≠ port.side.axis, (∀ c ∈ solid.low i, (c : ℝ) ≤ x i) ∧ ∀ c ∈ solid.high i, x i ≤ c := by
    refine forall_congr' fun i => ?_
    by_cases same : i = port.side.axis <;> simp [same]
  simp only [Blocks.region, across, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, List.forall_mem_map, List.mem_filter, decide_eq_true_eq,
    and_imp, solid_iff]
  refine and_congr ?_ Iff.rfl
  simp only [Block.inside, mem_ofPred_eq, Option.mem_some_iff, forall_eq', pin, or_false]
  refine forall_congr' fun i => ?_
  by_cases same : i = port.side.axis <;> simp [same]

/-- **The frame of a port** in a side of the box. -/
noncomputable def _root_.MicroSimulator.Document.Lattice.frame (lattice : Lattice)
    (port : Port names) : Frame where
  axis := port.side.axis
  side := if port.side.upper then -1 else 1
  low i := (lattice.clip port i).1
  high i := (lattice.clip port i).2

omit is in
/-- Along its axis it stands at the level of the port. -/
private theorem clip_axis (port : Port names) :
    (lattice.clip port port.side.axis).1 = lattice.level port ∧
      (lattice.clip port port.side.axis).2 = lattice.level port := by
  have order : lattice.bottom port.side.axis ≤ lattice.top port.side.axis :=
    Rat.cast_le.mp (lattice.low_lt_high port.side.axis).le
  simp only [clip, level, opening, ite_true]
  split_ifs <;> simp [order]

omit is in
/-- It is the rectangle that the port opens. -/
private theorem rect_frame (port : Port names) :
    (lattice.frame port).rect = lattice.rectangle port :=
  Set.ext fun _ => mem_rectangle.symm

omit is in
/-- How deep a place lies before the port. -/
private theorem depth_frame (port : Port names) (x : ℝ³) : (lattice.frame port).depth x =
    if port.side.upper then lattice.level port - x port.side.axis
      else x port.side.axis - lattice.level port := by
  simp only [Frame.depth, frame, (clip_axis port).1]
  split_ifs <;> ring

omit is in
/-- What lies in the box lies before the port. -/
private theorem depth_nonneg {port : Port names} {x : ℝ³}
    (x_mem : x ∈ closure (boxRegion lattice.low lattice.high)) :
    0 ≤ (lattice.frame port).depth x := by
  have := mem_closure_box.mp x_mem port.side.axis
  rw [depth_frame, level]
  split_ifs <;> linarith

/-- **The fluid lies at the frame of a narrow port** as it should. -/
private theorem borders {port : Port names}
    (frame : lattice.HasFrame ports solids rounds port) :
    (lattice.frame port).Borders device.Ω (lattice.across ports solids port).region := by
  obtain ⟨wide, corners, misses⟩ := frame
  let S := (lattice.across ports solids port).region
  have upright (x : ℝ³) (a : ℝ) : shift port.side.axis a x ∈ S ↔ x ∈ S := by
    have same (i : Fin 3) (ne : i ≠ port.side.axis) : shift port.side.axis a x i = x i := by
      simp [shift_apply, ne]
    simp only [S, mem_across]
    refine and_congr (forall₂_congr fun i ne => by rw [same i ne]) (forall₃_congr
      fun solid _ _ => not_congr (forall₂_congr fun i ne => by rw [same i ne]))
  -- what the check says at a place of the port
  have keeps {x : ℝ³} (x_mem : x ∈ (lattice.frame port).rect) (i : Fin 3)
      (ne : i ≠ port.side.axis) : (Keeps S i true x ∨ Keeps S i false x) ∧
        (x i = (lattice.clip port i).2 → Keeps S i true x) ∧
          (x i = (lattice.clip port i).1 → Keeps S i false x) := by
    have cut (i : Fin 3) : (lattice.clip port i).1 ∈ (lattice.across ports solids port).cuts i ∧
        (lattice.clip port i).2 ∈ (lattice.across ports solids port).cuts i :=
      ⟨Blocks.mem_cuts (.inl (List.mem_cons_of_mem _ List.mem_cons_self)) (.inl rfl),
        Blocks.mem_cuts (.inl (List.mem_cons_of_mem _ List.mem_cons_self)) (.inr rfl)⟩
    obtain ⟨q, q_mem, order, near⟩ := Blocks.exists_corner
      (fun i => List.ne_nil_of_mem (cut i).1) x
    have q_eq : ![q 0, q 1, q 2] = q := by
      funext i
      fin_cases i <;> rfl
    have within (i : Fin 3) : (lattice.clip port i).1 ≤ q i ∧ q i ≤ (lattice.clip port i).2 :=
      ⟨(order i _ (cut i).1).1 (x_mem i).1, (order i _ (cut i).2).2 (x_mem i).2⟩
    have found := corners _ (q_mem 0) _ (q_mem 1) _ (q_mem 2)
    rw [q_eq] at found
    obtain ⟨one, upper, lower⟩ := found within i ne
    exact ⟨one.imp (near i true) (near i false),
      fun on => near i true (upper (le_antisymm (within i).2 ((order i _ (cut i).2).1 on.ge))),
      fun on => near i false (lower (le_antisymm ((order i _ (cut i).1).2 on.le) (within i).1))⟩
  refine ⟨⟨?_, ?_, fun i ne => Rat.cast_lt.mpr (wide i ne)⟩, upright, Blocks.isOpen_region _,
    fun x x_mem => ?_, fun x x_mem => ?_, fun x x_mem i ne => (keeps x_mem i ne).2.1,
    fun x x_mem i ne => (keeps x_mem i ne).2.2⟩
  · simp only [Lattice.frame]
    split_ifs <;> simp
  · simp only [Lattice.frame, (clip_axis port).1, (clip_axis port).2]
  · have level_eq : x port.side.axis = lattice.level port :=
      apply_of_mem_rectangle (rect_frame port ▸ x_mem)
    have x_box := mem_closure_box.mp (rect_frame port ▸ x_mem : x ∈ lattice.rectangle port).1
    have order := lattice.low_lt_high port.side.axis
    change (lattice.bottom port.side.axis : ℝ) < lattice.top port.side.axis at order
    have line : ContinuousAt (fun y : ℝ³ => y port.side.axis) x :=
      (PiLp.continuous_apply 2 _ _).continuousAt
    have opposite : ∀ᶠ y : ℝ³ in 𝓝 x, if port.side.upper then
        (lattice.bottom port.side.axis : ℝ) < y port.side.axis
          else y port.side.axis < lattice.top port.side.axis := by
      cases up : port.side.upper
      · simp only [level, up, Bool.false_eq_true, ite_false] at level_eq ⊢
        exact line.eventually (gt_mem_nhds (level_eq.trans_lt order))
      · simp only [level, up, ite_true] at level_eq ⊢
        exact line.eventually (lt_mem_nhds (order.trans_eq level_eq.symm))
    -- no solid ends at the plane of the port
    have solid_near : ∀ᶠ y : ℝ³ in 𝓝 x, ∀ solid ∈ {solid | solid ∈
        (lattice.blocks ports solids).solids}, ((∀ c ∈ solid.low port.side.axis,
          (c : ℝ) ≤ y port.side.axis) ↔ ∀ c ∈ solid.low port.side.axis, c ≤ lattice.level port) ∧
        ((∀ c ∈ solid.high port.side.axis, y port.side.axis ≤ (c : ℝ)) ↔
          ∀ c ∈ solid.high port.side.axis, lattice.level port ≤ c) := by
      refine (List.finite_toSet _).eventually_all.mpr fun solid mem => ?_
      obtain ⟨old, old_mem, rfl⟩ := List.mem_map.mp mem
      have meets := of_decide_eq_true (List.mem_filter.mp old_mem).2 port.side.axis
      have stable {c : ℚ} (ne : c ≠ lattice.level port) : ∀ᶠ y : ℝ³ in 𝓝 x,
          ((c : ℝ) ≤ y port.side.axis ↔ c ≤ lattice.level port) ∧
            (y port.side.axis ≤ c ↔ lattice.level port ≤ c) := by
        rcases ne.lt_or_gt with lt | gt
        · filter_upwards [line.eventually (lt_mem_nhds
            (level_eq ▸ Rat.cast_lt.mpr lt : (c : ℝ) < x port.side.axis))] with y y_lt
          exact ⟨iff_of_true y_lt.le lt.le, iff_of_false y_lt.not_ge lt.not_ge⟩
        · filter_upwards [line.eventually (gt_mem_nhds
            (level_eq ▸ Rat.cast_lt.mpr gt : x port.side.axis < (c : ℝ)))] with y y_lt
          exact ⟨iff_of_false y_lt.not_ge gt.not_ge, iff_of_true y_lt.le gt.le⟩
      have inner {c : ℚ} (below : lattice.bottom port.side.axis < c)
          (above : c < lattice.top port.side.axis) : c ≠ lattice.level port := by
        unfold level
        split_ifs
        exacts [above.ne, below.ne']
      have low : ∀ᶠ y : ℝ³ in 𝓝 x, ∀ c ∈ (lattice.stretch old).low port.side.axis,
          ((c : ℝ) ≤ y port.side.axis ↔ c ≤ lattice.level port) := by
        cases found : (lattice.stretch old).low port.side.axis with
        | none => simp
        | some c =>
          obtain ⟨c_mem, below⟩ := Option.mem_filter_iff.mp (Option.mem_def.mpr found)
          filter_upwards [stable (inner (by simpa using below) (meets.1 c c_mem))]
            with y same c' c'_mem
          obtain rfl := Option.mem_some_iff.mp c'_mem
          exact same.1
      have high : ∀ᶠ y : ℝ³ in 𝓝 x, ∀ c ∈ (lattice.stretch old).high port.side.axis,
          (y port.side.axis ≤ (c : ℝ) ↔ lattice.level port ≤ c) := by
        cases found : (lattice.stretch old).high port.side.axis with
        | none => simp
        | some c =>
          obtain ⟨c_mem, above⟩ := Option.mem_filter_iff.mp (Option.mem_def.mpr found)
          filter_upwards [stable (inner (meets.2 c c_mem) (by simpa using above))]
            with y same c' c'_mem
          obtain rfl := Option.mem_some_iff.mp c'_mem
          exact same.2
      filter_upwards [low, high] with y low high
      exact ⟨forall₂_congr low, forall₂_congr high⟩
    have clear : ∀ᶠ y in 𝓝 x, ∀ round ∈ {round | round ∈ rounds}, y ∉ round.body := by
      refine (List.finite_toSet rounds).eventually_all.mpr fun round mem => ?_
      obtain ⟨pillar, misses⟩ := misses round mem
      refine Round.isClosed_body.isOpen_compl.mem_nhds fun x_body => misses.elim x_mem x_body ?_
      rw [Round.body, ite_eq_right (by simp [pillar])] at x_body
      exact x_body.1
    filter_upwards [opposite, solid_near, clear] with y opposite solid_near clear
    have box_iff : y ∈ boxRegion lattice.low lattice.high ↔ 0 < (lattice.frame port).depth y ∧
        ∀ i ≠ port.side.axis, (lattice.bottom i : ℝ) < y i ∧ y i < lattice.top i := by
      rw [mem_box, depth_frame, level]
      constructor
      · intro inside
        have := inside port.side.axis
        exact ⟨by split_ifs <;> linarith, fun i _ => inside i⟩
      · rintro ⟨deep, inside⟩ i
        by_cases same : i = port.side.axis
        · subst same
          split_ifs at deep opposite <;> constructor <;> linarith
        · exact inside i same
    have full_iff (solid : Block) (mem : solid ∈ (lattice.blocks ports solids).solids) :
        y ∈ solid.full ↔ ((∀ c ∈ solid.low port.side.axis, c ≤ lattice.level port) ∧
          ∀ c ∈ solid.high port.side.axis, lattice.level port ≤ c) ∧
            ∀ i ≠ port.side.axis, (∀ c ∈ solid.low i, (c : ℝ) ≤ y i) ∧
              ∀ c ∈ solid.high i, y i ≤ c := by
      rw [← (solid_near solid mem).1, ← (solid_near solid mem).2]
      refine ⟨fun inside => ⟨inside _, fun i _ => inside i⟩, fun ⟨along, rest⟩ i => ?_⟩
      by_cases same : i = port.side.axis
      · exact same ▸ along
      · exact rest i same
    rw [is.Ω_eq, mem_across]
    constructor
    · rintro ⟨inside, solid_off, -⟩
      obtain ⟨deep, within⟩ := box_iff.mp inside
      refine ⟨deep, within, fun solid mem along rest => ?_⟩
      obtain ⟨old, old_mem, old_full⟩ := (mem_full_iff (ports := ports) inside).mpr
        ⟨solid, mem, (full_iff solid mem).mpr ⟨along, rest⟩⟩
      exact solid_off old old_mem old_full
    · rintro ⟨deep, within, solid_off⟩
      have inside := box_iff.mpr ⟨deep, within⟩
      refine ⟨inside, fun old old_mem old_full => ?_, clear⟩
      obtain ⟨solid, mem, full⟩ := (mem_full_iff (ports := ports) inside).mp
        ⟨old, old_mem, old_full⟩
      obtain ⟨along, rest⟩ := (full_iff solid mem).mp full
      exact solid_off solid mem along rest
  · have along (up : Bool) : Keeps S port.side.axis up x := by
      refine .of_forall fun p agree _ inside => ?_
      have : p.1 = shift port.side.axis (p.1 port.side.axis - p.2 port.side.axis) p.2 := by
        ext i
        by_cases same : i = port.side.axis
        · subst same
          simp [shift_apply]
        · simp [shift_apply, same, agree i same]
      rw [this, upright]
      exact inside
    obtain ⟨v, out, rests⟩ := exists_leadsOut_of_keeps (Ω := S) (x := x) fun i => by
      by_cases same : i = port.side.axis
      · exact .inl (same ▸ along true)
      · exact (keeps x_mem i same).1
    exact ⟨v, rests _ along, out⟩

/-- **A chamber is fit for a comparison** with a run if its walls face one way, its cylinders stand
apart, and each of its ports is straight or has a frame. -/
theorem isFit (faces : lattice.FacesOneWay ports solids)
    (stand : lattice.StandApart ports solids rounds) (kinds : ∀ port ∈ ports,
      lattice.IsStraight ports solids rounds port ∨ lattice.HasFrame ports solids rounds port)
    (apart : ∀ n m, n ≠ m → Disjoint (lattice.opened ports n) (lattice.opened ports m)) :
    device.IsFit (portAxis ports) := by
  classical
  let frame (n : ℕ) : Frame := ports[n]?.elim ⟨0, 0, 0, 0⟩ lattice.frame
  let narrow : Finset ℕ := (Finset.range ports.length).filter fun n =>
    ∃ port, ports[n]? = some port ∧ ¬lattice.IsStraight ports solids rounds port
  -- what is behind a narrow port
  let behind (n : ℕ) : Set ℝ³ := {x | (frame n).depth x ≤ 0} ∩ (frame n).closedCore 0
  have narrow_mem {n : ℕ} (mem : n ∈ narrow) : ∃ port, ports[n]? = some port ∧
      frame n = lattice.frame port ∧ lattice.HasFrame ports solids rounds port := by
    obtain ⟨port, listed, bent⟩ := (Finset.mem_filter.mp mem).2
    have port_mem := List.mem_of_getElem? listed
    exact ⟨port, listed, by simp [frame, listed], (kinds port port_mem).resolve_left bent⟩
  have rect_eq {n : ℕ} (n_lt : n < ports.length) :
      (frame n).rect = lattice.opened ports n := by
    simp [frame, opened, List.getElem?_eq_getElem n_lt, rect_frame]
  have listed_lt {n : ℕ} {port : Port names} (listed : ports[n]? = some port) :
      n < ports.length := (List.getElem?_eq_some_iff.mp listed).1
  have in_box {x : ℝ³} (x_mem : x ∈ closure device.Ω) :
      x ∈ closure (boxRegion lattice.low lattice.high) := closure_mono is.subset_box x_mem
  have closed_behind (n : ℕ) : IsClosed (behind n) :=
    (isClosed_le Frame.continuous_depth continuous_const).inter Frame.isClosed_closedCore
  -- a place of the box that is behind a port is in it
  have on_port {port : Port names} {x : ℝ³}
      (x_mem : x ∈ closure (boxRegion lattice.low lattice.high))
      (x_behind : x ∈ {x | (lattice.frame port).depth x ≤ 0} ∩ (lattice.frame port).closedCore 0) :
      x ∈ lattice.rectangle port := by
    have level_eq : x port.side.axis = lattice.level port := by
      have := le_antisymm x_behind.1 (depth_nonneg x_mem)
      rw [depth_frame] at this
      split_ifs at this <;> linarith
    refine mem_rectangle.mpr fun i => ?_
    by_cases same : i = port.side.axis
    · rw [same, level_eq, (clip_axis port).1, (clip_axis port).2]
      exact ⟨le_rfl, le_rfl⟩
    · simpa [Lattice.frame] using x_behind.2 i same
  let Ω' := lattice.reach ports solids rounds \ ⋃ n ∈ narrow, behind n
  -- away from the narrow ports the fluid goes on as before
  have goes_on {x : ℝ³} (x_mem : x ∈ closure device.Ω) (x_off : ∀ n ∈ narrow, x ∉ (frame n).rect) :
      ∀ᶠ y in 𝓝 x, y ∈ lattice.reach ports solids rounds ↔ y ∈ Ω' := by
    have closed : IsClosed (⋃ n ∈ narrow, behind n) :=
      isClosed_biUnion_finset fun n _ => closed_behind n
    have x_out : x ∉ ⋃ n ∈ narrow, behind n := by
      simp only [mem_iUnion, not_exists]
      intro n mem x_behind
      obtain ⟨port, listed, frame_eq, -⟩ := narrow_mem mem
      refine x_off n mem ?_
      simp only [behind, frame_eq] at x_behind ⊢
      exact (rect_frame port).symm ▸ on_port (in_box x_mem) x_behind
    filter_upwards [closed.isOpen_compl.mem_nhds x_out] with y y_out
    exact ⟨fun y_mem => ⟨y_mem, y_out⟩, fun y_mem => y_mem.1⟩
  have over : device.Ω ⊆ Ω' := fun x x_mem => by
    refine ⟨(is.mem_reach_iff (is.subset_box x_mem)).mpr x_mem, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro n mem x_behind
    obtain ⟨port, listed, frame_eq, -⟩ := narrow_mem mem
    simp only [behind, frame_eq] at x_behind
    have on := lattice.rectangle_subset port
      (on_port (subset_closure (is.subset_box x_mem)) x_behind)
    rw [isOpen_boxRegion.frontier_eq] at on
    exact on.2 (is.subset_box x_mem)
  -- at a narrow port it ends
  have ends {n : ℕ} (mem : n ∈ narrow) {x : ℝ³} (x_mem : x ∈ (frame n).rect) :
      ∀ᶠ y in 𝓝 x, y ∈ Ω' ↔ y ∈ device.Ω := by
    have n_lt := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
    rw [rect_eq n_lt] at x_mem
    have others : ∀ᶠ y in 𝓝 x, ∀ m ∈ Finset.range ports.length, m ≠ n → y ∉ behind m := by
      refine (Filter.eventually_all_finset _).mpr fun m m_mem => ?_
      by_cases same : m = n
      · exact .of_forall fun _ ne => absurd same ne
      have m_lt := Finset.mem_range.mp m_mem
      filter_upwards [(closed_behind m).isOpen_compl.mem_nhds fun x_behind => by
        refine disjoint_left.mp (apart n m (Ne.symm same)) x_mem ?_
        simp only [behind, frame, List.getElem?_eq_getElem m_lt, Option.elim_some] at x_behind
        simp only [opened, List.getElem?_eq_getElem n_lt, Option.elim_some] at x_mem
        simpa only [opened, List.getElem?_eq_getElem m_lt, Option.elim_some] using
          on_port x_mem.1 x_behind] with y y_off _
      exact y_off
    filter_upwards [others] with y others
    refine ⟨fun ⟨y_reach, y_off⟩ => ?_, fun y_mem => over y_mem⟩
    by_contra y_out
    have y_box : y ∉ boxRegion lattice.low lattice.high := fun inside =>
      y_out ((is.mem_reach_iff inside).mp y_reach)
    obtain ⟨⟨⟨room, room_mem, inside⟩, -⟩, -⟩ := y_reach
    rcases List.mem_cons.mp room_mem with rfl | room_mem
    · exact y_box (mem_box.mpr fun i => by simpa using inside i)
    obtain ⟨port, port_mem, rfl⟩ := List.mem_map.mp room_mem
    obtain ⟨m, listed⟩ := List.mem_iff_getElem?.mp port_mem
    obtain ⟨along, within⟩ := mem_door.mp inside
    -- it is in the door of a port and not in the box, so it is behind the port
    have y_behind : y ∈ behind m := by
      simp only [behind, frame, listed, Option.elim_some]
      refine ⟨?_, fun i ne => by simpa [Lattice.frame] using
        ⟨(within i ne).1.le, (within i ne).2.le⟩⟩
      by_contra deep
      simp only [mem_ofPred_eq, not_le, depth_frame, level] at deep
      refine y_box (mem_box.mpr fun i => ?_)
      by_cases same : i = port.side.axis
      · subst same
        split_ifs at along deep <;> constructor <;> linarith
      · have := within i same
        simp only [clip, Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff] at this
        exact ⟨this.1.1, this.2.1⟩
    by_cases same : m = n
    · exact y_off (mem_biUnion (same ▸ mem) y_behind)
    · exact others m (Finset.mem_range.mpr (listed_lt listed)) same y_behind
  have port_closed (n : ℕ) : IsCompact (device.port n) := by
    rw [is.port_eq]
    refine IsCompact.inter_right ?_ isClosed_frontier
    unfold opened
    cases ports[n]? with
    | none => exact isCompact_empty
    | some port => exact lattice.isCompact_rectangle port
  have wall_box {x : ℝ³} (x_mem : x ∈ closure device.wall) : x ∈ closure device.Ω :=
    Device.closure_wall_subset x_mem
  -- a port that is not narrow is straight, and away from the frames of the others
  have wide {n : ℕ} (n_mem : n ∉ narrow) {x : ℝ³} (x_mem : x ∈ device.port n) :
      ∃ port, ports[n]? = some port ∧ x ∈ lattice.rectangle port ∧
        lattice.IsStraight ports solids rounds port ∧ ∀ m ∈ narrow, x ∉ (frame m).rect := by
    obtain ⟨port, listed, x_rectangle, -⟩ := is.exists_port x_mem
    refine ⟨port, listed, x_rectangle, ?_, fun m m_mem x_rect => ?_⟩
    · by_contra bent
      exact n_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (listed_lt listed), port, listed, bent⟩)
    · have m_lt := Finset.mem_range.mp (Finset.mem_filter.mp m_mem).1
      rw [rect_eq m_lt] at x_rect
      have ne : n ≠ m := fun same => n_mem (same ▸ m_mem)
      exact disjoint_left.mp (apart n m ne) (is.port_eq n ▸ x_mem).1 x_rect
  refine Device.IsFramed.isFit (frame := frame) (busy := Finset.range ports.length)
    (narrow := narrow) (Ω' := Ω') ⟨(isBounded_boxRegion _ _).subset is.subset_box,
      is.liesAcross apart, fun n n_mem => ?_, fun n n_mem => ?_, port_closed, fun n x x_mem => ?_,
      fun n x x_mem => ?_, fun n n_mem m m_mem ne => ?_, over,
      fun x x_mem x_in => is.notMem_reach x_mem x_in.1, fun x x_mem => ?_,
      Finset.filter_subset _ _, fun n mem => ?_, fun n mem => ?_, fun n mem x x_mem => ?_,
      fun n n_mem => ?_, fun n n_mem x x_mem x_wall => ?_⟩
  · have n_lt := Finset.mem_range.mp n_mem
    simp [frame, portAxis, List.getElem?_eq_getElem n_lt, Lattice.frame]
  · refine eq_empty_iff_forall_notMem.mpr fun x x_mem => n_mem ?_
    obtain ⟨port, listed, -⟩ := is.exists_port x_mem
    exact Finset.mem_range.mpr (listed_lt listed)
  · obtain ⟨port, listed, x_rectangle, -⟩ := is.exists_port x_mem
    rw [rect_eq (listed_lt listed)]
    exact (is.port_eq n ▸ x_mem).1
  · obtain ⟨port, listed, x_rectangle, -⟩ := is.exists_port x_mem
    simpa [frame, portAxis, listed, Lattice.frame, (clip_axis port).1] using
      apply_of_mem_rectangle x_rectangle
  · rw [rect_eq (Finset.mem_range.mp n_mem), rect_eq (Finset.mem_range.mp m_mem)]
    exact apart n m ne
  · by_cases near : ∃ n ∈ narrow, x ∈ (frame n).rect
    · obtain ⟨n, mem, x_rect⟩ := near
      obtain ⟨port, -, frame_eq, has⟩ := narrow_mem mem
      obtain ⟨v, out⟩ := (is.borders has).exists_leadsOut (frame_eq ▸ x_rect)
      exact ⟨v, out.congr ((ends mem x_rect).mono fun _ same => same.symm)⟩
    · obtain ⟨v, out, -⟩ := is.exists_leadsOut faces stand x_mem
      exact ⟨v, out.congr (goes_on (wall_box x_mem) fun n mem x_rect => near ⟨n, mem, x_rect⟩)⟩
  · obtain ⟨port, -, frame_eq, has⟩ := narrow_mem mem
    exact ⟨_, frame_eq ▸ is.borders has⟩
  · obtain ⟨port, listed, frame_eq, -⟩ := narrow_mem mem
    rw [is.port_eq, rect_eq (listed_lt listed), device.open_Ω.frontier_eq]
    ext x
    refine and_congr_right fun x_mem => ⟨fun both => both.1, fun x_closure => ⟨x_closure, ?_⟩⟩
    intro inside
    have on := lattice.rectangle_subset port (by simpa [opened, listed] using x_mem)
    rw [isOpen_boxRegion.frontier_eq] at on
    exact on.2 (is.subset_box inside)
  · exact ends mem x_mem
  · cases listed : ports[n]? with
    | none =>
      refine ⟨1, one_ne_zero, eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_⟩
      obtain ⟨port, listed', -⟩ := is.exists_port x_mem
      simp [listed] at listed'
    | some port =>
      have straight : lattice.IsStraight ports solids rounds port := by
        by_contra bent
        exact n_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (listed_lt listed), port, listed, bent⟩)
      simpa [frame, portAxis, listed, Lattice.frame, (clip_axis port).1] using
        is.inward apart listed straight
  · obtain ⟨port, listed, x_rectangle, straight, x_off⟩ := wide n_mem x_mem
    obtain ⟨v, out, along⟩ := is.exists_leadsOut faces stand x_wall
    have axis_eq : portAxis ports n = port.side.axis := by simp [portAxis, listed]
    exact ⟨v, axis_eq ▸ along port (List.mem_of_getElem? listed) straight x_rectangle,
      out.congr (goes_on (wall_box x_wall) x_off)⟩

end IsChamber

end Document.Lattice

/-! ### The device of a document -/

namespace Document.Shape

variable {names : Vocabulary}

/-- **The walls of a device face one way**, and its cylinders stand apart. Each of its ports is as
wide as the channel that it ends, or it stands in a frame that no cylinder reaches. -/
def facesOneWay : Shape names → Bool
  | .chamber walls (some lattice) blocks ports =>
    let walls := if blocks then walls else []
    let solids := walls.flatMap Wall.solids
    let rounds := walls.flatMap Wall.rounds
    decide (lattice.FacesOneWay ports solids ∧ lattice.StandApart ports solids rounds ∧
      ∀ port ∈ ports, lattice.IsStraight ports solids rounds port ∨
        lattice.HasFrame ports solids rounds port)
  | .dish .. => true
  | _ => false

/-- **The axes across which the ports lie.** -/
def portAxes (shape : Shape names) : ℕ → Fin 3 := portAxis shape.ports

end Document.Shape

namespace Model

variable {model : Model}

/-- **The device of a document is fit for a comparison** with a run if its walls face one way. -/
theorem isFit_device (sound : model.opensApart)
    (faces : model.environment.device.facesOneWay) :
    model.device.IsFit model.environment.device.portAxes := by
  suffices ∀ (shape : Shape model.names) (tanks : Reservoirs shape.region.device.port),
      (∀ walls lattice blocks ports, shape = .chamber walls (some lattice) blocks ports →
        ports.Pairwise (lattice.areApart · ·)) → shape.facesOneWay →
          (shape.region.device.withReservoirs tanks).IsFit shape.portAxes from
    this _ model.tanks (pairwise_areApart sound) faces
  intro shape tanks apart faces
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    obtain ⟨faces, stand, kinds⟩ := of_decide_eq_true faces
    have is : lattice.IsChamber ports ((if blocks then walls else []).flatMap Wall.solids)
        ((if blocks then walls else []).flatMap Wall.rounds)
          ((Shape.chamber walls (some lattice) blocks ports).region.device.withReservoirs
            tanks) := by
      obtain ⟨Ω_eq, port_eq, n_eq⟩ := Wall.cutAll_eq (device := (lattice.region ports).device)
        (if blocks then walls else [])
      exact ⟨Ω_eq, port_eq, n_eq⟩
    refine is.isFit faces stand kinds fun n m ne => ?_
    have apart := List.pairwise_iff_getElem.mp (apart _ _ _ _ rfl)
    unfold Lattice.opened
    by_cases n_lt : n < ports.length
    · by_cases m_lt : m < ports.length
      · simp only [List.getElem?_eq_getElem n_lt, List.getElem?_eq_getElem m_lt, Option.elim_some]
        rcases ne.lt_or_gt with lt | gt
        · exact lattice.disjoint_rectangle (apart n m n_lt m_lt lt)
        · exact (lattice.disjoint_rectangle (apart m n m_lt n_lt gt)).symm
      · simp [List.getElem?_eq_none (not_lt.mp m_lt)]
    · simp [List.getElem?_eq_none (not_lt.mp n_lt)]
  | .dish radius height center =>
    have radius_pos : (0 : ℝ) < (radius : ℚ) := Rat.cast_pos.mpr radius.2
    have height_pos : (0 : ℝ) < (height : ℚ) := Rat.cast_pos.mpr height.2
    refine (Device.givesWay_of_convex convex_dishRegion isBounded_dishRegion
      ⟨WithLp.toLp 2 fun i => (center i : ℝ), by
        refine ⟨?_, ?_⟩
        · rw [sub_self, show planar 0 = 0 by ext j; fin_cases j <;> rfl, norm_zero]
          exact radius_pos
        · simpa using height_pos⟩ fun _ => rfl).isFit
  | .chamber _ none _ _ | .substrate | .layout .. => simp [Shape.facesOneWay] at faces

end Model

end MicroSimulator

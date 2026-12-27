module

public import MicroSimulator.Coupling.Corners.Tight /- isTight_of_drawsIn -/
public import MicroSimulator.Document.Meaning.Reservoirs /- Model.device, pairwise_areApart -/
public import MicroSimulator.Flow.Stokes.Blocks /- Blocks, exists_corner -/

/-!
# Snug chambers

A run is compared with the weak flow of the model in a device that is snug, `Device.IsSnug`. This
module decides it for the chamber of a document, `Shape.facesOneWay`, by arithmetic on the bounds of
its walls and ports.

The fluid of a chamber is a box without the boxes of its walls, and behind each port it is taken to
go on along the axis of the port. That is a region made of `Blocks`. The check asks two things at
each of its corners. Moving along an axis leads into the fluid from one side at most, so no wall is
without thickness and no two walls touch in an edge alone. And beside a port the fluid goes straight
through, so the port is as wide as the channel that it ends. Then the walls can be drawn off, and
the device is snug, `Model.isSnug_device`. The fluid can be drawn off the walls too, so the device
is also tight, `Model.isTight_device`, which is what the comparison of a signal asks for.

A shallow flow may slip along the walls. Test velocities come near it as well,
`Model.isApproached_device`, which is what the convergence of the shallow solver asks for.

A cylinder that blocks signals does not pass the check. Along an axis its side is entered from both
directions at the places where it lies along the axis.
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

/-- **The closed boxes that a wall takes** from the fluid, unless it is round. -/
def solids : Wall → Option (List Block)
  | .plane .. | .sphere .. => some []
  | .box center half true => some ((List.finRange 3).flatMap fun i =>
      [.upTo i (center i - half i), .onward i (center i + half i)])
  | .box center half false =>
      some [⟨fun i => some (center i - half i), fun i => some (center i + half i)⟩]
  | .cylinder .. => none

/-- Those of several walls. -/
def allSolids : List Wall → Option (List Block)
  | [] => some []
  | wall :: walls => do return (← wall.solids) ++ (← allSolids walls)

variable {device : Device ℕ}

/-- What is in the boundary of a region and of a part of it is in the boundary of all between. -/
private theorem mem_frontier_between {A B C : Set ℝ³} (open_A : IsOpen A) (open_B : IsOpen B)
    (open_C : IsOpen C) (A_sub : A ⊆ B) (B_sub : B ⊆ C) {x : ℝ³} (in_A : x ∈ frontier A)
    (in_C : x ∈ frontier C) : x ∈ frontier B := by
  rw [open_A.frontier_eq] at in_A
  rw [open_C.frontier_eq] at in_C
  rw [open_B.frontier_eq]
  exact ⟨closure_mono A_sub in_A.1, fun x_mem => in_C.2 (B_sub x_mem)⟩

/-- **A wall that is made of boxes** takes them from the fluid, and leaves of a port what is still
in the boundary, with the normal that it had. -/
private theorem cut_eq (wall : Wall) {S : List Block} (solids_eq : wall.solids = some S) :
    (wall.cut device).Ω = {x ∈ device.Ω | ∀ solid ∈ S, x ∉ solid.full} ∧
      (∀ n, (wall.cut device).port n = device.port n ∩ frontier (wall.cut device).Ω) ∧
        ∀ x ∈ frontier device.Ω, (wall.cut device).n x = device.n x := by
  match wall with
  | .plane .. | .sphere .. =>
    obtain rfl : [] = S := by simpa [solids] using solids_eq
    exact ⟨by simp [cut], fun n => (inter_eq_left.mpr (device.port_subset n)).symm, fun _ _ => rfl⟩
  | .box center half false =>
    obtain rfl := (Option.some.inj solids_eq).symm
    have ordered (i : Fin 3) : (center i : ℝ) - (half i : ℚ) < center i + (half i : ℚ) := by
      have : (0 : ℝ) < (half i : ℚ) := Rat.cast_pos.mpr (half i).2
      linarith
    refine ⟨?_, fun n => rfl, fun x x_mem => ite_eq_left x_mem⟩
    ext x
    change x ∈ device.Ω \ closure (boxRegion _ _) ↔ _
    rw [closure_boxRegion ordered]
    simp [Block.full, toCoordinates, Pi.le_def, forall_and]
  | .box center half true =>
    obtain rfl := (Option.some.inj solids_eq).symm
    refine ⟨?_, fun n => rfl, fun x x_mem => ite_eq_left x_mem⟩
    ext x
    change x ∈ device.Ω ∩ boxRegion _ _ ↔ _
    simp [boxRegion, Block.mem_full_upTo, Block.mem_full_onward, or_imp, forall_and]
    tauto

/-- **So do several.** -/
theorem cutAll_eq (walls : List Wall) {S : List Block} (solids_eq : allSolids walls = some S) :
    (cutAll device walls).Ω = {x ∈ device.Ω | ∀ solid ∈ S, x ∉ solid.full} ∧
      (∀ n, (cutAll device walls).port n = device.port n ∩ frontier (cutAll device walls).Ω) ∧
        ∀ x ∈ frontier device.Ω, x ∈ frontier (cutAll device walls).Ω →
          (cutAll device walls).n x = device.n x := by
  induction walls generalizing S with
  | nil =>
    obtain rfl : [] = S := by simpa [allSolids] using solids_eq
    exact ⟨by simp [cutAll], fun n => (inter_eq_left.mpr (device.port_subset n)).symm,
      fun _ _ _ => rfl⟩
  | cons wall walls hyp =>
    obtain ⟨A, A_eq, B, B_eq, rfl⟩ : ∃ A, wall.solids = some A ∧ ∃ B, allSolids walls = some B ∧
        A ++ B = S := by
      simpa [allSolids, Option.bind_eq_some_iff] using solids_eq
    obtain ⟨Ω_eq, port_eq, n_eq⟩ := hyp B_eq
    obtain ⟨Ω_eq', port_eq', n_eq'⟩ := cut_eq (device := cutAll device walls) wall A_eq
    have between {x : ℝ³} (inner : x ∈ frontier (wall.cut (cutAll device walls)).Ω)
        (outer : x ∈ frontier device.Ω) : x ∈ frontier (cutAll device walls).Ω :=
      mem_frontier_between (Device.open_Ω _) (Device.open_Ω _) device.open_Ω (cut_subset wall)
        (cutAll_subset walls) inner outer
    refine ⟨?_, fun n => ?_, fun x outer inner => ?_⟩
    · change (wall.cut (cutAll device walls)).Ω = _
      rw [Ω_eq', Ω_eq]
      ext x
      simp only [mem_ofPred_eq, List.mem_append, or_imp, forall_and]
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

/-- **Every wall faces one way along each axis**, and the fluid goes straight through each port, at
the corners of the blocks. -/
def FacesOneWay (ports : List (Port names)) (solids : List Block) : Prop :=
  ∀ a ∈ (lattice.blocks ports solids).cuts 0, ∀ b ∈ (lattice.blocks ports solids).cuts 1,
    ∀ c ∈ (lattice.blocks ports solids).cuts 2,
      (∀ i, (lattice.blocks ports solids).KeepsAt ![a, b, c] i true ∨
        (lattice.blocks ports solids).KeepsAt ![a, b, c] i false) ∧
      ∀ port ∈ ports, (∀ i, (lattice.clip port i).1 ≤ ![a, b, c] i ∧
        ![a, b, c] i ≤ (lattice.clip port i).2) →
          ∀ up, (lattice.blocks ports solids).KeepsAt ![a, b, c] port.side.axis up

instance (ports : List (Port names)) (solids : List Block) :
    Decidable (lattice.FacesOneWay ports solids) := inferInstanceAs (Decidable (∀ _, _))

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

/-- The number at which a port stands along its axis. -/
def level (port : Port names) : ℚ :=
  if port.side.upper then lattice.top port.side.axis else lattice.bottom port.side.axis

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

/-- **What a chamber is**: the box of a lattice without some solids, with the parts of its
rectangles that are in the boundary of the fluid as ports. -/
structure IsChamber (lattice : Lattice) (ports : List (Port names)) (solids : List Block)
    (device : Device ℕ) : Prop where
  /-- the fluid -/
  Ω_eq : device.Ω = {x ∈ boxRegion lattice.low lattice.high | ∀ solid ∈ solids, x ∉ solid.full}
  /-- the ports -/
  port_eq : ∀ n, device.port n = lattice.opened ports n ∩ frontier device.Ω
  /-- the normal on the sides of the box -/
  n_eq : ∀ x ∈ frontier (boxRegion lattice.low lattice.high), x ∈ frontier device.Ω →
    device.n x = boxNormal lattice.low lattice.high x

namespace IsChamber

variable {device : Device ℕ} (is : IsChamber lattice ports solids device)
include is

/-- The fluid is in the box. -/
theorem subset_box : device.Ω ⊆ boxRegion lattice.low lattice.high := by
  rw [is.Ω_eq]
  exact fun x x_mem => x_mem.1

/-- Within the box the blocks are the fluid. -/
private theorem mem_region_iff {x : ℝ³} (x_mem : x ∈ boxRegion lattice.low lattice.high) :
    x ∈ (lattice.blocks ports solids).region ↔ x ∈ device.Ω := by
  have same := (mem_full_iff (ports := ports) (solids := solids) x_mem).not
  push Not at same
  rw [is.Ω_eq]
  refine ⟨fun inside => ⟨x_mem, same.mpr inside.2⟩, fun inside =>
    ⟨⟨_, List.mem_cons_self, fun i => ?_⟩, same.mp inside.2⟩⟩
  simpa using mem_box.mp x_mem i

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
private theorem notMem_region {x : ℝ³} (x_mem : x ∈ closure device.wall) :
    x ∉ (lattice.blocks ports solids).region := by
  intro inside
  obtain ⟨y, y_region, y_wall, y_off⟩ :=
    mem_closure_iff.mp x_mem _ (Blocks.isOpen_region _) inside
  have y_on := y_wall
  rw [device.open_Ω.frontier_eq] at y_on
  by_cases y_box : y ∈ boxRegion lattice.low lattice.high
  · exact y_on.2 ((is.mem_region_iff y_box).mp y_region)
  have y_closure := mem_closure_box.mp (closure_mono is.subset_box y_on.1)
  obtain ⟨⟨room, room_mem, y_room⟩, -⟩ := y_region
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
from one side at most, and at a port neither way along its axis. -/
private theorem keeps (faces : lattice.FacesOneWay ports solids) (x : ℝ³) :
    (∀ i, Keeps (lattice.blocks ports solids).region i true x ∨
      Keeps (lattice.blocks ports solids).region i false x) ∧
    ∀ port ∈ ports, x ∈ lattice.rectangle port →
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
  obtain ⟨one, two⟩ := faces _ (q_mem 0) _ (q_mem 1) _ (q_mem 2)
  rw [q_eq] at one two
  refine ⟨fun i => (one i).imp (near i true) (near i false), fun port port_mem x_mem up =>
    near _ up (two port port_mem (fun i => ?_) up)⟩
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

omit is in
/-- The way out of an open set crosses its boundary. -/
private theorem exists_mem_frontier {Ω : Set ℝ³} (open_Ω : IsOpen Ω) {z w : ℝ³} (z_mem : z ∈ Ω)
    (w_off : w ∉ Ω) : ∃ y ∈ segment ℝ z w, y ∈ frontier Ω := by
  by_contra! none
  rw [open_Ω.frontier_eq] at none
  have w_out : w ∉ closure Ω := fun w_mem => none w (right_mem_segment ℝ z w) ⟨w_mem, w_off⟩
  obtain ⟨y, -, y_mem, y_off⟩ := (convex_segment z w).isPreconnected Ω (closure Ω)ᶜ open_Ω
    isClosed_closure.isOpen_compl
    (fun y y_mem => or_iff_not_imp_left.mpr fun off closed => none y y_mem ⟨closed, off⟩)
    ⟨z, left_mem_segment ℝ z w, z_mem⟩ ⟨w, right_mem_segment ℝ z w, w_out⟩
  exact y_off (subset_closure y_mem)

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

/-- **The ports are flush**: each is a whole end of the fluid. -/
theorem flush (faces : lattice.FacesOneWay ports solids) (apart : ∀ n m, n ≠ m →
    Disjoint (lattice.opened ports n) (lattice.opened ports m)) :
    device.Flush (portAxis ports) fun n =>
      ports[n]?.elim 0 fun port => (lattice.level port : ℝ) where
  closed n := by
    rw [is.port_eq]
    refine IsCompact.inter_right ?_ isClosed_frontier
    unfold opened
    cases ports[n]? with
    | none => exact isCompact_empty
    | some port => exact lattice.isCompact_rectangle port
  apart n m ne := by
    rw [is.port_eq, is.port_eq]
    exact (apart n m ne).mono inter_subset_left inter_subset_left
  on n x x_mem := by
    obtain ⟨port, listed, x_rectangle, -⟩ := is.exists_port x_mem
    simpa [portAxis, listed] using apply_of_mem_rectangle x_rectangle
  across := is.liesAcross apart
  few := (Finset.finite_toSet (Finset.range ports.length)).subset fun n ⟨x, x_mem⟩ => by
    obtain ⟨port, listed, -⟩ := is.exists_port x_mem
    simpa using (List.getElem?_eq_some_iff.mp listed).1
  inward n := by
    cases listed : ports[n]? with
    | none =>
      refine ⟨1, one_ne_zero, eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_⟩
      obtain ⟨port, listed', -⟩ := is.exists_port x_mem
      simp [listed] at listed'
    | some port =>
    have axis_eq : portAxis ports n = port.side.axis := by simp [portAxis, listed]
    simp only [axis_eq, Option.elim_some]
    refine ⟨if port.side.upper then -1 else 1, by split_ifs <;> norm_num,
      eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_⟩
    obtain ⟨port', listed', x_rectangle, -⟩ := is.exists_port x_mem
    obtain rfl : port = port' := Option.some.inj (listed.symm.trans listed')
    have port_mem := List.mem_of_getElem? listed
    have through := (keeps faces x).2 port port_mem x_rectangle (!port.side.upper)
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
          ((is.mem_region_iff (is.subset_box z_mem)).mpr z_mem)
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

/-- **The walls of a chamber can be drawn off the fluid** if they face one way. -/
private theorem exists_drawsOff (faces : lattice.FacesOneWay ports solids) (apart : ∀ n m, n ≠ m →
    Disjoint (lattice.opened ports n) (lattice.opened ports m)) :
    ∃ ν, device.DrawsOff (portAxis ports) ν := by
  have flush := is.flush faces apart
  have bounded : Bornology.IsBounded device.Ω :=
    (isBounded_boxRegion _ _).subset is.subset_box
  exact Device.exists_drawsOff bounded flush.few flush.closed flush.on
    (Ω' := (lattice.blocks ports solids).region)
    (fun x x_mem => (is.mem_region_iff (is.subset_box x_mem)).mpr x_mem)
    (fun x x_mem => is.notMem_region x_mem) (fun x _ => (keeps faces x).1) fun n x x_mem up => by
      obtain ⟨port, listed, x_rectangle, -⟩ := is.exists_port x_mem
      have axis_eq : portAxis ports n = port.side.axis := by simp [portAxis, listed]
      rw [axis_eq]
      exact (keeps faces x).2 port (List.mem_of_getElem? listed) x_rectangle up

/-- **A chamber whose walls face one way is snug.** -/
theorem isSnug (faces : lattice.FacesOneWay ports solids) (apart : ∀ n m, n ≠ m →
    Disjoint (lattice.opened ports n) (lattice.opened ports m)) :
    device.IsSnug (portAxis ports) :=
  Device.isSnug_of_drawsOff (is.flush faces apart) (is.exists_drawsOff faces apart).choose_spec
    ((isBounded_boxRegion _ _).subset is.subset_box)

/-- **Test velocities come near every flow** through it. -/
theorem isApproached (faces : lattice.FacesOneWay ports solids) (apart : ∀ n m, n ≠ m →
    Disjoint (lattice.opened ports n) (lattice.opened ports m)) : device.IsApproached :=
  Device.isApproached_of_drawsOff (is.flush faces apart)
    (is.exists_drawsOff faces apart).choose_spec ((isBounded_boxRegion _ _).subset is.subset_box)

/-- **It is tight** as well. -/
theorem isTight (faces : lattice.FacesOneWay ports solids) (apart : ∀ n m, n ≠ m →
    Disjoint (lattice.opened ports n) (lattice.opened ports m)) : device.IsTight := by
  have flush := is.flush faces apart
  have bounded : Bornology.IsBounded device.Ω :=
    (isBounded_boxRegion _ _).subset is.subset_box
  obtain ⟨μ, draws⟩ := Device.exists_drawsIn bounded flush
    (Ω' := (lattice.blocks ports solids).region)
    (fun x x_mem => (is.mem_region_iff (is.subset_box x_mem)).mpr x_mem)
    (fun x x_mem => is.notMem_region x_mem) (fun x _ => (keeps faces x).1) fun n x x_mem up => by
      obtain ⟨port, listed, x_rectangle, -⟩ := is.exists_port x_mem
      have axis_eq : portAxis ports n = port.side.axis := by simp [portAxis, listed]
      rw [axis_eq]
      exact (keeps faces x).2 port (List.mem_of_getElem? listed) x_rectangle up
  refine Device.isTight_of_drawsIn draws bounded ?_
  have open_ports : ⋃ n, device.port n = ⋃ n ∈ flush.busy, device.port n := by
    refine subset_antisymm (iUnion_subset fun n x x_mem => ?_)
      (iUnion₂_subset fun n _ => subset_iUnion _ n)
    refine mem_biUnion (?_ : n ∈ flush.busy) x_mem
    by_contra shut
    simp [flush.port_eq_empty shut] at x_mem
  rw [open_ports]
  exact isClosed_biUnion_finset fun n _ => (flush.closed n).isClosed

end IsChamber

end Document.Lattice

/-! ### The device of a document -/

namespace Document.Shape

variable {names : Vocabulary}

/-- **The walls of a chamber face one way**, and its ports are as wide as the channels that they
end. No round wall may block signals. -/
def facesOneWay : Shape names → Bool
  | .chamber walls (some lattice) blocks ports =>
    (Wall.allSolids (if blocks then walls else [])).any fun solids =>
      decide (lattice.FacesOneWay ports solids)
  | _ => false

/-- **The axes across which the ports lie.** -/
def portAxes (shape : Shape names) : ℕ → Fin 3 := portAxis shape.ports

end Document.Shape

namespace Model

variable {model : Model}

/-- Such a chamber is made of blocks, and no two of its ports meet. -/
private theorem exists_isChamber (sound : model.opensApart)
    (faces : model.environment.device.facesOneWay) :
    ∃ (lattice : Lattice) (ports : List (Port model.names)) (solids : List Block),
      lattice.IsChamber ports solids model.device ∧ lattice.FacesOneWay ports solids ∧
        (∀ n m, n ≠ m → Disjoint (lattice.opened ports n) (lattice.opened ports m)) ∧
          portAxis ports = model.environment.device.portAxes := by
  suffices ∀ (shape : Shape model.names) (tanks : Reservoirs shape.region.device.port),
      (∀ walls lattice blocks ports, shape = .chamber walls (some lattice) blocks ports →
        ports.Pairwise (lattice.areApart · ·)) → shape.facesOneWay →
          ∃ (lattice : Lattice) (ports : List (Port model.names)) (solids : List Block),
            lattice.IsChamber ports solids (shape.region.device.withReservoirs tanks) ∧
              lattice.FacesOneWay ports solids ∧
                (∀ n m, n ≠ m → Disjoint (lattice.opened ports n) (lattice.opened ports m)) ∧
                  portAxis ports = shape.portAxes from
    this _ model.tanks (pairwise_areApart sound) faces
  intro shape tanks apart faces
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    obtain ⟨solids, solids_eq, faces⟩ := (Option.any_eq_true _ _).mp faces
    obtain ⟨Ω_eq, port_eq, n_eq⟩ := Wall.cutAll_eq (device := (lattice.region ports).device)
      (if blocks then walls else []) solids_eq
    refine ⟨lattice, ports, solids, ⟨Ω_eq, port_eq, n_eq⟩, of_decide_eq_true faces,
      fun n m ne => ?_, rfl⟩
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
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. => simp [Shape.facesOneWay] at faces

/-- Such a chamber is bounded. -/
theorem isBounded_of_facesOneWay (faces : model.environment.device.facesOneWay) :
    Bornology.IsBounded model.device.Ω := by
  change Bornology.IsBounded model.environment.device.region.device.Ω
  cases shape : model.environment.device with
  | chamber walls lattice blocks ports =>
    cases lattice with
    | none => simp [shape, Shape.facesOneWay] at faces
    | some lattice =>
      exact (isBounded_boxRegion lattice.low lattice.high).subset (Wall.cutAll_subset _)
  | substrate | layout | dish => simp [shape, Shape.facesOneWay] at faces

/-- **The chamber of a document is snug** if its walls face one way. -/
theorem isSnug_device (sound : model.opensApart)
    (faces : model.environment.device.facesOneWay) :
    model.device.IsSnug model.environment.device.portAxes := by
  obtain ⟨lattice, ports, solids, is, faces, apart, axes_eq⟩ := exists_isChamber sound faces
  exact axes_eq ▸ is.isSnug faces apart

/-- **Test velocities come near every flow** through it, so that the shallow solver converges. -/
theorem isApproached_device (sound : model.opensApart)
    (faces : model.environment.device.facesOneWay) : model.device.IsApproached := by
  obtain ⟨lattice, ports, solids, is, faces, apart, -⟩ := exists_isChamber sound faces
  exact is.isApproached faces apart

/-- **It is tight** as well, so that a signal may be found by its balance alone. -/
theorem isTight_device (sound : model.opensApart)
    (faces : model.environment.device.facesOneWay) : model.device.IsTight := by
  obtain ⟨lattice, ports, solids, is, faces, apart, -⟩ := exists_isChamber sound faces
  exact is.isTight faces apart

/-- **Its ports lie across their axes.** -/
theorem liesAcross_device (sound : model.opensApart)
    (faces : model.environment.device.facesOneWay) :
    model.device.LiesAcross model.environment.device.portAxes := by
  obtain ⟨lattice, ports, solids, is, -, apart, axes_eq⟩ := exists_isChamber sound faces
  exact axes_eq ▸ is.liesAcross apart

end Model

end MicroSimulator

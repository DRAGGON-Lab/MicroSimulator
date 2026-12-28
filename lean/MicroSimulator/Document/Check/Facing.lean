module

public import MicroSimulator.Document.Check.Passage /- Lattice.bottom, top, opening -/
public import MicroSimulator.Flow.Stokes.Blocks /- Block, Blocks -/

/-!
# Walls that face one way

A device is compared with a grid that is laid over it, and for this some direction has to lead out
of the fluid at each place of a wall, as `Convergence.Snug` proves from what is decided here. That
fails where walls touch without overlapping. Between two blocks that meet in an edge, or a pillar
and the wall that it touches in a line, the least change of either opens a way for the fluid or
closes it.

`Shape.facesOneWay` decides by comparing rational numbers that a device has no such place. The fluid
of a chamber is a box without boxes and cylinders. Without the cylinders it is a region made of
`Blocks`, and at each corner of these moving along an axis may lead into the fluid from one side at
most. A cylinder may be sunk into a block or into one other cylinder, `Round.Stands` and
`Round.Crosses`. The places where its side meets that of a block have coordinates that need not be
rational. Only where such a place is a corner of the blocks, or the side touches a block without
crossing it, can it fail to have a direction, and there the coordinates are.

A port is as wide as the channel that it ends, `Lattice.IsStraight`, or it stands in a frame,
`Lattice.HasFrame`. Seen along the axis of the port, the fluid right before it is then a region of
blocks as well, `Lattice.across`, and moving outward from an edge of the port leads into no fluid.
No cylinder reaches a port.
-/

@[expose] public section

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

end Block

/-! ### Cylinders -/

/-- **A cylinder** about the third axis. -/
structure Round where
  /-- its middle -/
  center : Fin 3 → ℚ
  /-- how far its side is from the axis -/
  radius : Positive
  /-- how far its ends are from the middle -/
  half : Positive
  /-- whether the fluid is within its side, or around it -/
  holds : Bool
  deriving DecidableEq

namespace Round

variable (round two : Round) (blocks : Blocks)

/-- **The blocks with the middle of the cylinder** among their corners. An empty room marks it. -/
def among : Blocks :=
  ⟨⟨fun i => some (round.center i), fun i => some (round.center i)⟩ :: blocks.rooms, blocks.solids⟩

/-- **Whether moving up an axis leads into the body** of the cylinder, from a place on its side with
the coordinate `c`. The body of one that holds the fluid is what is beyond its side. -/
def inward (i : Fin 3) (c : ℚ) : Bool := decide (c < round.center i) != round.holds

/-- **The side of the cylinder has a way into its body** that leads into no fluid, at each corner of
the blocks that is on the side. Elsewhere on the side there is one, since the walls leave one of the
axes free there. -/
def Grips : Prop :=
  ∀ a ∈ (round.among blocks).cuts 0, ∀ b ∈ (round.among blocks).cuts 1,
    (a - round.center 0) ^ 2 + (b - round.center 1) ^ 2 = round.radius.1 ^ 2 →
      ∀ c ∈ (round.among blocks).cuts 2, ∃ i, i ≠ 2 ∧ ![a, b, c] i ≠ round.center i ∧
        (round.among blocks).KeepsAt ![a, b, c] i (round.inward i (![a, b, c] i))

instance : Decidable (round.Grips blocks) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- The height at which a pillar ends, above or below. -/
def tip (up : Bool) : ℚ :=
  if up then round.center 2 + round.half else round.center 2 - round.half

/-- **An end of a pillar is past the fluid, or has a way into the pillar** that leads into no
fluid. -/
def Ends (up : Bool) : Prop :=
  (∀ room ∈ blocks.rooms, if up then ∃ c ∈ room.high 2, c ≤ round.tip up
    else ∃ c ∈ room.low 2, round.tip up ≤ c) ∨
      ∀ a ∈ (round.among blocks).cuts 0, ∀ b ∈ (round.among blocks).cuts 1,
        (round.among blocks).KeepsAt ![a, b, round.tip up] 2 (!up)

instance (up : Bool) : Decidable (round.Ends blocks up) := by
  unfold Ends
  infer_instance

/-- **The cylinder stands among blocks** such that at each place of it some direction leads out of
the fluid. It may be sunk into a wall, but not touch it in a line. -/
def Stands : Prop := round.Grips blocks ∧ (round.holds ∨ ∀ up, round.Ends blocks up)

instance : Decidable (round.Stands blocks) := inferInstanceAs (Decidable (_ ∧ _))

/-- **No place with the coordinate `c` is on the sides of both cylinders.** The two circles leave
one number for the other coordinate, unless their middles share it, and none beyond the first. -/
def Skips (i : Fin 3) (c : ℚ) : Prop :=
  let j : Fin 3 := if i = 0 then 1 else 0
  let left := round.radius.1 ^ 2 - (c - round.center i) ^ 2
  let left' := two.radius.1 ^ 2 - (c - two.center i) ^ 2
  left < 0 ∨ if round.center j = two.center j then left ≠ left'
  else ((left - left' - round.center j ^ 2 + two.center j ^ 2) /
    (2 * (two.center j - round.center j)) - round.center j) ^ 2 ≠ left

instance (i : Fin 3) (c : ℚ) : Decidable (round.Skips two i c) := by
  unfold Skips
  infer_instance

/-- **Two cylinders that cross**: their sides meet at an angle and away from the sides of the
blocks, and neither ends where the other begins. -/
def Crosses : Prop :=
  (∀ i, i ≠ 2 → ∀ c ∈ blocks.cuts i, round.Skips two i c) ∧
    (round.center 0 - two.center 0) ^ 2 + (round.center 1 - two.center 1) ^ 2 ≠
      (if round.holds = two.holds then round.radius.1 + two.radius
        else round.radius.1 - two.radius) ^ 2 ∧
      ∀ up, round.tip up ≠ two.tip (!up)

instance : Decidable (round.Crosses two blocks) := inferInstanceAs (Decidable (_ ∧ _))

/-- **Two cylinders whose bodies do not touch**, at most one of which holds the fluid. -/
def Apart (one two : Round) : Prop :=
  let gap := (one.center 0 - two.center 0) ^ 2 + (one.center 1 - two.center 1) ^ 2
  match one.holds, two.holds with
  | false, false => (one.radius + two.radius : ℚ) ^ 2 < gap ∨
      (one.half + two.half : ℚ) < |one.center 2 - two.center 2|
  | true, false => two.radius.1 < one.radius.1 ∧ gap < (one.radius - two.radius : ℚ) ^ 2
  | false, true => one.radius.1 < two.radius.1 ∧ gap < (two.radius - one.radius : ℚ) ^ 2
  | true, true => False

instance (one two : Round) : Decidable (one.Apart two) := by
  unfold Apart
  dsimp only
  split <;> infer_instance

/-- **A cylinder whose body a box does not reach**: a pillar that is beside the box, or a cylinder
that holds the fluid and all of the box. -/
def Misses (low high : Fin 3 → ℚ) : Prop :=
  if round.holds then ∀ a ∈ [low 0, high 0], ∀ b ∈ [low 1, high 1],
    (a - round.center 0) ^ 2 + (b - round.center 1) ^ 2 < round.radius.1 ^ 2
  else ∃ i, high i < round.center i - (if i = 2 then round.half else round.radius) ∨
    (round.center i + if i = 2 then round.half else round.radius) < low i

instance (low high : Fin 3 → ℚ) : Decidable (round.Misses low high) := by
  unfold Misses
  infer_instance

end Round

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

/-- **The cylinders stand well**: each among the blocks, and any two apart or across each other, but
no three together. -/
def StandWell (ports : List (Port names)) (solids : List Block) (rounds : List Round) : Prop :=
  ∀ one ∈ rounds, one.Stands (lattice.blocks ports solids) ∧ ∀ two ∈ rounds, one ≠ two →
    one.Apart two ∨ one.Crosses two (lattice.blocks ports solids) ∧
      ∀ three ∈ rounds, three ≠ one → three ≠ two → one.Apart three ∨ two.Apart three

instance (ports : List (Port names)) (solids : List Block) (rounds : List Round) :
    Decidable (lattice.StandWell ports solids rounds) := by
  unfold StandWell
  infer_instance

/-- The number at which a port stands along its axis. -/
def level (port : Port names) : ℚ :=
  if port.side.upper then lattice.top port.side.axis else lattice.bottom port.side.axis

/-- **The fluid goes straight through a port**, at the corners of the blocks, and no cylinder
reaches it. -/
def IsStraight (ports : List (Port names)) (solids : List Block) (rounds : List Round)
    (port : Port names) : Prop :=
  (∀ a ∈ (lattice.blocks ports solids).cuts 0, ∀ b ∈ (lattice.blocks ports solids).cuts 1,
    ∀ c ∈ (lattice.blocks ports solids).cuts 2,
      (∀ i, (lattice.clip port i).1 ≤ ![a, b, c] i ∧ ![a, b, c] i ≤ (lattice.clip port i).2) →
        ∀ up, (lattice.blocks ports solids).KeepsAt ![a, b, c] port.side.axis up) ∧
    ∀ round ∈ rounds, round.Misses (fun i => (lattice.clip port i).1)
      fun i => (lattice.clip port i).2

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
      ∀ round ∈ rounds, round.Misses (fun i => (lattice.clip port i).1)
        fun i => (lattice.clip port i).2

instance (ports : List (Port names)) (solids : List Block) (rounds : List Round)
    (port : Port names) : Decidable (lattice.HasFrame ports solids rounds port) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Document.Lattice

/-! ### The device of a document -/

namespace Document.Shape

variable {names : Vocabulary}

/-- **The walls of a device face one way**, and its cylinders stand well. Each of its ports is as
wide as the channel that it ends, or it stands in a frame that no cylinder reaches. -/
def facesOneWay : Shape names → Bool
  | .chamber walls (some lattice) blocks ports =>
    let walls := if blocks then walls else []
    let solids := walls.flatMap Wall.solids
    let rounds := walls.flatMap Wall.rounds
    decide (lattice.FacesOneWay ports solids ∧ lattice.StandWell ports solids rounds ∧
      ∀ port ∈ ports, lattice.IsStraight ports solids rounds port ∨
        lattice.HasFrame ports solids rounds port)
  | .dish .. => true
  | _ => false

end Document.Shape

end MicroSimulator

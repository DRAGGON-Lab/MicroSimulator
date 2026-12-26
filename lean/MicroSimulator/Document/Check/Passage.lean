module

public import MicroSimulator.Document.Format.Model /- Lattice, Wall, Port -/
public import Std.Data.TreeSet.Basic /- TreeSet -/

/-!
# Whether fluid gets through a chamber

Where walls stand in a chamber, a port can only carry the speed that it states if there is a way
from it to one that holds a pressure. This module looks for one.

The fluid of a chamber lies in a *gap*. It stands on one floor, and walls hang from the ceiling,
some down to the floor and others to a height above it, `Wall.hangs`. So the fluid over each place
has a depth, and `Lattice.lowest` is the least that it has anywhere.

The search divides the chamber into *columns*, one for each site of the lattice seen from above,
that reach from the floor to the height `lowest`. A column is *free* if it touches no wall. A *way*
is a list of free columns, each beside the next with no wall between them, of which the first has a
face in the one port and the last in the other, `Lattice.meets`.

`Lattice.search` finds a way if there is one, and nothing is proved of it. `Lattice.isWay` checks
what it found, and only that has to be right. So a way that passes is one, while fluid may get
through a gap that is narrower than a column with none being found.
-/

@[expose] public section

namespace MicroSimulator.Document

/-- **The columns of a chamber**, by the numbers of their sites along `x` and `y`. -/
abbrev Column := ℕ × ℕ

namespace Lattice

variable (lattice : Lattice)

/-- The lower corner of the box that the sites fill. -/
def bottom (axis : Fin 3) : ℚ := lattice.origin axis - lattice.spacing axis / 2

/-- The upper corner of the box. -/
def top (axis : Fin 3) : ℚ :=
  lattice.bottom axis + (lattice.shape axis : ℕ) * lattice.spacing axis

/-- **The gap between floor and ceiling**: the height of the lattice, or what is left of it by the
boxes and cylinders that hold cells. -/
def gap (walls : List Wall) : ℚ × ℚ :=
  walls.foldr (fun wall left => match wall with
    | .box center half true => (max left.1 (center 2 - half 2), min left.2 (center 2 + half 2))
    | .cylinder center _ half true => (max left.1 (center 2 - half), min left.2 (center 2 + half))
    | _ => left) (lattice.bottom 2, lattice.top 2)

/-- **The depth of the gap** where nothing hangs into it, or one if there is no gap. -/
def depth (walls : List Wall) : Positive :=
  if wide : (lattice.gap walls).1 < (lattice.gap walls).2 then
    ⟨(lattice.gap walls).2 - (lattice.gap walls).1, sub_pos.mpr wide⟩
  else ⟨1, one_pos⟩

/-- The lower corner of a column of the height `gap`. -/
def lower (gap : ℚ × ℚ) (column : Column) : Fin 3 → ℚ :=
  ![lattice.bottom 0 + column.1 * lattice.spacing 0,
    lattice.bottom 1 + column.2 * lattice.spacing 1, gap.1]

/-- Its upper corner. -/
def upper (gap : ℚ × ℚ) (column : Column) : Fin 3 → ℚ :=
  ![lattice.bottom 0 + (column.1 + 1) * lattice.spacing 0,
    lattice.bottom 1 + (column.2 + 1) * lattice.spacing 1, gap.2]

end Lattice

/-- **A wall spares a box** with the lower corner `a` and the upper corner `b`: it takes none of it
from the fluid. -/
def Wall.spares (a b : Fin 3 → ℚ) : Wall → Bool
  | .plane .. | .sphere .. => true
  | .box center half true => decide (∀ i, center i - half i ≤ a i ∧ b i ≤ center i + half i)
  | .box center half false => decide (∃ i, b i ≤ center i - half i ∨ center i + half i ≤ a i)
  | .cylinder center radius half true =>
    decide (center 2 - half ≤ a 2 ∧ b 2 ≤ center 2 + half ∧
      max |a 0 - center 0| |b 0 - center 0| ^ 2 + max |a 1 - center 1| |b 1 - center 1| ^ 2 <
        (radius : ℚ) ^ 2)
  | .cylinder center radius half false =>
    decide (b 2 ≤ center 2 - half ∨ center 2 + half ≤ a 2 ∨
      (radius : ℚ) ^ 2 < max 0 (max (a 0 - center 0) (center 0 - b 0)) ^ 2 +
        max 0 (max (a 1 - center 1) (center 1 - b 1)) ^ 2)

/-- **A wall hangs from the ceiling of a gap**, if it is one that keeps out the fluid, so that what
it leaves stands on the floor. -/
def Wall.hangs (gap : ℚ × ℚ) : Wall → Bool
  | .box center half false => decide (gap.2 ≤ center 2 + half 2)
  | .cylinder center _ half false => decide (gap.2 ≤ center 2 + half)
  | _ => true

/-- A height above the floor of a gap, if it is one. -/
def above (gap : ℚ × ℚ) (z : ℚ) : Option Positive :=
  if over : gap.1 < z then some ⟨z - gap.1, sub_pos.mpr over⟩ else none

/-- **What a wall that hangs into a gap leaves below it**, if it does not reach the floor. -/
def Wall.clearance (gap : ℚ × ℚ) : Wall → Option Positive
  | .box center half false => above gap (center 2 - half 2)
  | .cylinder center _ half false => above gap (center 2 - half)
  | _ => none

namespace Lattice

variable (lattice : Lattice) (walls : List Wall)

/-- **The least depth of the fluid** anywhere in the gap. -/
def lowest : Positive :=
  walls.foldr (fun wall least => (wall.clearance (lattice.gap walls)).elim least (min · least))
    (lattice.depth walls)

/-- **The layer above the floor** that is as high as the fluid is anywhere. -/
def layer : ℚ × ℚ := ((lattice.gap walls).1, (lattice.gap walls).1 + lattice.lowest walls)

/-- **There is only fluid from one column to another**: both are of the chamber, and no wall touches
the box that they span. -/
def isClear (column next : Column) : Bool :=
  let gap := lattice.layer walls
  [column, next].all (fun one => decide (one.1 < lattice.shape 0 ∧ one.2 < lattice.shape 1)) &&
    walls.all (·.spares (fun i => min (lattice.lower gap column i) (lattice.lower gap next i))
      fun i => max (lattice.upper gap column i) (lattice.upper gap next i))

/-- **A column is free** if it is one of the chamber and touches no wall. -/
def isFree (column : Column) : Bool := lattice.isClear walls column column

/-- **Two columns lie side by side.** -/
def isBeside (column next : Column) : Bool :=
  next = (column.1 + 1, column.2) || column = (next.1 + 1, next.2) ||
    next = (column.1, column.2 + 1) || column = (next.1, next.2 + 1)

/-! ### Ports -/

variable {names : Vocabulary}

/-- **The rectangle that a port opens**, by its extent along each axis. Along the axis across which
its side lies that is one coordinate. It reaches from the floor to the ceiling. -/
def opening (port : Port names) (axis : Fin 3) : ℚ × ℚ :=
  if axis = port.side.axis then
    if port.side.upper then (lattice.top axis, lattice.top axis)
    else (lattice.bottom axis, lattice.bottom axis)
  else if axis = 2 then (lattice.bottom axis, lattice.top axis)
  else port.span.getD (lattice.bottom axis, lattice.top axis)

/-- **Two ports do not touch**: along some axis one ends before the other begins. -/
def areApart (port other : Port names) : Bool :=
  decide (∃ axis, (lattice.opening port axis).2 < (lattice.opening other axis).1 ∨
    (lattice.opening other axis).2 < (lattice.opening port axis).1)

/-- **A column meets a port** if the whole of one of its faces lies in it. -/
def meets (port : Port names) (column : Column) : Bool :=
  let low := lattice.lower (lattice.layer walls) column
  let high := lattice.upper (lattice.layer walls) column
  let opening := lattice.opening port
  let axis := port.side.axis
  decide ((if port.side.upper then high axis = lattice.top axis
      else low axis = lattice.bottom axis) ∧
    ∀ i, i ≠ axis → (opening i).1 ≤ low i ∧ high i ≤ (opening i).2)

/-- **What is left of a way** to a port, from a column on. -/
def isRest (goal : Port names) : Column → List Column → Bool
  | column, [] => lattice.isFree walls column && lattice.meets walls goal column
  | column, next :: rest => lattice.isClear walls column next && isBeside column next &&
      isRest goal next rest

/-- **A way through a chamber** from one port to another: free columns side by
side. -/
def isWay (start goal : Port names) : List Column → Bool
  | [] => false
  | column :: rest => decide ((lattice.gap walls).1 < (lattice.gap walls).2) &&
      lattice.isFree walls column && lattice.meets walls start column &&
        lattice.isRest walls goal column rest

/-- **A set of columns.** -/
abbrev Columns : Type :=
  Std.TreeSet Column (compareLex (compareOn Prod.fst) (compareOn Prod.snd))

/-- **The search for a way.** It goes out from the goal, one column farther at each step, and keeps
for every column it meets the way back. -/
def search (start goal : Port names) : List Column :=
  let isNew (seen : Columns) (column : Column) : Bool :=
    !seen.contains column && lattice.isFree walls column
  let axis := goal.side.axis
  let first := (List.range (lattice.shape (if axis = 0 then 1 else 0))).filterMap fun n =>
    let last := if goal.side.upper then (lattice.shape axis : ℕ) - 1 else 0
    let column := if axis = 0 then (last, n) else (n, last)
    if lattice.isFree walls column && lattice.meets walls goal column then some [column] else none
  go isNew (lattice.shape 0 * lattice.shape 1) first (Std.TreeSet.ofList first.flatten _)
where
  /-- The search, for at most `steps` steps, from the ways that reach farthest. -/
  go (isNew : Columns → Column → Bool) :
      ℕ → List (List Column) → Columns → List Column
    | 0, _, _ => []
    | steps + 1, ways, seen =>
      match ways.find? (fun way => way.head?.any (lattice.meets walls start)) with
      | some way => way
      | none =>
        let (farther, seen) := ways.foldl (fun (farther, seen) way =>
          match way with
          | [] => (farther, seen)
          | (m, n) :: _ => [(m + 1, n), (m - 1, n), (m, n + 1), (m, n - 1)].foldl
              (fun (farther, seen) column => if isNew seen column then
                ((column :: way) :: farther, seen.insert column) else (farther, seen))
              (farther, seen)) ([], seen)
        if farther.isEmpty then [] else go isNew steps farther seen

/-- **Fluid gets through** from one port to another. -/
def letsThrough (start goal : Port names) : Bool :=
  lattice.isWay walls start goal (lattice.search walls start goal)

end Lattice

namespace Shape

variable {names : Vocabulary}

/-- **The walls that keep out the fluid**, and with it the signals. -/
def solid : Shape names → List Wall
  | .chamber walls _ blocks _ => if blocks then walls else []
  | _ => []

/-- **The fluid of a device has one depth over each place.** Where a chamber has ports, the walls in
the way of the fluid hang from the ceiling of the gap. A shallow flow goes by this depth. -/
def hasDepth (shape : Shape names) : Bool :=
  match shape with
  | .chamber _ (some lattice) _ ports =>
    let gap := lattice.gap shape.solid
    ports.isEmpty || (decide (gap.1 < gap.2) && shape.solid.all (·.hangs gap))
  | _ => true

/-- **Fluid gets through a device**: from a port that states a speed there is a way to one that
holds a pressure. -/
def hasWays (shape : Shape names) : Bool :=
  match shape with
  | .chamber _ (some lattice) _ ports =>
    ports.all fun port => !port.statesSpeed ||
      ports.any fun goal => !goal.statesSpeed && lattice.letsThrough shape.solid port goal
  | _ => true

end Shape

end MicroSimulator.Document

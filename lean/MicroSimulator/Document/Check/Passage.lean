module

public import MicroSimulator.Document.Format.Model /- Lattice, Wall, Port -/
public import Std.Data.HashSet.Basic /- HashSet -/

/-!
# Whether fluid gets through a chamber

Where walls stand in a channel, a port can only carry the speed that it states if there is a way
from it to the port at the other end. This module looks for one.

It divides the channel into *columns*, one for each site of the lattice seen from above, that reach
from the floor of the gap to its ceiling. A column is *free* if it touches no wall. A *way* is a
list of free columns, each beside the next, from one end of the channel to the other.

`Lattice.search` finds a way if there is one, and nothing is proved of it. `Lattice.isWay` checks
what it found, and only that has to be right. So a way that passes is one, while fluid may get
through a gap that is narrower than a column with none being found.
-/

@[expose] public section

namespace MicroSimulator.Document

/-- **The columns of a channel**, by the numbers of their sites along `x` and `y`. -/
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

/-- **An interval lies within a span** that is given by its center and half its length. -/
def spans (center : ℚ) (half : Positive) (a b : ℚ) : Bool :=
  decide (center - half ≤ a ∧ b ≤ center + half)

/-- **A wall leaves all of a lattice to the signals**, where walls block them. Flat walls and
spheres never block a signal. A box that holds cells blocks what lies outside of it, which is
nothing where it holds the lattice. -/
def Wall.leaves (lattice : Lattice) : Wall → Bool
  | .plane .. | .sphere .. => true
  | .box center half true =>
    decide (∀ axis, spans (center axis) (half axis) (lattice.bottom axis) (lattice.top axis))
  | .box _ _ false | .cylinder .. => false

/-- **A wall stands from the floor of a gap to its ceiling**, so that what it leaves has one depth
everywhere. -/
def Wall.stands (gap : ℚ × ℚ) : Wall → Bool
  | .plane .. | .sphere .. => true
  | .box center half _ => spans (center 2) (half 2) gap.1 gap.2
  | .cylinder center _ half _ => spans (center 2) half gap.1 gap.2

namespace Lattice

variable (lattice : Lattice) (walls : List Wall)

/-- **A column is free** if it is one of the channel and touches no wall. -/
def isFree (column : Column) : Bool :=
  decide (column.1 < lattice.shape 0) && decide (column.2 < lattice.shape 1) &&
    walls.all (·.spares (lattice.lower (lattice.gap walls) column)
      (lattice.upper (lattice.gap walls) column))

/-- **Two columns lie side by side.** -/
def isBeside (column next : Column) : Bool :=
  next = (column.1 + 1, column.2) || column = (next.1 + 1, next.2) ||
    next = (column.1, column.2 + 1) || column = (next.1, next.2 + 1)

/-- The number of a column along an axis of the plane. -/
def number (axis : Fin 3) (column : Column) : ℕ := if axis = 0 then column.1 else column.2

/-- **What is left of a way** to the far end of the channel, from a column on. -/
def isRest (axis : Fin 3) : Column → List Column → Bool
  | column, [] => lattice.isFree walls column &&
      decide (number axis column + 1 = lattice.shape axis)
  | column, next :: rest => lattice.isFree walls column && isBeside column next &&
      isRest axis next rest

/-- **A way through a channel** along an axis: free columns side by side, from one end to the
other. -/
def isWay (axis : Fin 3) : List Column → Bool
  | [] => false
  | column :: rest => axis ≠ 2 && decide ((lattice.gap walls).1 < (lattice.gap walls).2) &&
      number axis column = 0 && lattice.isRest walls axis column rest

/-- **The search for a way.** It goes out from the far end of the channel, one column farther at
each step, and keeps for every column it meets the way back. -/
def search (axis : Fin 3) : List Column :=
  let isNew (seen : Std.HashSet Column) (column : Column) : Bool :=
    !seen.contains column && lattice.isFree walls column
  let start := (List.range (lattice.shape (if axis = 0 then 1 else 0))).filterMap fun n =>
    let last := (lattice.shape axis : ℕ) - 1
    let column := if axis = 0 then (last, n) else (n, last)
    if lattice.isFree walls column then some [column] else none
  go isNew (lattice.shape 0 * lattice.shape 1) start (.ofList (start.flatten))
where
  /-- The search, for at most `steps` steps, from the ways that reach farthest. -/
  go (isNew : Std.HashSet Column → Column → Bool) :
      ℕ → List (List Column) → Std.HashSet Column → List Column
    | 0, _, _ => []
    | steps + 1, ways, seen =>
      match ways.find? (fun way => way.head?.any (number axis · = 0)) with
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

/-- **Fluid gets through** along an axis. -/
def letsThrough (axis : Fin 3) : Bool :=
  lattice.isWay walls axis (lattice.search walls axis)

end Lattice

namespace Shape

variable {names : Vocabulary}

/-- **No wall stands in the way of the fluid**: where a device has ports, walls that block signals
leave all of its lattice. -/
def isClear : Shape names → Bool
  | .chamber walls (some lattice) blocks ports =>
    !blocks || ports.isEmpty || walls.all (·.leaves lattice)
  | _ => true

/-- **The fluid of a device flows in a gap of one depth.** Where walls stand in its way, they reach
from the floor of the gap to its ceiling, and from a port that states a speed there is a way to the
other end. -/
def isEven (shape : Shape names) : Bool :=
  shape.isClear || match shape with
    | .chamber walls (some lattice) _ ports =>
      let gap := lattice.gap walls
      decide (gap.1 < gap.2) && walls.all (·.stands gap) &&
        ports.all fun port => !port.statesSpeed || lattice.letsThrough walls port.side.axis
    | _ => false

end Shape

end MicroSimulator.Document

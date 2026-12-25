module

public import MicroSimulator.Document.Format.Model /- Shape, Wall, Lattice -/

/-!
# A layout as a chamber

A layout draws the fluid of a device as boxes on a common floor, and everything else in its window
is solid. It says the same as a chamber that states its walls:

* a floor, and a ceiling at the height of the tallest box,
* the box of the window, which holds the cells,
* a block wherever the fluid does not reach the ceiling, which keeps cells out and which signals do
  not pass. It hangs from the ceiling down to the tallest box there, or to the floor where no fluid
  is drawn.

`Shape.written` writes a layout out as that chamber, and the laws of a layout are those of the
chamber. The engine builds the same walls.

The edges of the boxes divide the window into rectangles, each with one height of fluid. Those lower
than the ceiling that lie side by side along `x` at one height join into a *run*, and runs that
repeat along `y` into a *block*. Blocks stand proud of the floor, the ceiling, and the sides of the
window by the thickness of its walls, so that a cell pressed into one leaves it by the face through
which it came.

Whether the flow of a layout is resolved over the depth, `Shape.resolvesFlow`, is a matter of the
fluid and not of its walls.
-/

@[expose] public section

namespace MicroSimulator.Document

/-- **A box of fluid** by its lower and its upper corner. -/
abbrev Drawn := (Fin 3 → ℚ) × (Fin 3 → ℚ)

namespace Layout

variable (boxes : List Drawn)

/-- **The edges of the boxes along an axis**, in order, with those of a window of the length
`size`. -/
def edges (axis : Fin 3) (size : ℚ) : List ℚ :=
  ((0 :: size :: boxes.flatMap fun box => [box.1 axis, box.2 axis]).mergeSort (· ≤ ·)).dedup

/-- The intervals between one edge and the next. -/
def between (edges : List ℚ) : List (ℚ × ℚ) := edges.zip edges.tail

/-- **How high the fluid is drawn** over a point of the floor: up to the top of the tallest box
there, or not at all. -/
def heightAt (x y : ℚ) : ℚ :=
  boxes.foldr (fun box height =>
    if box.1 0 < x ∧ x < box.2 0 ∧ box.1 1 < y ∧ y < box.2 1 then max (box.2 2) height
    else height) 0

/-- The height of the tallest box. -/
def tallest : ℚ := boxes.foldr (fun box height => max (box.2 2) height) 0

/-- The middle of an interval. -/
def middle (interval : ℚ × ℚ) : ℚ := (interval.1 + interval.2) / 2

/-- **The runs of a row**, each an interval with the height of the fluid there: the intervals where
the fluid does not reach the ceiling, those side by side at one height joined into one. -/
def runs (columns : List (ℚ × ℚ)) (y : ℚ) : List ((ℚ × ℚ) × ℚ) :=
  columns.foldr (fun column rest =>
    let height := heightAt boxes (middle column) y
    if height = tallest boxes then rest
    else match rest with
      | next :: others =>
        if next.1.1 = column.2 ∧ next.2 = height then ((column.1, next.1.2), height) :: others
        else (column, height) :: next :: others
      | [] => [(column, height)]) []

/-- **The blocks of a window**, each by its span along `x`, the height of the fluid below it, and
its span along `y`: runs that repeat from row to row, joined into one. -/
def blocks (size : Fin 2 → ℚ) : List (((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) :=
  (between (edges boxes 1 (size 1))).foldr (fun row rest =>
    let runs := runs boxes (between (edges boxes 0 (size 0))) (middle row)
    let continues (block : ((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) := runs.contains block.1 && block.2.1 = row.2
    runs.map (fun run => match rest.find? fun block => block.1 = run && continues block with
      | some block => (run, (row.1, block.2.2))
      | none => (run, row)) ++ rest.filter (!continues ·)) []

/-- **A wall between two corners**, if the first is below the second. -/
def wall (low high : Fin 3 → ℚ) (holdsCells : Bool) : Option Wall :=
  if ordered : ∀ i, low i < high i then
    some (.box (fun i => (low i + high i) / 2)
      (fun i => ⟨(high i - low i) / 2, half_pos (sub_pos.mpr (ordered i))⟩) holdsCells)
  else none

/-- **The walls around the fluid** of a layout whose tallest box has the height `H`. -/
def walls (size : Fin 2 → ℚ) (thickness H : ℚ) : Option (List Wall) := do
  let proud (length : ℚ) (span : ℚ × ℚ) : ℚ × ℚ :=
    (if span.1 = 0 then -thickness else span.1,
      if span.2 = length then length + thickness else span.2)
  let solid ← (blocks boxes size).mapM fun ((run, height), rows) =>
    let x := proud (size 0) run
    let y := proud (size 1) rows
    wall ![x.1, y.1, if height = 0 then -thickness else height] ![x.2, y.2, H + thickness] false
  let window ← wall 0 ![size 0, size 1, H] true
  return .plane 0 ![0, 0, 1] :: .plane ![0, 0, H] ![0, 0, -1] :: solid ++ [window]

/-- The greatest number of which two are whole multiples. -/
def commonStep (a b : ℚ) : ℚ :=
  mkRat (Nat.gcd (a.num.natAbs * b.den) (b.num.natAbs * a.den)) (a.den * b.den)

variable {names : Vocabulary}

/-- **The fluid that lies against a side** of a window, as intervals along the side. -/
def beside (size : Fin 2 → ℚ) (side : Side) : List (ℚ × ℚ) :=
  boxes.filterMap fun box =>
    let along : Fin 3 := if side.axis = 0 then 1 else 0
    let there := if side.upper then box.2 side.axis = (if side.axis = 0 then size 0 else size 1)
      else box.1 side.axis = 0
    if there then some (box.1 along, box.2 along) else none

/-- **What a port opens** of the fluid that lies against its side: the span from the first of it to
the last. The rest of the span that it states is wall. -/
def port (size : Fin 2 → ℚ) (port : Port names) : Port names :=
  let span := port.span.getD (0, if port.side.axis = 0 then size 1 else size 0)
  let fluid := (beside boxes size port.side).filterMap fun fluid =>
    if fluid.1 < span.2 ∧ span.1 < fluid.2 then
      some (max span.1 fluid.1, min span.2 fluid.2) else none
  { port with
    span := match fluid with
      | [] => some span
      | first :: others => some (others.foldr (fun part all =>
          (min part.1 all.1, max part.2 all.2)) first)
    feedsAtRest := false }

/-- **How many columns a window has along an axis**, so that its edges and the ends of its ports
fall between them, or 200 if that takes more. The check looks among them for a way past the
walls. -/
def columns (ports : List (Port names)) (axis : Fin 3) (size : ℚ) : ℕ+ :=
  let ends := ports.flatMap fun port =>
    if port.side.axis = axis then [] else port.span.elim [] fun span => [span.1, span.2]
  let step := (edges boxes axis size ++ ends).foldl commonStep 0
  ⟨max 1 (min 200 (size / step).num.natAbs), lt_max_of_lt_left one_pos⟩

/-- **The lattice that fills the window**, one site deep. -/
def lattice (ports : List (Port names)) (size : Fin 2 → Positive) (H : Positive) : Lattice :=
  let shape : Fin 3 → ℕ+ := ![columns boxes ports 0 (size 0), columns boxes ports 1 (size 1), 1]
  let spacing (axis : Fin 3) : Positive :=
    ⟨(![size 0, size 1, H] axis : Positive) / (shape axis : ℕ),
      div_pos (![size 0, size 1, H] axis : Positive).2 (Nat.cast_pos.mpr (shape axis).2)⟩
  { origin := fun axis => spacing axis / 2, shape, spacing }

/-- **The chamber that a layout draws.** -/
def chamber (size : Fin 2 → Positive) (thickness : ℚ) (ports : List (Port names)) :
    Option (Shape names) := do
  let H := tallest boxes
  if H_pos : 0 < H then
    let walls ← walls boxes (fun axis => size axis) thickness H
    let ports := ports.map (port boxes fun axis => size axis)
    return .chamber walls (some (lattice boxes ports size ⟨H, H_pos⟩)) true ports
  else none

/-- **A layout can be built**: its boxes stand on the floor of its window and within it, its walls
have a thickness, and each of its ports lies along its side and opens onto fluid. -/
def isDrawn (size : Fin 2 → ℚ) (thickness : ℚ) (ports : List (Port names)) : Bool :=
  !boxes.isEmpty && decide (0 < thickness) &&
  (boxes.all fun box => decide (box.1 2 = 0 ∧ (∀ i, box.1 i < box.2 i) ∧ 0 ≤ box.1 0 ∧
    0 ≤ box.1 1 ∧ box.2 0 ≤ size 0 ∧ box.2 1 ≤ size 1)) &&
  ports.all fun port =>
    let length := if port.side.axis = 0 then size 1 else size 0
    let span := port.span.getD (0, length)
    decide (port.side.axis ≠ 2 ∧ 0 ≤ span.1 ∧ span.1 < span.2 ∧ span.2 ≤ length) &&
      (beside boxes size port.side).any fun fluid => decide (fluid.1 < span.2 ∧ span.1 < fluid.2)

end Layout

namespace Shape

variable {names : Vocabulary}

/-- **A device with its walls written out**: a layout as the chamber that it draws, and any other
device as it is. -/
def written : Shape names → Shape names
  | .layout boxes size thickness ports resolvedFlow =>
    (Layout.chamber boxes size thickness ports).getD
      (.layout boxes size thickness ports resolvedFlow)
  | device => device

/-- **The flow is resolved** over the depth of a device. -/
def resolvesFlow : Shape names → Bool
  | .layout _ _ _ _ resolvedFlow => resolvedFlow
  | _ => false

/-- **A device can be built.** A port of a chamber opens its whole side. -/
def isDrawn : Shape names → Bool
  | .chamber _ _ _ ports => ports.all (·.span.isNone)
  | .layout boxes size thickness ports _ =>
    Layout.isDrawn boxes (fun axis => size axis) thickness ports
  | _ => true

end Shape

end MicroSimulator.Document

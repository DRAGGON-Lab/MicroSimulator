module

public import MicroSimulator.Flow.Kernels.Drift.Rates.Contract /- Rounded, binary32, cellBuffer -/
public import MicroSimulator.Flow.Kernels.Drift.Advance.Spec /- Flow.Kernels.advance -/

/-!
# The contract of the drift advance

`drift_advance` returns `Flow.Kernels.advance` for every cell: its new center and length, four
values a cell, its new axis and radius, four values a cell, and a status. Every backend computes
it in binary32, the CPU included, and every backend's division and square root are correctly
rounded, as for `Rates`: CUDA compiles without fast math, and Metal compiles the cell kernels
with `safe_math_options()`. A length is the square root of a dot product on every backend.

*The schedule.* The specification takes the kernel's choices as an argument: for each substep
the limit that sets its first length and the number of its halvings, and the number of
substeps. Each is decided in the kernel by comparing rounded values. The oracle builds the
schedule from the comparisons over `ℚ`, `limitOf` and `accepts` with the kernel's tolerance
`1.001f`, the binary32 number `8396997 / 2²³`, and refuses a case in which a comparison is not
clear of its threshold: it encloses the value the kernel computes on each side, from the bound
and the count of roundings of each operand and one rounding of each operation, and requires the
two enclosures to be apart. The comparisons of a value with zero, whether a speed or a turning is
positive and whether an axis has a direction, it requires to be decided exactly: each component
of the vector exact, or its enclosure clear of zero. The tests whether a halved length or a kept
length is positive follow the length's sign, which every rounding keeps. A substep that does not
take all that remains leaves a positive rest in the kernel as in the specification, so the
number of substeps is decided by the limits and the halvings.

*The host's constants.* The furthest move of a substep, `D`, is `0.25f` times the least spacing,
which the host computes in `plan_flow_drift`: a product with a power of two, exact. The largest
turn `Θ`, the step, the origin, and the spacings are inputs, exact in binary32.

*The bound.* The new center and axis are counted as `Rates` counts the rates, by evaluating the
specification over `Rounded`, which carries with each exact value a bound `B` and a count `k` of
roundings such that the kernel's value is within `γ_k B` of it, by the rules stated there, with
one addition: the root of an exact value whose root is a binary32 number is exact, since a
correctly rounded root returns it, and a root of a value whose bound `B` exceeds its magnitude
counts it first as one whose error is relative, with the count `⌈k B / |x|⌉`, which allows at
least the error `γ_k B` since `γ_j / j` does not decrease in `j`. Each value carries the count of
its own path.

*The roundings.* The path grows with each substep. The center after a substep is the center
before it plus the velocity at the midpoint times the length; where the length and the midpoint
are exact, as the oracle requires of every point the kernel samples, the velocity takes at most
the `24` roundings of a sample and its product with the length `25`, and the sum one more than
the larger of that and the count of the center before. The axis after a substep is normalized: a
vector of count `k` takes `2k + 3` for its dot product, `2k + 4` for its root, `4k + 9` for the
reciprocal of the root, and `5k + 10` for the product, so the count of the axis grows at least
fivefold with each substep that turns the cell. The contract allows `k = 2¹⁵` for the centers
and axes, `γ_k ≈ 2.0 · 10⁻³` in binary32; the fixture's longest path, the axis of a rod turned
through a substep, takes `19006`. The test holds each value to the count of its own path, which
the oracle writes and refuses above `2¹⁵`. A fixed cell, a cell that fails, and the length and
radius of every cell return what they were handed, exactly, and so does every value the counting
finds exact. The status has bound zero.

The arguments are in the order of the Metal kernel: the three buffers of faces, `x_faces`,
`y_faces`, `z_faces`, are one argument `faces` in the layout of `Layout`, and the members of
`FlowDriftData` that the advance reads are scalars: whether the grid has obstacles, the origin,
the largest turn of a substep, and the step. The shape and the spacings are the case's grid,
`D` is computed from them, and the number of cells is the case's.
-/

@[expose] public section

namespace MicroSimulator

open Numerics

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The tolerance of the kernel's test of a kept length**, `1.001f`: the binary32 number
nearest `1.001`. -/
def driftTolerance : ℚ := 8396997 / 8388608

namespace Rounded

/-- **A value counted as one whose error is relative**: bound `|x|` and count `⌈k B / |x|⌉`,
which allows at least the error `γ_k B`, as `γ_j / j` does not decrease in `j`. A zero that is
not exact makes the counting unsound. -/
def relativize (x : Rounded) : Rounded :=
  if x.relative then x
  else ⟨x.value, |x.value|, ⌈(x.roundings : ℚ) * x.bound / |x.value|⌉₊, false,
    x.sound && x.value != 0⟩

/-- **The square root**, exact where the value is exact and its root is a binary32 number, which
a correctly rounded root returns, and otherwise rounded once more, as `root`, of the value
counted as one whose error is relative. -/
def correctRoot (x : Rounded) : Rounded :=
  let r := Rat.sqrt x.value
  if x.exact && decide (0 ≤ x.value) && r * r == x.value && binary32 r then exactly r x.sound
  else root (relativize x)

end Rounded

/-- **The buffers of the drift advance**, as `drift_advance` is handed them: the center and
length of each cell, its axis and radius, four values a cell; which cells are fixed; which sites
are solid; the velocity of each face; and the members of `FlowDriftData` the advance reads. -/
structure AdvanceBuffers (K : Type*) where
  /-- `centers`, the center of each cell and its length -/
  centers : Array K
  /-- `axes`, the axis of each cell and its radius -/
  axes : Array K
  /-- `fixed_cells`, whether each cell is fixed -/
  fixed : Array Bool
  /-- `solid`, whether each site is solid -/
  solid : Array Bool
  /-- `x_faces`, `y_faces`, `z_faces`, the velocity of each face -/
  faces : Array K
  /-- `obstacles`, whether the grid has obstacles -/
  obstacles : Bool
  /-- `origin_x`, `origin_y`, `origin_z`, the center of the first site -/
  origin : Fin 3 → K
  /-- `max_rotation`, the largest turn of one substep, `origin.w` -/
  maxRotation : K
  /-- `dt`, the step -/
  dt : K

section Advance

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [LT K] [LE K]
  [BEq K] [DecidableRel (α := K) (· < ·)] [DecidableRel (α := K) (· ≤ ·)] [Inhabited K]

omit [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [LE K] [BEq K]
  [DecidableRel (α := K) (· ≤ ·)] [Inhabited K] in
/-- **The least of three values**, as `std::min` returns it: the first of the least. -/
def smallest (a b c : K) : K :=
  let least := if b < a then b else a
  if c < least then c else least

/-- **The drift's description of the grid** from the case's grid and the buffers. -/
def AdvanceBuffers.data (shape : Shape) (spacing : Fin 3 → K) (buffers : AdvanceBuffers K) :
    DriftData K :=
  ⟨shape, buffers.obstacles, buffers.origin, spacing, buffers.dt⟩

/-- **The limits of a substep** from the spacings and the buffers: `D`, `0.25f` times the least
spacing, as `plan_flow_drift` computes it, and the largest turn. -/
def AdvanceBuffers.limits (spacing : Fin 3 → K) (buffers : AdvanceBuffers K) : Limits K :=
  ⟨Engine.half * Engine.half * smallest (spacing 0) (spacing 1) (spacing 2), buffers.maxRotation⟩

/-- **The advance of the cell at an index**, from the buffers and the cell's schedule. -/
def cellAdvance (floor : K → ℕ) (root : K → K) (shape : Shape) (spacing : Fin 3 → K)
    (buffers : AdvanceBuffers K) (schedules : ℕ → List Substep) (cell : ℕ) : Moved K :=
  let data := buffers.data shape spacing
  advance floor data (siteField shape buffers.solid) (faceField shape buffers.faces) root
    (buffers.limits spacing) buffers.fixed[cell]!
    ⟨buffers.centers[4 * cell]!, buffers.centers[4 * cell + 1]!, buffers.centers[4 * cell + 2]!⟩
    ⟨buffers.axes[4 * cell]!, buffers.axes[4 * cell + 1]!, buffers.axes[4 * cell + 2]!⟩
    buffers.centers[4 * cell + 3]!
    buffers.axes[4 * cell + 3]!
    (schedules cell)

/-- **The advance of the cells**, one a cell, in order. -/
def cellsAdvance (floor : K → ℕ) (root : K → K) (shape : Shape) (spacing : Fin 3 → K)
    (cells : ℕ) (buffers : AdvanceBuffers K) (schedules : ℕ → List Substep) :
    Array (Moved K) :=
  Array.ofFn fun cell : Fin cells => cellAdvance floor root shape spacing buffers schedules cell

/-- **The new centers on flat buffers**: the center of each cell and then its length, four
values a cell. -/
def movedCentersBuffer (floor : K → ℕ) (root : K → K) (shape : Shape) (spacing : Fin 3 → K)
    (cells : ℕ) (buffers : AdvanceBuffers K) (schedules : ℕ → List Substep) : Array K :=
  let results := cellsAdvance floor root shape spacing cells buffers schedules
  cellBuffer cells 4 fun cell place =>
    if h : place.val < 3 then (results[cell]?.getD ⟨0, 0, 0⟩).position.get ⟨place.val, h⟩
    else buffers.centers[4 * cell + 3]!

/-- **The new axes on flat buffers**: the axis of each cell and then its radius, four values a
cell. -/
def movedAxesBuffer (floor : K → ℕ) (root : K → K) (shape : Shape) (spacing : Fin 3 → K)
    (cells : ℕ) (buffers : AdvanceBuffers K) (schedules : ℕ → List Substep) : Array K :=
  let results := cellsAdvance floor root shape spacing cells buffers schedules
  cellBuffer cells 4 fun cell place =>
    if h : place.val < 3 then (results[cell]?.getD ⟨0, 0, 0⟩).direction.get ⟨place.val, h⟩
    else buffers.axes[4 * cell + 3]!

/-- **The status on flat buffers**, one value a cell. -/
def advanceStatusBuffer (floor : K → ℕ) (root : K → K) (shape : Shape) (spacing : Fin 3 → K)
    (cells : ℕ) (buffers : AdvanceBuffers K) (schedules : ℕ → List Substep) : Array ℕ :=
  (cellsAdvance floor root shape spacing cells buffers schedules).map (·.status)

/-- **The advance of a cell is read back** from the advance of the cells. -/
theorem cellsAdvance_getElem (floor : K → ℕ) (root : K → K) (shape : Shape)
    (spacing : Fin 3 → K) {cells cell : ℕ} (buffers : AdvanceBuffers K)
    (schedules : ℕ → List Substep) (below : cell < cells) :
    (cellsAdvance floor root shape spacing cells buffers schedules)[cell]?.getD ⟨0, 0, 0⟩ =
      cellAdvance floor root shape spacing buffers schedules cell := by
  simp [cellsAdvance, below]

/-- **On buffers the new center is the specification's**: at four times a cell plus a component
it is the center of `Flow.Kernels.advance` for that cell. -/
theorem movedCentersBuffer_position (floor : K → ℕ) (root : K → K) (shape : Shape)
    (spacing : Fin 3 → K) {cells cell : ℕ} (buffers : AdvanceBuffers K)
    (schedules : ℕ → List Substep) (below : cell < cells) (component : Fin 3) :
    (movedCentersBuffer floor root shape spacing cells buffers schedules)[
        cell * 4 + component.val]! =
      (cellAdvance floor root shape spacing buffers schedules cell).position.get component := by
  unfold movedCentersBuffer
  rw [cellBuffer_index _ below ⟨component.val, by omega⟩]
  simp only [component.isLt, ↓reduceDIte, cellsAdvance_getElem _ _ _ _ _ _ below]

/-- **On buffers the length is what the kernel was handed.** -/
theorem movedCentersBuffer_length (floor : K → ℕ) (root : K → K) (shape : Shape)
    (spacing : Fin 3 → K) {cells cell : ℕ} (buffers : AdvanceBuffers K)
    (schedules : ℕ → List Substep) (below : cell < cells) :
    (movedCentersBuffer floor root shape spacing cells buffers schedules)[cell * 4 + 3]! =
      buffers.centers[4 * cell + 3]! := by
  unfold movedCentersBuffer
  rw [cellBuffer_index _ below ⟨3, by omega⟩]
  simp

/-- **On buffers the new axis is the specification's**: at four times a cell plus a component it
is the axis of `Flow.Kernels.advance` for that cell. -/
theorem movedAxesBuffer_direction (floor : K → ℕ) (root : K → K) (shape : Shape)
    (spacing : Fin 3 → K) {cells cell : ℕ} (buffers : AdvanceBuffers K)
    (schedules : ℕ → List Substep) (below : cell < cells) (component : Fin 3) :
    (movedAxesBuffer floor root shape spacing cells buffers schedules)[
        cell * 4 + component.val]! =
      (cellAdvance floor root shape spacing buffers schedules cell).direction.get component := by
  unfold movedAxesBuffer
  rw [cellBuffer_index _ below ⟨component.val, by omega⟩]
  simp only [component.isLt, ↓reduceDIte, cellsAdvance_getElem _ _ _ _ _ _ below]

/-- **On buffers the radius is what the kernel was handed.** -/
theorem movedAxesBuffer_radius (floor : K → ℕ) (root : K → K) (shape : Shape)
    (spacing : Fin 3 → K) {cells cell : ℕ} (buffers : AdvanceBuffers K)
    (schedules : ℕ → List Substep) (below : cell < cells) :
    (movedAxesBuffer floor root shape spacing cells buffers schedules)[cell * 4 + 3]! =
      buffers.axes[4 * cell + 3]! := by
  unfold movedAxesBuffer
  rw [cellBuffer_index _ below ⟨3, by omega⟩]
  simp

end Advance

/-- **The most roundings** the contract allows a value of the new centers and axes, `2¹⁵`. -/
def advanceRoundings : ℕ := 2 ^ 15

/-- **The contract of the drift advance.** Every backend computes it in binary32. -/
def advanceContract : KernelContract where
  kernel := "drift_advance"
  specification := ``MicroSimulator.Flow.Kernels.advance
  sources := [
    ⟨"cpu", "cpp/cpu/kernels/flow_drift.hpp", "flow_drift_advance_cell", 24⟩,
    ⟨"metal", "cpp/metal/kernels/flow_drift.metal", "drift_advance", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow_drift.cuh", "flow_drift_advance_cell", 24⟩]
  arguments := [
    ⟨"centers", .cells 4, .f32⟩, ⟨"axes", .cells 4, .f32⟩, ⟨"fixed_cells", .cells 1, .u8⟩,
    ⟨"solid", .sites, .u8⟩, ⟨"faces", .faces, .f32⟩, ⟨"obstacles", .scalar, .u8⟩,
    ⟨"origin_x", .scalar, .f32⟩, ⟨"origin_y", .scalar, .f32⟩, ⟨"origin_z", .scalar, .f32⟩,
    ⟨"max_rotation", .scalar, .f32⟩, ⟨"dt", .scalar, .f32⟩]
  outputs := [⟨"moved_centers", .cells 4, advanceRoundings⟩,
    ⟨"moved_axes", .cells 4, advanceRoundings⟩, ⟨"status", .cells 1, 0⟩]

end Flow.Kernels

end MicroSimulator

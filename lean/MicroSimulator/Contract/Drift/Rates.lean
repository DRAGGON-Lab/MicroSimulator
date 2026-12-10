module

public import MicroSimulator.Contract.Buffer /- faceField, siteField -/
public import MicroSimulator.Contract.Kernel /- KernelContract -/
public import MicroSimulator.Spec.Drift.Rates /- Spec.Drift.rates -/
public import Mathlib.Algebra.Order.Floor.Semiring /- ⌊q⌋₊ -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/
public import Mathlib.Data.Rat.Floor /- the floor of ℚ -/
public import Mathlib.Data.Rat.Sqrt /- Rat.sqrt -/

/-!
# The contract of the drift rates

`drift_rates` returns `Spec.Drift.rates` for every cell: six values, the velocity and then the
angular velocity, and a status. Every backend computes it in binary32, the CPU included, and
every backend's division and square root are correctly rounded: CUDA compiles without fast math,
and Metal compiles the cell kernels with `safe_math_options()`. Metal's `length` is the square
root of the dot product, as the Metal Shading Language defines it, and it is counted so.

*The bound.* The rates are not a sum of products of the inputs: the kernel divides by a sum of
weights and by a length, and takes a root. So the bound of each value is counted by evaluating
the specification over `Rounded`, an arithmetic that carries, with each exact value, a bound `B`
and a count `k` such that the computed value is within `γ_k B` of it (Higham 2002, lemmas 3.1 and
3.3), by these rules, each a factor `1 + δ` of relative error with `|δ| ≤ u` for every operation:

* an input exact in binary32 has `B = |x|` and `k = 0`; so has the result of an operation on
  exact operands whose exact result is a binary32 number, since a correctly rounded operation
  returns it;
* a sum or difference has `B = B_a + B_b` and `k = max k_a k_b + 1`, and with an operand that is
  an exact zero it is the other operand;
* a product has `B = B_a B_b` and `k = k_a + k_b + 1`, and by an exact power of two or zero it
  takes no rounding;
* a quotient by `d` has `B = B_a / |d|` and `k = k_a + 2 k_d + 1`, where `d` has `B_d = |d|`: its
  error is relative, `d (1 + θ)`, and `1 / (1 + θ_j)` is a `1 + θ_{2j}`;
* a root of `x` with `B_x = |x|` has `B = √x` and `k = k_x + 1`, since `√(1 + θ)` lies within
  `|θ|` of one.

A quotient by a value whose error is not relative, or a root of one, makes the evaluation
unsound; so does a root that is not rational. The oracle refuses such a case.

*The branches.* The kernel's branches compare the coordinates of the points it samples and the
weights of their corners, and test a length, a weight after division, and a dot product of a
normalized vector against zero. The oracle requires every coordinate and every corner weight of
the fourteen points a free cell samples to be exact in binary32, so the kernel takes the
specification's branches there. A length whose error is relative is positive exactly when its
value is, and a quotient of a weight is zero exactly when the weight is, so the other tests
follow the specification too.

*The roundings.* The longest path, under those conditions, every operation counted by the rules
above, and halving and doubling exact:

* a sample: the sum of at most eight kept weights takes `7`, a weight divided by it
  `0 + 2 · 7 + 1 = 15`, times `½` still `15`; the sum of the two faces takes `1`, so the product
  `17`; and the sum over at most eight corners, the first from zero exactly, `24`;
* a column of the gradient: the difference of two samples `25`, and `1 / h`, which takes one of
  its own, makes the product `27`;
* the shape factor: `L + 2r` one, the aspect `2`, its square `5`, the square less one and plus
  one `6` each, and their quotient `6 + 2 · 6 + 1 = 19`;
* the turning rate at the start, of an exact axis: a column times a component `28`, and `along`
  and `across`, sums of three, `30`; the strain and the spin `31`; `⟪p, strain⟫` `34`, times `p`
  `35`; the strain less it `36`, times `λ` `56`, and the spin plus that `57`;
* the axis at the midpoint: the rate times `½dt` `58`, plus the axis `59`; its dot product
  `2 · 59 + 1 + 2 = 121`, the root `122`; `1 / |v|` `2 · 122 + 1 = 245`, and the product
  `59 + 245 + 1 = 305`;
* the turning rate at the midpoint, of that axis: a column times a component `27 + 305 + 1 = 333`,
  `along` and `across` `335`, the strain and the spin `336`; `⟪p, strain⟫` `305 + 336 + 1 + 2 =
  644`, times `p` `950`; the strain less it `951`, times `λ` `971`, and the spin plus that `972`;
* the angular velocity `p × ṗ`: a product `973`, and the difference `974`.

So the contract allows `k = 974` for the rates, `γ_k ≈ 5.8 · 10⁻⁵` in binary32. The velocity at
the midpoint takes at most `24`, and most paths far fewer: the bound the oracle writes is the one
its own path counts, and the oracle refuses a value whose path counts more than `974`. A fixed
cell, and a cell whose axis has no direction, return zeros, and their bound is zero: the kernel
must return zero exactly. The status has bound zero.

The arguments are in the order of the Metal kernel: the three buffers of faces, `x_faces`,
`y_faces`, `z_faces`, are one argument `faces` in the layout of `Layout`, and the members of
`FlowDriftData` that the rates read are scalars: whether the grid has obstacles, the origin, and
the step. The shape and the spacings are the case's grid, and the number of cells the case's.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Drift

/-- **Whether a rational is a binary32 number**: zero, or `m 2ᵉ` with an odd `m` below `2²⁴` and
a magnitude from `2⁻¹²⁶`, the least normal number, to below `2¹²⁷`. -/
def binary32 (q : ℚ) : Bool :=
  if q = 0 then true
  else
    let n := q.num.natAbs
    let odd := n / Nat.gcd n (2 ^ Nat.log2 n)
    q.den = 2 ^ Nat.log2 q.den && Nat.log2 odd < 24 &&
      decide ((1 : ℚ) / 2 ^ 126 ≤ |q|) && decide (|q| < 2 ^ 127)

/-- **Whether a rational is a power of two**, up to its sign. -/
def powerOfTwo (q : ℚ) : Bool :=
  q ≠ 0 && q.num.natAbs = 2 ^ Nat.log2 q.num.natAbs && q.den = 2 ^ Nat.log2 q.den

/-- **A value with its error counted**: the exact value, the bound `B`, and the count `k` of
roundings such that the kernel's value is within `γ_k B` of the exact one; whether the kernel's
value is exact; and whether the counting is sound, every quotient and root of a value whose
error is relative. -/
structure Rounded where
  /-- the exact value -/
  value : ℚ
  /-- `B`, the bound the tolerance scales -/
  bound : ℚ
  /-- `k`, the roundings on the longest path -/
  roundings : ℕ
  /-- whether the kernel computes the value exactly -/
  exact : Bool
  /-- whether every rule the count used held -/
  sound : Bool

namespace Rounded

/-- **An exact value**, its bound its magnitude. -/
def exactly (q : ℚ) (sound : Bool) : Rounded := ⟨q, |q|, 0, true, sound⟩

/-- **An input**, exact where it is a binary32 number. -/
def input (q : ℚ) : Rounded := ⟨q, |q|, 0, binary32 q, binary32 q⟩

/-- **Whether a value is an exact zero.** -/
def isZero (a : Rounded) : Bool := a.exact && a.value == 0

/-- **Whether a value is an exact power of two.** -/
def isPowerOfTwo (a : Rounded) : Bool := a.exact && powerOfTwo a.value

/-- **Whether a value's error is relative**: its bound is its magnitude. -/
def relative (a : Rounded) : Bool := a.bound == |a.value|

/-- **A rounded result** of a value, its bound, and its count. -/
def rounded (value bound : ℚ) (roundings : ℕ) (sound : Bool) : Rounded :=
  ⟨value, bound, roundings, false, sound⟩

instance : Zero Rounded := ⟨exactly 0 true⟩
instance : One Rounded := ⟨exactly 1 true⟩
instance : Inhabited Rounded := ⟨exactly 0 true⟩
instance : NatCast Rounded := ⟨fun n => exactly n true⟩
instance : Neg Rounded := ⟨fun a => { a with value := -a.value }⟩

instance : Add Rounded where
  add a b :=
    let value := a.value + b.value
    let sound := a.sound && b.sound
    if a.exact && b.exact && binary32 value then exactly value sound
    else if a.isZero then { b with sound := sound }
    else if b.isZero then { a with sound := sound }
    else rounded value (a.bound + b.bound) (max a.roundings b.roundings + 1) sound

instance : Sub Rounded where
  sub a b :=
    let value := a.value - b.value
    let sound := a.sound && b.sound
    if a.exact && b.exact && binary32 value then exactly value sound
    else if b.isZero then { a with sound := sound }
    else if a.isZero then { b with value := -b.value, sound := sound }
    else rounded value (a.bound + b.bound) (max a.roundings b.roundings + 1) sound

instance : Mul Rounded where
  mul a b :=
    let value := a.value * b.value
    let sound := a.sound && b.sound
    if a.exact && b.exact && binary32 value then exactly value sound
    else if a.isZero || b.isZero then exactly 0 sound
    else if a.isPowerOfTwo then
      ⟨value, |a.value| * b.bound, b.roundings, false, sound⟩
    else if b.isPowerOfTwo then
      ⟨value, a.bound * |b.value|, a.roundings, false, sound⟩
    else rounded value (a.bound * b.bound) (a.roundings + b.roundings + 1) sound

instance : Div Rounded where
  div a d :=
    let value := a.value / d.value
    let sound := a.sound && d.sound && d.value != 0
    if a.exact && d.exact && binary32 value then exactly value sound
    else if a.isZero then exactly 0 sound
    else if d.isPowerOfTwo then
      ⟨value, a.bound / |d.value|, a.roundings, false, sound⟩
    else
      rounded value (a.bound / |d.value|) (a.roundings + 2 * d.roundings + 1)
        (sound && d.relative)

instance : LT Rounded := ⟨fun a b => a.value < b.value⟩
instance : LE Rounded := ⟨fun a b => a.value ≤ b.value⟩
instance : BEq Rounded := ⟨fun a b => a.value == b.value⟩
instance : DecidableRel (α := Rounded) (· < ·) := fun a b =>
  inferInstanceAs (Decidable (a.value < b.value))
instance : DecidableRel (α := Rounded) (· ≤ ·) := fun a b =>
  inferInstanceAs (Decidable (a.value ≤ b.value))

/-- **The square root**, rounded once more, of a value whose error is relative and whose root is
rational. -/
def root (x : Rounded) : Rounded :=
  let r := Rat.sqrt x.value
  rounded r r (x.roundings + 1) (x.sound && x.relative && decide (0 ≤ x.value) &&
    r * r == x.value)

/-- **The floor** of a value, taken of its exact value. -/
def floor (x : Rounded) : ℕ := ⌊x.value⌋₊

end Rounded

/-- **The buffers of the drift rates**, as `drift_rates` is handed them: the center and length of
each cell, its axis and radius, four values a cell; which cells are fixed; which sites are solid;
the velocity of each face; and the members of `FlowDriftData` the rates read. -/
structure RatesBuffers (K : Type*) where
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
  /-- `dt`, the step -/
  dt : K

/-- **A buffer of cells**, `width` values a cell, the cells in order. -/
def cellBuffer {α : Type*} (cells width : ℕ) (value : ℕ → Fin width → α) :
    Array α :=
  Array.ofFn fun k : Fin (cells * width) =>
    value (k.val / width) ⟨k.val % width, Nat.mod_lt _ (Nat.pos_of_mul_pos_left
      (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt))⟩

/-- **A value is read back from a buffer of cells** at `width` times its cell plus its place. -/
theorem cellBuffer_index {α : Type*} [Inhabited α] {cells width : ℕ}
    (value : ℕ → Fin width → α) {cell : ℕ} (below : cell < cells) (place : Fin width) :
    (cellBuffer cells width value)[cell * width + place.val]! = value cell place := by
  have width_pos : 0 < width := Nat.lt_of_le_of_lt (Nat.zero_le _) place.isLt
  have index_lt : cell * width + place.val < cells * width := by
    calc cell * width + place.val < cell * width + width := by omega
      _ = (cell + 1) * width := by rw [Nat.succ_mul]
      _ ≤ cells * width := Nat.mul_le_mul_right _ below
  unfold cellBuffer
  rw [getElem!_pos _ _ (by simpa using index_lt), Array.getElem_ofFn]
  have quotient : (cell * width + place.val) / width = cell := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ width_pos, Nat.div_eq_of_lt place.isLt,
      Nat.zero_add]
  have remainder : (cell * width + place.val) % width = place.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt place.isLt]
  simp only [quotient, remainder]

section Rates

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [LT K] [LE K]
  [BEq K] [DecidableRel (α := K) (· < ·)] [DecidableRel (α := K) (· ≤ ·)] [Inhabited K]

/-- **The drift's description of the grid** from the case's grid and the buffers. -/
def RatesBuffers.data (shape : Shape) (spacing : Fin 3 → K) (buffers : RatesBuffers K) :
    DriftData K :=
  ⟨shape, buffers.obstacles, buffers.origin, spacing, buffers.dt⟩

/-- **The rates of the cell at an index**, from the buffers. -/
def cellRates (floor : K → ℕ) (root : K → K) (shape : Shape) (spacing : Fin 3 → K)
    (buffers : RatesBuffers K) (cell : ℕ) : Rates K :=
  let data := buffers.data shape spacing
  rates floor data (siteField shape buffers.solid) (faceField shape buffers.faces) root
    buffers.fixed[cell]!
    ⟨buffers.centers[4 * cell]!, buffers.centers[4 * cell + 1]!, buffers.centers[4 * cell + 2]!⟩
    ⟨buffers.axes[4 * cell]!, buffers.axes[4 * cell + 1]!, buffers.axes[4 * cell + 2]!⟩
    buffers.centers[4 * cell + 3]!
    buffers.axes[4 * cell + 3]!

/-- **The rates of the cells**, one a cell, in order. -/
def cellsRates (floor : K → ℕ) (root : K → K) (shape : Shape) (spacing : Fin 3 → K)
    (cells : ℕ) (buffers : RatesBuffers K) : Array (Rates K) :=
  Array.ofFn fun cell : Fin cells => cellRates floor root shape spacing buffers cell

/-- **The rates on flat buffers**: the velocity and then the angular velocity of each cell, six
values a cell. -/
def ratesBuffer (floor : K → ℕ) (root : K → K) (shape : Shape) (spacing : Fin 3 → K)
    (cells : ℕ) (buffers : RatesBuffers K) : Array K :=
  let results := cellsRates floor root shape spacing cells buffers
  cellBuffer cells 6 fun cell place =>
    let result := results[cell]?.getD ⟨0, 0, 0⟩
    if h : place.val < 3 then result.velocity.get ⟨place.val, h⟩
    else result.angular.get ⟨place.val - 3, by omega⟩

/-- **The status on flat buffers**, one value a cell. -/
def statusBuffer (floor : K → ℕ) (root : K → K) (shape : Shape) (spacing : Fin 3 → K)
    (cells : ℕ) (buffers : RatesBuffers K) : Array ℕ :=
  (cellsRates floor root shape spacing cells buffers).map (·.status)

/-- **The rates of a cell are read back** from the rates of the cells. -/
theorem cellsRates_getElem (floor : K → ℕ) (root : K → K) (shape : Shape)
    (spacing : Fin 3 → K) {cells cell : ℕ} (buffers : RatesBuffers K) (below : cell < cells) :
    (cellsRates floor root shape spacing cells buffers)[cell]?.getD ⟨0, 0, 0⟩ =
      cellRates floor root shape spacing buffers cell := by
  simp [cellsRates, below]

/-- **On buffers the velocity is the specification's**: at six times a cell plus a component it
is the velocity of `Spec.Drift.rates` for that cell. -/
theorem ratesBuffer_velocity (floor : K → ℕ) (root : K → K) (shape : Shape)
    (spacing : Fin 3 → K) {cells cell : ℕ} (buffers : RatesBuffers K) (below : cell < cells)
    (component : Fin 3) :
    (ratesBuffer floor root shape spacing cells buffers)[cell * 6 + component.val]! =
      (cellRates floor root shape spacing buffers cell).velocity.get component := by
  unfold ratesBuffer
  rw [cellBuffer_index _ below ⟨component.val, by omega⟩]
  simp only [component.isLt, ↓reduceDIte, cellsRates_getElem _ _ _ _ _ below]

/-- **On buffers the angular velocity is the specification's**: at six times a cell plus three
plus a component it is the angular velocity of `Spec.Drift.rates` for that cell. -/
theorem ratesBuffer_angular (floor : K → ℕ) (root : K → K) (shape : Shape)
    (spacing : Fin 3 → K) {cells cell : ℕ} (buffers : RatesBuffers K) (below : cell < cells)
    (component : Fin 3) :
    (ratesBuffer floor root shape spacing cells buffers)[cell * 6 + (3 + component.val)]! =
      (cellRates floor root shape spacing buffers cell).angular.get component := by
  unfold ratesBuffer
  rw [cellBuffer_index _ below ⟨3 + component.val, by omega⟩]
  simp only [cellsRates_getElem _ _ _ _ _ below]
  simp

end Rates

/-- **The contract of the drift rates.** Every backend computes them in binary32. -/
def ratesContract : KernelContract where
  kernel := "drift_rates"
  specification := "MicroSimulator.Spec.Drift.rates"
  sources := [
    ⟨"cpu", "cpp/cpu/kernels/flow_drift.hpp", "flow_drift_rates_cell", 24⟩,
    ⟨"metal", "cpp/metal/kernels/flow_drift.metal", "drift_rates", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow_drift.cuh", "flow_drift_rates_cell", 24⟩]
  arguments := [
    ⟨"centers", .cells 4, .f32⟩, ⟨"axes", .cells 4, .f32⟩, ⟨"fixed_cells", .cells 1, .u8⟩,
    ⟨"solid", .sites, .u8⟩, ⟨"faces", .faces, .f32⟩, ⟨"obstacles", .scalar, .u8⟩,
    ⟨"origin_x", .scalar, .f32⟩, ⟨"origin_y", .scalar, .f32⟩, ⟨"origin_z", .scalar, .f32⟩,
    ⟨"dt", .scalar, .f32⟩]
  outputs := [⟨"rates", .cells 6, 974⟩, ⟨"status", .cells 1, 0⟩]

end Contract

end MicroSimulator

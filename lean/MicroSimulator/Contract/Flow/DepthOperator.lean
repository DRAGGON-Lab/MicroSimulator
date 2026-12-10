module

public import MicroSimulator.Contract.Kernel /- KernelContract -/
public import MicroSimulator.Spec.Flow.DepthOperator /- Spec.Flow.depthOperator -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the depth-averaged operator

The depth-averaged operator, `depth_flow_operator` across the engine, returns
`Spec.Flow.depthOperator` at every active site. It reads four buffers over the active sites: the
vector, one value a site; the neighbors and the conductances, six values a site, one a slot; and
the boundary conductances, one value a site. A neighbor is the place of an active site, or
`0xffffffff` for none. Each backend has its own function: `apply_depth_operator` on the CPU,
`depth_flow_operator_double` on CUDA, and `depth_pair_operator` on Metal.

## Roundings

At an active site the value is a sum of at most seven terms, the boundary term and one for each
slot that names a neighbor,

  `b_i x_i + Σ_d c_{i,d} / h_d² (x_i - x_j)`.

The vector is handed exactly and the conductances are binary32, so the boundary term is one
product, one rounding. A slot's term takes four: the inverse square spacing, which the host
computes as `1 / (h h)` with the square exact, since a binary32 spacing squares exactly in
binary64; the product of the conductance and it; the difference; and the product of the two.
Adding the six slot terms to the boundary term takes six more, and the first slot's term passes
through all six, so it takes `4 + 6 = 10` roundings, and the contract allows `k = 10` against the
bound

  `B = |b_i x_i| + Σ_d |c_{i,d}| / h_d² |x_i - x_j|`,

over the slots that name a neighbor. The difference of two values handed exactly is rounded
relative to the exact difference, so the bound takes it, not the sum of the two magnitudes. A
term whose two values are equal must vanish exactly.

## Precision

The CPU and CUDA compute in binary64, `p = 53`. CUDA fuses a product and an add where it can,
which the bound allows.

Metal has no binary64. It computes in double-word arithmetic, each value the unevaluated sum of
two binary32 words, with the algorithms of (Joldes, Muller, and Popescu 2017). Each operation is
then `x ∘ y (1 + δ)` relative to the exact operation on its computed operands, with `|δ| ≤ c u²`
for `u = 2⁻²⁴`:

* `pair_add` and `pair_subtract`, their AccurateDWPlusDW, `c u² = 3u² / (1 - 4u)`;
* `pair_scale`, a pair times a binary32 word, their DWTimesFP2, `c = 3`, or `c = 2` for
  DWTimesFP3 should the compiler contract its multiply and add;
* `pair_multiply`, their DWTimesDW1, `c = 7`, or DWTimesDW2 if contracted, `c = 5`
  (Muller and Rideau 2022).

Each bound is below `8u² = 2⁻⁴⁵`, so the contract states Metal's precision as `p = 45` and counts
each operation as one rounding, as binary64 counts each of its own. The host hands Metal the
inverse square spacing as a pair, the binary64 quotient split into its leading word and the
binary32 rounding of the rest, `split` in `cpp/metal/metal_flow.mm`; the pair is within
`2⁻⁵³ + 2⁻⁴⁸` of `1 / (h h)` in relative terms, below `2⁻⁴⁵`, one rounding. So the count is the
binary64 count, `k = 10`. The published constants leave room: along the longest path, the
spacing, `pair_scale`, `pair_subtract`, `pair_multiply`, and six `pair_add`, they sum to about
four roundings of `2⁻⁴⁵` of the ten, and the room takes the probe's reading of a pair as the
binary64 sum of its words, within `2⁻⁵³` of its value. The bounds need round-to-nearest without
reassociation, a correctly rounded `fma`, and no underflow: the Metal library compiles with safe
math, and the fixtures' values are far from the binary32 underflow threshold.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Flow _root_.MicroSimulator.Lattice

/-- **The place that names no neighbor**, `0xffffffff`, as `no_neighbor` in
`ActiveDepthSystem`. -/
def noNeighbor : ℕ := 4294967295

/-- **A buffer as a field on the active sites**: the value at an active site is the value at its
place. -/
def activeField {α : Type*} [Inhabited α] (n : ℕ) (buffer : Array α) : Fin n → α :=
  fun i => buffer[i.val]!

/-- **A buffer as a field on the slots of the active sites**: the value in a direction at an
active site is the value at six times its place plus the slot of the direction. -/
def slotField {α : Type*} [Inhabited α] (n : ℕ) (buffer : Array α) : Fin n → Direction → α :=
  fun i d => buffer[6 * i.val + slot d]!

/-- **A buffer of neighbors as the neighbor in each direction**: none where the slot holds
`noNeighbor`, and otherwise the active site at the place it holds. A place beyond the active
sites, which no buffer the contract admits holds, is read as none. -/
def neighborField (n : ℕ) (buffer : Array ℕ) : Fin n → Direction → Option (Fin n) :=
  fun i d =>
    let k := slotField n buffer i d
    if k = noNeighbor then none else if below : k < n then some ⟨k, below⟩ else none

/-- **A field on the active sites as a buffer**, one value at each place. -/
def activeBuffer {α : Type*} (n : ℕ) (field : Fin n → α) : Array α :=
  Array.ofFn field

/-- **A field is read back from its buffer** at the place of every active site. -/
theorem activeBuffer_index {α : Type*} [Inhabited α] {n : ℕ} (field : Fin n → α) (i : Fin n) :
    (activeBuffer n field)[i.val]! = field i := by
  unfold activeBuffer
  rw [getElem!_pos (Array.ofFn field) i.val (by simp), Array.getElem_ofFn]

/-- **The buffers of the depth-averaged operator**, as `depth_flow_operator` is handed them: the
vector over the active sites, the neighbor and the conductance of each slot, and the boundary
conductance of each active site. -/
structure DepthOperatorBuffers (K : Type*) where
  /-- `input`, the vector, one value an active site -/
  input : Array K
  /-- `neighbors`, the place of the neighbor in each slot, or `noNeighbor` -/
  neighbors : Array ℕ
  /-- `conductance`, the conductance to the neighbor in each slot -/
  conductance : Array K
  /-- `boundary_conductance`, the conductance of each active site to the boundary -/
  boundaryConductance : Array K

section DepthOperator

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [One K] [Inhabited K]

/-- **The depth-averaged operator on flat buffers**: `Spec.Flow.depthOperator` at the place of
each active site, as many as the vector holds. -/
def depthOperatorBuffer (grid : Grid K) (buffers : DepthOperatorBuffers K) : Array K :=
  let n := buffers.input.size
  activeBuffer n fun i =>
    depthOperator grid (activeField n buffers.input) (neighborField n buffers.neighbors)
      (slotField n buffers.conductance) (activeField n buffers.boundaryConductance) i

/-- **On buffers the operator is the specification**: at the place of an active site it is
`Spec.Flow.depthOperator` at that site, of the fields the buffers hold. -/
theorem depthOperatorBuffer_index (grid : Grid K) (buffers : DepthOperatorBuffers K)
    (i : Fin buffers.input.size) :
    (depthOperatorBuffer grid buffers)[i.val]! =
      depthOperator grid (activeField _ buffers.input) (neighborField _ buffers.neighbors)
        (slotField _ buffers.conductance) (activeField _ buffers.boundaryConductance) i :=
  activeBuffer_index _ i

end DepthOperator

/-- **The bound of the depth-averaged operator at an active site**,
`B = |b_i x_i| + Σ_d |c_{i,d}| / h_d² |x_i - x_j|` over the slots that name a neighbor. -/
def depthOperatorBound {n : ℕ} (grid : Grid ℚ) (input : Fin n → ℚ)
    (neighbor : Fin n → Direction → Option (Fin n)) (conductance : Fin n → Direction → ℚ)
    (boundaryConductance : Fin n → ℚ) (i : Fin n) : ℚ :=
  directions.foldl (fun total d =>
      match neighbor i d with
      | none => total
      | some j =>
        total + |conductance i d| * grid.inverseSpacingSquared d.1 * |input i - input j|)
    |boundaryConductance i * input i|

/-- **The bound of the depth-averaged operator on flat buffers.** -/
def depthOperatorBoundBuffer (grid : Grid ℚ) (buffers : DepthOperatorBuffers ℚ) : Array ℚ :=
  let n := buffers.input.size
  activeBuffer n fun i =>
    depthOperatorBound grid (activeField n buffers.input) (neighborField n buffers.neighbors)
      (slotField n buffers.conductance) (activeField n buffers.boundaryConductance) i

/-- **The contract of the depth-averaged operator.** The CPU and CUDA compute it in binary64 from
binary32 conductances, and Metal in pairs of binary32 words, whose operations the contract counts
at `p = 45`. -/
def depthOperatorContract : KernelContract where
  kernel := "depth_flow_operator"
  specification := "MicroSimulator.Spec.Flow.depthOperator"
  sources := [
    ⟨"cpu", "cpp/core/flow_depth_system.hpp", "apply_depth_operator", 53⟩,
    ⟨"metal", "cpp/metal/kernels/flow_depth.metal", "depth_pair_operator", 45⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow_depth.cu", "depth_flow_operator_double", 53⟩]
  arguments := [
    ⟨"input", .activeSites, .f64⟩, ⟨"neighbors", .activeSlots, .u32⟩,
    ⟨"conductance", .activeSlots, .f32⟩, ⟨"boundary_conductance", .activeSites, .f32⟩]
  outputs := [⟨"output", .activeSites, 10⟩]

end Contract

end MicroSimulator

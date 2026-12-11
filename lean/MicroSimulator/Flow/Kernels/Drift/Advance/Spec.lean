module

public import MicroSimulator.Flow.Kernels.Drift.Rates.Spec /- Vec, derivative, normalized -/

/-!
# The drift advance of a cell

Where nothing but the flow moves the cells, the engine carries each free cell with the flow over
a whole step `dt` in one kernel. This module specifies what the kernel must return for each
cell, from what it is handed: what `Rates` reads, the center and length of every cell, its axis
and radius, which cells are fixed, which sites are solid, the velocity of every face, and the
description of the grid, and also the two limits of a substep, the furthest a substep carries a
cell, `D`, and the most it turns one, `Θ`.

*A substep.* The cell carries what remains of the step, at first all of it. At the start of a
substep it samples the derivative of `Rates` at its center and axis, the velocity `u` and the
turning rate `ṗ`, the rate zero where `Θ` is zero, and takes for the substep's length the least
of what remains, `D / |u|` where the speed is positive, and `Θ / |ṗ|` where the turning is
positive. It then tries that length `h`: it samples the derivative at the midpoint `x + u ½h`
and the axis `p + ṗ ½h`, normalized; it keeps `h` where `h |u_mid| ≤ 1.001 D` and, where the
cell turns, `h |ṗ_mid| ≤ 1.001 Θ`, and otherwise halves `h` and tries again. With the length
kept, the cell moves to `x + h u_mid` and its axis to `p + h ṗ_mid`, normalized, and what
remains becomes `rest - h` where that is positive and zero otherwise. The cell takes substeps
while something remains.

*The choices.* Which of the three limits sets a substep's first length, and how many times it is
halved, are chosen by comparing rounded values, as is the number of substeps. A rounding can
turn such a comparison where its two sides are close, so the definition does not make these
choices: it takes them as an argument, the *schedule*, one `Substep` for each substep, its
limit and its number of halvings, and computes everything else exactly as the kernel does. The
comparisons the kernel makes are stated too, `limitOf` and `accepts`, so that the schedule the
kernel takes can be named: the oracle builds it from them and refuses a case in which one is
close enough to its threshold that a rounding could turn it. The number of substeps is the
length of the schedule. A substep that does not take all that remains leaves a positive rest in
any arithmetic that rounds correctly: its length is below what remains, by the comparison that
chose it or by a halving. One that takes all of it leaves zero.

*The statuses.* Every exit of the kernel is kept, in its order: a substep whose axis normalizes
to zero, at a trial or after the move, returns `drift_degenerate_direction`; a halving that
reaches zero or less returns `drift_substep_underflow`; a kept length that is not positive
returns `drift_invalid_substep`; and a substep beyond the `100000`th returns
`drift_too_many_substeps`. A cell that fails returns the center and axis it was handed, and so
does a fixed cell. The kernel's tests that a length or a center is finite, and its status
`drift_non_finite`, have no counterpart in an ordered field, and the definition keeps only the
tests of sign, as `Rates` does.

The definition follows the kernels' order of operations. `Flow.Kernels.Drift.Advance.Bridge` proves
that over `ℝ` each substep is the midpoint substep of `Drift` and its axis Jeffery's at the
midpoint, normalized; that a kept substep moves the cell no further than `1.001 D` and turns it
by a rate times length no more than `1.001 Θ`; and that the kernel's choices give a length in
`(0, rest]`, so that what remains falls by exactly the length of each substep. The engine
computes it as `flow_drift_advance_cell`, from the pieces `Rates` names, run by the kernel
`drift_advance` in `cpp/metal/kernels/flow_drift.metal` and `cpp/cuda/kernels/flow_drift.cuh`,
and on the CPU in `cpp/cpu/kernels/flow_drift.hpp`.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The status of a drift that needs too many substeps**, `drift_too_many_substeps`. -/
def driftTooManySubsteps : ℕ := 1

/-- **The status of a substep halved to nothing**, `drift_substep_underflow`. -/
def driftSubstepUnderflow : ℕ := 2

/-- **The status of a kept substep that is not positive**, `drift_invalid_substep`. -/
def driftInvalidSubstep : ℕ := 3

/-- **The most substeps** one cell's drift over a step may take, `drift_substep_limit`. -/
def driftSubstepLimit : ℕ := 100000

/-- **The limit that sets a substep's first length.** -/
inductive Limit where
  /-- what remains of the step -/
  | remaining
  /-- the furthest move, `D / |u|` -/
  | distance
  /-- the largest turn, `Θ / |ṗ|` -/
  | rotation
deriving DecidableEq, Repr

/-- **The kernel's choices for one substep**: the limit of its first length, and how many times
that length is halved. -/
structure Substep where
  /-- the limit that sets the first length -/
  limit : Limit
  /-- the number of halvings -/
  halvings : ℕ
deriving DecidableEq, Repr

/-- **The limits of a substep**, the `w` members of `FlowDriftData`'s spacing and origin. -/
structure Limits (K : Type*) where
  /-- `D`, the furthest one substep carries a cell, `spacing.w` -/
  distance : K
  /-- `Θ`, the largest turn of one substep, or zero for a cell that only translates,
  `origin.w` -/
  rotation : K

/-- **What a cell carries between substeps**: its center, its axis, and what remains of the
step. -/
structure Carried (K : Type*) where
  /-- the center -/
  position : Vec K
  /-- the axis -/
  direction : Vec K
  /-- what remains of the step -/
  remaining : K

/-- **What the kernel writes for a cell**: its new center and axis, and the status. -/
structure Moved (K : Type*) where
  /-- the center the kernel writes -/
  position : Vec K
  /-- the axis the kernel writes -/
  direction : Vec K
  /-- the status -/
  status : ℕ

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [LT K] [LE K]
  [BEq K] [DecidableRel (α := K) (· < ·)] [DecidableRel (α := K) (· ≤ ·)]

/-- **Whether the cell turns**: the largest turn is not zero. -/
def Limits.rotates (limits : Limits K) : Bool := !(limits.rotation == 0)

omit [Sub K] [Div K] [Zero K] [One K] [NatCast K] [LT K] [LE K] [BEq K]
  [DecidableRel (α := K) (· < ·)] [DecidableRel (α := K) (· ≤ ·)] in
/-- **The length of a vector**, `length`: the root of its dot product with itself. -/
def vlength (root : K → K) (v : Vec K) : K := root (dot v v)

/-- **Halving a length** `n` times, each a product with one half. -/
def halved (step : K) : ℕ → K
  | 0 => step
  | n + 1 => halved (step * half) n

variable (floor : K → ℕ) (data : DriftData K) (solid : SiteField data.shape Bool)
  (faces : FaceField data.shape K) (root : K → K) (limits : Limits K) (shape : K)

/-- **The derivative at the start of a substep**, at the cell's center and axis. -/
def startOf (state : Carried K) : Derivative K :=
  derivative floor data solid faces state.position state.direction shape limits.rotates

/-- **The first length a limit sets**: what remains, `D / |u|`, or `Θ / |ṗ|`. -/
def candidate (state : Carried K) (begin : Derivative K) : Limit → K
  | .remaining => state.remaining
  | .distance => limits.distance / vlength root begin.velocity
  | .rotation => limits.rotation / vlength root begin.orientation

/-- **The limit the kernel chooses**: `D / |u|` where the speed is positive and it is less than
what remains, and then `Θ / |ṗ|` where the turning is positive and it is less than the length
so far. -/
def limitOf (state : Carried K) (begin : Derivative K) : Limit :=
  let speed := vlength root begin.velocity
  let first := if 0 < speed ∧ limits.distance / speed < state.remaining then Limit.distance
    else Limit.remaining
  let turning := vlength root begin.orientation
  if 0 < turning ∧ limits.rotation / turning < candidate root limits state begin first then
    Limit.rotation
  else first

/-- **A trial of a length**: the derivative at the midpoint `x + u ½h` and the axis `p + ṗ ½h`,
normalized, or `drift_degenerate_direction` where that axis has no direction. -/
def trial (state : Carried K) (begin : Derivative K) (step : K) : Except ℕ (Derivative K) :=
  let halfStep := step * half
  let midpoint := vadd state.position (vscale begin.velocity halfStep)
  let axis := normalized root (vadd state.direction (vscale begin.orientation halfStep))
  if dot axis axis == 0 then .error driftDegenerateDirection
  else .ok (derivative floor data solid faces midpoint axis shape limits.rotates)

/-- **Whether the kernel keeps a length** `h` with the derivative `m` at its midpoint:
`h |u_m| ≤ c D` and, where the cell turns, `h |ṗ_m| ≤ c Θ`, for the kernel's tolerance `c`,
`1.001f`. -/
def accepts (tolerance step : K) (middle : Derivative K) : Bool :=
  decide (step * vlength root middle.velocity ≤ limits.distance * tolerance) &&
    (!limits.rotates || decide (step * vlength root middle.orientation ≤
      limits.rotation * tolerance))

/-- **The halvings of a length**, `n` of them: each tries the length, halves it, and returns
`drift_substep_underflow` where the half is not positive. -/
def shrink (state : Carried K) (begin : Derivative K) : ℕ → K → Except ℕ K
  | 0, step => .ok step
  | n + 1, step =>
    match trial floor data solid faces root limits shape state begin step with
    | .error status => .error status
    | .ok _ =>
      let next := step * half
      if next ≤ 0 then .error driftSubstepUnderflow
      else shrink state begin n next

/-- **One substep** with the kernel's choices: the length its limit sets, halved as many times as
it says, tried; the move `x + h u_mid` and the axis `p + h ṗ_mid`, normalized; and what remains,
`rest - h` where that is positive and zero otherwise. -/
def substep (state : Carried K) (choice : Substep) : Except ℕ (Carried K) :=
  let begin := startOf floor data solid faces limits shape state
  match shrink floor data solid faces root limits shape state begin choice.halvings
      (candidate root limits state begin choice.limit) with
  | .error status => .error status
  | .ok step =>
    match trial floor data solid faces root limits shape state begin step with
    | .error status => .error status
    | .ok middle =>
      if ¬ 0 < step then .error driftInvalidSubstep
      else
        let position := vadd state.position (vscale middle.velocity step)
        let direction := normalized root (vadd state.direction (vscale middle.orientation step))
        if dot direction direction == 0 then .error driftDegenerateDirection
        else
          let rest := state.remaining - step
          .ok ⟨position, direction, if 0 < rest then rest else 0⟩

/-- **The substeps of a schedule**, the first numbered `index`: each beyond the
`driftSubstepLimit`th returns `drift_too_many_substeps`, and the first that fails ends them. -/
def carry : ℕ → List Substep → Carried K → Except ℕ (Carried K)
  | _, [], state => .ok state
  | index, choice :: rest, state =>
    if driftSubstepLimit ≤ index then .error driftTooManySubsteps
    else
      match substep floor data solid faces root limits shape state choice with
      | .error status => .error status
      | .ok next => carry (index + 1) rest next

/-- **The drift advance of a cell**, as `flow_drift_advance_cell`, with the kernel's schedule:
the center and axis it was handed for a fixed cell and for one that fails, with the status of the
failure, and otherwise the center and axis after the schedule's substeps. -/
def advance (fixed : Bool) (position direction : Vec K) (L r : K) (schedule : List Substep) :
    Moved K :=
  if fixed then ⟨position, direction, driftOk⟩
  else
    match carry floor data solid faces root limits (shapeFactor L r) 0 schedule
        ⟨position, direction, data.dt⟩ with
    | .ok state => ⟨state.position, state.direction, driftOk⟩
    | .error status => ⟨position, direction, status⟩

end Flow.Kernels

end MicroSimulator

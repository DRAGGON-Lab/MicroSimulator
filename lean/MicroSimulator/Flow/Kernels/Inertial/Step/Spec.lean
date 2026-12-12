module

public import Mathlib.Data.Nat.Notation /- ℕ -/

/-!
# The length of a step of a flow with inertia

An inertial advance covers its duration `T` in fluid steps, and chooses the length of each one
on the host, in code that every backend shares. This module specifies that choice, from what it
is handed: the fluid's density, the step a caller states, the Courant number `c`, the smallest
grid spacing `h`, the greatest speed `s` among the face velocities, the duration, and what
remains of it.

A fluid without density takes the whole duration. A fluid with density takes the stated step
where it is positive, and otherwise starts from the whole duration and halves it while it
exceeds the *limit*

  `c h / s`,   or `T` where `s` is not positive.

Either way a step that exceeds what remains by more than one part in `10⁵` is cut to what
remains.

The halving is a loop with no cap in the engine. The specification halves at most
`halvingFuel` times. Over binary64 from binary32 inputs the loop never runs that long: the
duration is below `2¹²⁸` and the limit `c h / s` above `2⁻⁴²⁶`, so it stops within `555`
halvings. `Flow.Kernels.Inertial.Step.Bridge` proves the specification is the step of
`InertialAdvance` wherever the halving reaches the limit within that count.

The definition follows the engine's order of operations: the limit is `c` times `h`, over `s`,
and each halving multiplies by one half. The engine computes it in `inertial_step_length`, in
`cpp/core/flow_resolved_system.hpp`, which `advance_inertial_port_flow` calls for the three
backends.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

variable {K : Type*} [Add K] [Mul K] [Div K] [Zero K] [One K] [OfNat K 2] [OfNat K 100000] [LT K]
  [DecidableRel (α := K) (· < ·)]

/-- **The most halvings** the specification takes, more than any binary64 input needs. -/
def halvingFuel : ℕ := 1024

/-- **The limit on a step**: `c h / s` for the Courant number `c`, the spacing `h`, and the
greatest speed `s`, or the whole duration where the speed is not positive. -/
def inertialStepLimit (courant spacing speed duration : K) : K :=
  if 0 < speed then courant * spacing / speed else duration

/-- **The halving loop**, at most `fuel` times: while the step exceeds the limit, it is
multiplied by one half. -/
def halveWithin (limit : K) : ℕ → K → K
  | 0, step => step
  | fuel + 1, step => if limit < step then halveWithin limit fuel (step * (1 / 2)) else step

/-- **The step an inertial advance takes**: for a fluid with density, the stated step where it
is positive and otherwise the duration halved to within the limit, cut to what remains where it
exceeds that by more than one part in `10⁵`; for a fluid without density, the whole duration. -/
def inertialStepLength (density stated courant spacing speed duration remaining : K) : K :=
  if 0 < density then
    let uncut := if 0 < stated then stated
      else halveWithin (inertialStepLimit courant spacing speed duration) halvingFuel duration
    if remaining * (1 + 1 / 100000) < uncut then remaining else uncut
  else duration

end Flow.Kernels

end MicroSimulator

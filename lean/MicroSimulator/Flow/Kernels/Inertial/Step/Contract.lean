module

public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Inertial.Step.Spec /- Flow.Kernels.inertialStepLength -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the length of an inertial step

`inertial_step_length` returns `Flow.Kernels.inertialStepLength`. It is host code that every
backend shares, so the contract names the CPU's function only, in the binary64 arithmetic it
computes in, from binary32 parameters and the binary64 remainder of the duration.

The step is the stated step, the duration, a halving of the duration, or the remainder, and none
of them is rounded: a binary32 value widens to binary64 exactly, and multiplying by one half is
exact in binary64 for every step the halving reaches, since the loop stops at no less than half
the limit, above `2⁻⁴²⁷`. So the contract allows `k = 0` roundings: the step must be exact. Its
bound is `B = |Δt|`.

The rounded values are in the decisions. The limit `c h / s` takes one rounding, the division:
`c h` is a product of two binary32 values, exact in binary64. The cut compares against
`remaining (1 + 10⁻⁵)`, whose constant `10⁻⁵`, sum, and product are rounded. A decision taken
on a rounded value can differ from the specification's only where the exact value is within
rounding of the threshold, so the oracle refuses a case in which a halving or the cut is within
`2⁻⁴⁰` of its threshold, relative to the threshold, unless the limit is exact in binary64 and the
halving meets it exactly.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The inputs of the inertial step**, as `inertial_step_length` is handed them, each one
value. -/
structure InertialStepBuffers (K : Type*) where
  /-- `density`, the fluid's density -/
  density : K
  /-- `time_step`, the step a caller states, or zero -/
  stated : K
  /-- `courant`, the Courant number -/
  courant : K
  /-- `spacing`, the smallest grid spacing -/
  spacing : K
  /-- `speed`, the greatest speed among the face velocities, which `fastest` returns -/
  speed : K
  /-- `duration`, the duration of the advance -/
  duration : K
  /-- `remaining`, what remains of the duration -/
  remaining : K

section InertialStep

variable {K : Type*} [Add K] [Mul K] [Div K] [Zero K] [One K] [OfNat K 2] [OfNat K 100000]
  [LT K] [DecidableRel (α := K) (· < ·)] [Inhabited K]

/-- **The inertial step as a buffer of one value.** -/
def inertialStepBuffer (buffers : InertialStepBuffers K) : Array K :=
  #[inertialStepLength buffers.density buffers.stated buffers.courant buffers.spacing
    buffers.speed buffers.duration buffers.remaining]

/-- **On buffers the step is the specification**: its one value is
`Flow.Kernels.inertialStepLength` of the inputs. -/
theorem inertialStepBuffer_zero (buffers : InertialStepBuffers K) :
    (inertialStepBuffer buffers)[0]! =
      inertialStepLength buffers.density buffers.stated buffers.courant buffers.spacing
        buffers.speed buffers.duration buffers.remaining :=
  rfl

end InertialStep

/-- **The bound of the inertial step**, `B = |Δt|`. -/
def inertialStepBoundBuffer (buffers : InertialStepBuffers ℚ) : Array ℚ :=
  (inertialStepBuffer buffers).map (|·|)

/-- **The contract of the inertial step.** Host code that every backend shares, which the CPU
computes in binary64. -/
def inertialStepContract : KernelContract where
  kernel := "inertial_step"
  specification := ``MicroSimulator.Flow.Kernels.inertialStepLength
  sources := [⟨"cpu", "cpp/core/flow_resolved_system.hpp", "inertial_step_length", 53⟩]
  arguments := [
    ⟨"density", .scalar, .f32⟩, ⟨"time_step", .scalar, .f32⟩, ⟨"courant", .scalar, .f32⟩,
    ⟨"spacing", .scalar, .f32⟩, ⟨"speed", .scalar, .f32⟩, ⟨"duration", .scalar, .f32⟩,
    ⟨"remaining", .scalar, .f64⟩]
  outputs := [⟨"step", .scalar, 0⟩]

end Flow.Kernels

end MicroSimulator

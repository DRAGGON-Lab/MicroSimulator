module

public import MicroSimulator.Engine.Buffer /- faceField, faceBuffer -/
public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Inertial.TwoStep.Spec /- Flow.Kernels.twoStepInherited -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the time difference of an inertial step

`inertial_weight` returns `Flow.Kernels.twoStepSecondOrder`, the rate `Flow.Kernels.twoStepRate`,
and `Flow.Kernels.twoStepInertia`, and `inertial_inherited`, handed that weight, returns
`Flow.Kernels.twoStepInherited` at every face. They are host code that every backend shares, so the
contract names the CPU's function only, in the binary64 arithmetic it computes in. The density,
the viscosity, the velocities, and the momentum flux are binary32; the step and the step before
it are binary64.

* Whether the step differences over two steps is a decision, which must be exact: `k = 0`. The
  difference of the two steps and the tolerance `10⁻⁴ Δt` are rounded, so the oracle refuses a
  case in which the difference is within `2⁻⁴⁰` of the tolerance, relative to the tolerance.
* The rate `ρ / (μ Δt)` takes two roundings, the product and the quotient, and the inertia one
  more for the weight `3/2`. So the inertia allows `k = 3` against `B = |inertia|`.
* What a step over two steps inherits is
  `rate (2 uⁿ - 1/2 uⁿ⁻¹) - (ρ/μ) (2 cⁿ - cⁿ⁻¹)`. Doubling and halving are exact. The first term
  takes the two roundings of the rate, the difference, and the product, four; the second the
  quotient `ρ/μ`, the difference, and the product, three; the subtraction one more. So it allows
  `k = 5` against `B = |rate| (|2 uⁿ| + |1/2 uⁿ⁻¹|) + |ρ/μ| (|2 cⁿ| + |cⁿ⁻¹|)`. Over one step it
  is `rate uⁿ - (ρ/μ) cⁿ`, at most four roundings, against `B = |rate uⁿ| + |(ρ/μ) cⁿ|`.

The engine hands the inertia to the momentum operator, and adds what the step inherits to the
forcing, in binary32. Those roundings belong to the assembly of the step's system, not to these
functions, and the contract of the momentum operator takes its drag as exact binary32 input.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The inputs of the time difference**, as the advance hands them to `inertial_weight` and
`inertial_inherited`: the scalars of the step, and the velocities and momentum flux one value a
face in the layout of `Layout`. -/
structure TwoStepBuffers (K : Type*) where
  /-- `density`, the fluid's density -/
  density : K
  /-- `viscosity`, the fluid's viscosity -/
  viscosity : K
  /-- `step`, the length of the step -/
  step : K
  /-- `has_previous`, whether a step comes before this one -/
  hasPrevious : Bool
  /-- `previous_step`, the length of the step before -/
  previousStep : K
  /-- `moving`, the velocity one step back -/
  moving : Array K
  /-- `before`, the velocity two steps back -/
  before : Array K
  /-- `carried`, the momentum flux of `moving` -/
  carried : Array K
  /-- `previous_carried`, the momentum flux of `before` -/
  previousCarried : Array K

section TwoStep

variable {K : Type*} [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [One K] [OfNat K 2] [OfNat K 3]
  [OfNat K 10000] [Max K] [LE K] [LT K] [DecidableRel (α := K) (· ≤ ·)]
  [DecidableRel (α := K) (· < ·)] [Inhabited K]

variable (buffers : TwoStepBuffers K)

/-- Whether the step of the buffers differences over two steps. -/
def TwoStepBuffers.secondOrder : Bool :=
  twoStepSecondOrder buffers.density buffers.step buffers.hasPrevious buffers.previousStep

/-- The rate of the step of the buffers. -/
def TwoStepBuffers.rate : K :=
  twoStepRate buffers.density buffers.viscosity buffers.step

/-- **The inertia as a buffer of one value.** -/
def twoStepInertiaBuffer : Array K :=
  #[twoStepInertia buffers.density buffers.rate buffers.secondOrder]

/-- **What a step inherits on flat buffers**: `Flow.Kernels.twoStepInherited` at the face of each
flat index. -/
def twoStepInheritedBuffer (s : Shape) : Array K :=
  faceBuffer s fun component i =>
    twoStepInherited buffers.density buffers.viscosity buffers.rate buffers.secondOrder
      (faceField s buffers.before component i) (faceField s buffers.moving component i)
      (faceField s buffers.previousCarried component i) (faceField s buffers.carried component i)

omit [OfNat K 3] in
/-- **On buffers what a step inherits is the specification**: at the flat index of a face it is
`Flow.Kernels.twoStepInherited` of the values the buffers hold at that face. -/
theorem twoStepInheritedBuffer_faceIndex (s : Shape) (component : Fin 3) (i : s.Faces component) :
    (twoStepInheritedBuffer buffers s)[s.faceIndex component i]! =
      twoStepInherited buffers.density buffers.viscosity buffers.rate buffers.secondOrder
        (faceField s buffers.before component i) (faceField s buffers.moving component i)
        (faceField s buffers.previousCarried component i)
        (faceField s buffers.carried component i) :=
  faceBuffer_faceIndex _ _ component i

/-- **On buffers the inertia is the specification.** -/
theorem twoStepInertiaBuffer_zero :
    (twoStepInertiaBuffer buffers)[0]! =
      twoStepInertia buffers.density buffers.rate buffers.secondOrder :=
  rfl

end TwoStep

/-- **The bound of what a step inherits at a face**,
`|rate| (|2 uⁿ| + |1/2 uⁿ⁻¹|) + |ρ/μ| (|2 cⁿ| + |cⁿ⁻¹|)` over two steps and
`|rate uⁿ| + |(ρ/μ) cⁿ|` over one. -/
def twoStepInheritedBound (density viscosity rate : ℚ) (secondOrder : Bool)
    (before moving previousCarried carried : ℚ) : ℚ :=
  if secondOrder then
    |rate| * (|2 * moving| + |1 / 2 * before|)
      + |density / viscosity| * (|2 * carried| + |previousCarried|)
  else |rate * moving| + |density / viscosity * carried|

/-- **The bound of what a step inherits on flat buffers.** -/
def twoStepInheritedBoundBuffer (buffers : TwoStepBuffers ℚ) (s : Shape) : Array ℚ :=
  faceBuffer s fun component i =>
    twoStepInheritedBound buffers.density buffers.viscosity buffers.rate buffers.secondOrder
      (faceField s buffers.before component i) (faceField s buffers.moving component i)
      (faceField s buffers.previousCarried component i) (faceField s buffers.carried component i)

/-- **The contract of the time difference.** Host code that every backend shares, which the CPU
computes in binary64. -/
def twoStepContract : KernelContract where
  kernel := "inertial_two_step"
  specification := ``MicroSimulator.Flow.Kernels.twoStepInherited
  sources := [⟨"cpu", "cpp/core/flow_resolved_system.hpp", "inertial_inherited", 53⟩]
  arguments := [
    ⟨"density", .scalar, .f32⟩, ⟨"viscosity", .scalar, .f32⟩, ⟨"step", .scalar, .f64⟩,
    ⟨"has_previous", .scalar, .u8⟩, ⟨"previous_step", .scalar, .f64⟩,
    ⟨"moving", .faces, .f32⟩, ⟨"before", .faces, .f32⟩, ⟨"carried", .faces, .f32⟩,
    ⟨"previous_carried", .faces, .f32⟩]
  outputs := [⟨"second_order", .scalar, 0⟩, ⟨"inertia", .scalar, 3⟩, ⟨"inherited", .faces, 5⟩]

end Flow.Kernels

end MicroSimulator

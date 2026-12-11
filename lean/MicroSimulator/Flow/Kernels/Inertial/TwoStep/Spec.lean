module

public import MicroSimulator.Engine.Arithmetic /- Engine.magnitude -/
public import Mathlib.Data.Nat.Notation /- ℕ -/

/-!
# The time difference of a step of a flow with inertia

Each fluid step of an inertial advance solves the block system of the resolved flow with an
*inertia* added to the drag of every face, and with what the step *inherits* from the steps
before it on the right-hand side. The host computes both, in code that every backend shares,
from the fluid's density `ρ` and viscosity `μ`, the step `Δt`, the step before it, and on every
face the velocities `uⁿ` and `uⁿ⁻¹` of the two steps before and the momentum flux `cⁿ` and
`cⁿ⁻¹` they carry. This module specifies them.

A step differences time over two steps where the fluid has density, there is a step before it,
and that step's length is within one part in `10⁴` of this one's:

  `|Δtⁿ⁻¹ - Δt| ≤ 10⁻⁴ Δt`.

Otherwise it differences over one. With `rate = ρ / (μ Δt)`, the inertia is `3/2 rate` over two
steps and `rate` over one, and zero for a fluid without density. What a step inherits at a face
is, over two steps,

  `rate (2 uⁿ - 1/2 uⁿ⁻¹) - (ρ/μ) (2 cⁿ - cⁿ⁻¹)`,

and over one `rate uⁿ - (ρ/μ) cⁿ`. A step over one reads neither `uⁿ⁻¹` nor `cⁿ⁻¹`. A fluid
without density has a rate of zero, so it inherits zero.

The definitions follow the engine's order of operations, with `|x|` as `magnitude`, the larger
of `x` and `-x`. `Flow.Kernels.Inertial.TwoStep.Bridge` proves that, over `ℝ`, they are the inertia
and the right-hand side of `InertialAdvance` and `SteppingStability`, so the step is the backward
difference and the extrapolation of `Stepping`, and the energy bounds of `SteppingStability` hold
of it. The engine
computes them in `inertial_weight` and `inertial_inherited`, in
`cpp/core/flow_resolved_system.hpp`, which `advance_inertial_port_flow` calls for the three
backends.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K : Type*} [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [One K] [OfNat K 2] [OfNat K 3]
  [OfNat K 10000] [Max K] [LE K] [LT K] [DecidableRel (α := K) (· ≤ ·)]
  [DecidableRel (α := K) (· < ·)]

/-- **Whether a step differences over two steps**: the fluid has density, a step comes before
it, and that step's length is within one part in `10⁴` of this one's. -/
def twoStepSecondOrder (density step : K) (hasPrevious : Bool) (previousStep : K) : Bool :=
  decide (0 < density) && hasPrevious &&
    decide (magnitude (previousStep - step) ≤ 1 / 10000 * step)

/-- **The rate of a step**, `ρ / (μ Δt)`. -/
def twoStepRate (density viscosity step : K) : K :=
  density / (viscosity * step)

/-- **The inertia a step adds** to every face of the momentum operator: the rate times `3/2`
over two steps and `1` over one, and zero for a fluid without density. -/
def twoStepInertia (density rate : K) (secondOrder : Bool) : K :=
  if 0 < density then (if secondOrder then 3 / 2 else 1) * rate else 0

/-- **What a step inherits at a face**, from the velocities `moving` one step back and `before`
two, and the momentum flux `carried` and `previousCarried` of each. -/
def twoStepInherited (density viscosity rate : K) (secondOrder : Bool)
    (before moving previousCarried carried : K) : K :=
  if secondOrder then
    rate * (2 * moving - 1 / 2 * before) - density / viscosity * (2 * carried - previousCarried)
  else rate * moving - density / viscosity * carried

end Flow.Kernels

end MicroSimulator

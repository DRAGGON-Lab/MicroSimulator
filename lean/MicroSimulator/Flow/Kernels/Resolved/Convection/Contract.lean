module

public import MicroSimulator.Engine.Buffer /- faceField, faceBuffer -/
public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Resolved.Convection.Spec /- Flow.Kernels.convection -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the convective term

`resolved_flow_convection` returns `Flow.Kernels.convection` at every face. On a face that carries
flow the value is a sum, over at most three axes, of a difference of two fluxes over a spacing.
A flux through a side is the advecting velocity `a` times the upwind velocity `u` with its
increment `δ`, or nothing on a wall, or at the end of a row the face's own velocity squared. So
the terms of the value are `a u / h` and `a δ / h` of each side, and `x² / h` of each end.

The roundings on the longest path, every operation counted, those exact by a power of two
included:

* `a` takes two, the sum and the half, along the component's axis, and three across it, two sums
  from zero and the quotient by the count;
* `δ` takes twelve: `ahead` and `behind` one each, the ratio one more, so three; `2 r` four, and
  `1 + r` four, its two terms being positive; their quotient adds both and one, nine; the half
  ten; and the product with `ahead`, which has one of its own, twelve;
* `u + δ` one, and its product with `a` one, so `a δ` takes seventeen;
* the difference of the two fluxes one, the quotient by the spacing one, and the sum over three
  axes from zero three.

So the contract allows `k = 22` roundings against the bound

  `B = Σ_axis (b_upper + b_lower) / |h|`,   `b = |a| (|u| + |δ|)`, or `x²` at an end,

over the axes along which the grid is more than one site deep, with `b = 0` on a wall. The
spacings are handed over in binary32 and are exact there in every case, so they add no rounding.
The branches compare the advecting velocity with zero and the two differences with each other;
on inputs whose sums and differences are exact, as dyadic inputs are, the kernel takes the
branches the specification takes. A face that carries no flow returns zero, and its bound is
zero: the kernel must return zero exactly.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine _root_.MicroSimulator.Lattice

/-- **The buffers of the convective term**, as `resolved_flow_convection` is handed them: the
velocities, which faces carry flow, and which exist, one value a face in the layout of
`Layout`. -/
structure ConvectionBuffers (K : Type*) where
  /-- `velocity`, the velocity of each face -/
  velocity : Array K
  /-- `active`, whether each face carries flow -/
  active : Array Bool
  /-- `exists`, whether each face exists -/
  present : Array Bool

section Convection

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [OfNat K 2] [LE K] [LT K]
  [DecidableEq K] [DecidableRel (α := K) (· ≤ ·)] [DecidableRel (α := K) (· < ·)] [Inhabited K]

/-- **The convective term on flat buffers**: `Flow.Kernels.convection` at the face of each flat
index. -/
def convectionBuffer (grid : Grid K) (buffers : ConvectionBuffers K) : Array K :=
  faceBuffer grid.shape fun component i =>
    convection grid (faceField grid.shape buffers.velocity) (faceField grid.shape buffers.active)
      (faceField grid.shape buffers.present) component i

/-- **On buffers the convective term is the specification**: at the flat index of a face it is
`Flow.Kernels.convection` at that face, of the fields the buffers hold. -/
theorem convectionBuffer_faceIndex (grid : Grid K) (buffers : ConvectionBuffers K)
    (component : Fin 3) (i : grid.shape.Faces component) :
    (convectionBuffer grid buffers)[grid.shape.faceIndex component i]! =
      convection grid (faceField grid.shape buffers.velocity)
        (faceField grid.shape buffers.active) (faceField grid.shape buffers.present)
        component i :=
  faceBuffer_faceIndex _ _ component i

end Convection

section Bound

variable (grid : Grid ℚ) (velocity : FaceField grid.shape ℚ)
  (active present : FaceField grid.shape Bool)

/-- **The bound of the flux through a side**, `|a| (|u| + |δ|)`, and zero on a wall. -/
def sideFluxBound (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : ℚ :=
  if sideOnWall grid present component place axis then 0
  else
    |sideCarrier grid velocity component place axis| *
      (|sideUpwind grid velocity component place axis| +
        |sideIncrement (sideUpwind grid velocity component place axis)
          (sideDownwind grid velocity component place axis)
          (sideFar grid velocity present component place axis)|)

/-- **The bound of the flux through the upper side**, or of the end's, `x²`. -/
def upperFluxBound (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : ℚ :=
  if place axis + 1 < grid.shape.faceDim component axis then
    sideFluxBound grid velocity present component place axis
  else |endFlux grid velocity component place axis|

/-- **The bound of the flux through the lower side**, or of the end's, `x²`. -/
def lowerFluxBound (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : ℚ :=
  if 0 < place axis then sideFluxBound grid velocity present component (stepDown place axis) axis
  else |endFlux grid velocity component place axis|

/-- **The bound of the convective term at a face**, `B = Σ_axis (b_upper + b_lower) / |h|` over
the axes along which the grid is more than one site deep, and zero on a face that carries no
flow. -/
def convectionBound (component : Fin 3) (i : grid.shape.Faces component) : ℚ :=
  if active component i then
    axes.foldl (fun total axis =>
        if grid.shape.dim axis = 1 then total
        else total + (upperFluxBound grid velocity present component (coordinate i) axis +
          lowerFluxBound grid velocity present component (coordinate i) axis) /
          |grid.spacing axis|)
      0
  else 0

end Bound

/-- **The bound of the convective term on flat buffers.** -/
def convectionBoundBuffer (grid : Grid ℚ) (buffers : ConvectionBuffers ℚ) : Array ℚ :=
  faceBuffer grid.shape fun component i =>
    convectionBound grid (faceField grid.shape buffers.velocity)
      (faceField grid.shape buffers.active) (faceField grid.shape buffers.present) component i

/-- **The contract of the convective term.** The CPU computes it in binary64 from binary32
inputs, and the GPU backends in binary32. -/
def convectionContract : KernelContract where
  kernel := "resolved_flow_convection"
  specification := ``MicroSimulator.Flow.Kernels.convection
  sources := [
    ⟨"cpu", "cpp/core/flow_resolved_system.hpp", "apply_resolved_convection", 53⟩,
    ⟨"metal", "cpp/metal/kernels/flow.metal", "resolved_flow_convection", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow.cu", "resolved_flow_convection", 24⟩]
  arguments := [
    ⟨"velocity", .faces, .f32⟩, ⟨"active", .faces, .u8⟩, ⟨"exists", .faces, .u8⟩]
  outputs := [⟨"output", .faces, 22⟩]

end Flow.Kernels

end MicroSimulator

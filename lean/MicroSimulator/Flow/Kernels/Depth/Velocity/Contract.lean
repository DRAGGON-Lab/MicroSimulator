module

public import MicroSimulator.Engine.Buffer /- faceBuffer, siteField, faceField -/
public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Depth.Velocity.Spec /- Flow.Kernels.depthVelocity -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the depth-averaged velocity

The reconstruction of the depth-averaged velocity, `depth_flow_velocity` across the engine,
returns `Flow.Kernels.depthVelocity` at every face. It reads the pressure and the mobility of every
site and the conductance and the pressure beyond every face. Each backend has its own function:
`depth_velocity` on the CPU, `depth_flow_velocity_double` on CUDA, and `depth_pair_velocity` on
Metal.

## Precision

Every backend writes the velocity in binary32, and every backend computes the face mobility in
binary32, with `harmonic_mean` of `cpp/core/flow_grid.hpp`, `cpp/cuda/kernels/flow_grid.cuh`, and
`cpp/metal/kernels/flow_grid.metal`. The output is therefore binary32-accurate on every backend,
and the contract states each backend's precision as `p = 24`. The rest of the arithmetic is
finer: binary64 on the CPU and CUDA, and on Metal pairs of binary32 words, whose `pair_subtract`,
`pair_scale`, and `pair_divide` are each within `4u²` of the exact operation on their operands,
for `u = 2⁻²⁴` (Joldes, Muller, and Popescu 2017), the last through their lemma that the first
remainder of the division is exact. An operation within `u` of its exact result in relative terms
is a factor `1 + δ` with `|δ| ≤ u`, so each operation is counted as one rounding of `2⁻²⁴`,
whatever its own precision.

## Roundings

On a face between two sites the value is

  `-m_f (p_above - p_below) / h`,   `m_f = 2 a b / (a + b)`.

The mobilities and the spacing are binary32 and the pressures are handed exactly. The face
mobility takes three roundings: the sum, the product of twice the first, which is exact, and the
second, and the quotient. Negating is exact. The difference of the pressures, the product, and
the quotient by the spacing take three more, and writing the result in binary32 one more:
the CPU and CUDA convert from binary64, and Metal adds the two words of the pair, `value.x +
value.y`. So the contract allows

  `k = 7`.

A face of the grid's boundary takes three: the difference, the product with the conductance, and
the conversion. Every rounding is relative to the exact result of its operation on its computed
operands, and no path adds two terms that were rounded apart: the sum in the face mobility adds
two mobilities that are handed exactly, and the difference two pressures that are. The computed
value is therefore `v (1 + θ)` with `|θ| ≤ γ_7` (Higham 2002, Lemma 3.1, which admits the quotient
by a rounded sum), and the bound is the value's own magnitude,

  `B = |v|`.

A face whose value is zero must return zero exactly, and does: a face mobility of two zero
mobilities is zero by its branch and of one zero mobility by its product, and equal pressures or
a zero conductance make an exact zero difference or product.

The bounds need round-to-nearest without reassociation, correctly rounded division, and no
underflow. CUDA compiles without fast math, and Metal compiles the depth-averaged library with
`safe_math_options()` in `cpp/metal/metal_flow.mm`. The oracle refuses a case with a negative
mobility, on which the sum in the face mobility could cancel, or a spacing that is not positive.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The buffers of the depth-averaged velocity**, as `depth_flow_velocity` is handed them: the
pressure and the mobility of each site, and the conductance and the pressure beyond each
face. -/
structure DepthVelocityBuffers (K : Type*) where
  /-- `pressure`, the pressure of each site -/
  pressure : Array K
  /-- `mobility`, the mobility of each site -/
  mobility : Array K
  /-- `face_conductance`, the conductance of each face to the pressure beyond it -/
  faceConductance : Array K
  /-- `face_pressure`, the pressure beyond each face -/
  facePressure : Array K

section DepthVelocity

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [OfNat K 2] [LT K]
  [DecidableRel (α := K) (· < ·)] [Inhabited K]

/-- **The depth-averaged velocity on flat buffers**: `Flow.Kernels.depthVelocity` at the face of
each flat index. -/
def depthVelocityBuffer (grid : Grid K) (buffers : DepthVelocityBuffers K) : Array K :=
  faceBuffer grid.shape fun component i =>
    depthVelocity grid (siteField grid.shape buffers.pressure)
      (siteField grid.shape buffers.mobility) (faceField grid.shape buffers.faceConductance)
      (faceField grid.shape buffers.facePressure) component i

/-- **On buffers the velocity is the specification**: at the flat index of a face it is
`Flow.Kernels.depthVelocity` at that face, of the fields the buffers hold. -/
theorem depthVelocityBuffer_faceIndex (grid : Grid K) (buffers : DepthVelocityBuffers K)
    (component : Fin 3) (i : grid.shape.Faces component) :
    (depthVelocityBuffer grid buffers)[grid.shape.faceIndex component i]! =
      depthVelocity grid (siteField grid.shape buffers.pressure)
        (siteField grid.shape buffers.mobility) (faceField grid.shape buffers.faceConductance)
        (faceField grid.shape buffers.facePressure) component i :=
  faceBuffer_faceIndex _ _ component i

end DepthVelocity

/-- **The bound of the depth-averaged velocity on flat buffers**, `B = |v|` at every face. -/
def depthVelocityBoundBuffer (grid : Grid ℚ) (buffers : DepthVelocityBuffers ℚ) : Array ℚ :=
  (depthVelocityBuffer grid buffers).map fun value => |value|

/-- **The contract of the depth-averaged velocity.** Every backend writes it in binary32 from a
face mobility in binary32, so the contract counts every operation at `p = 24`. -/
def depthVelocityContract : KernelContract where
  kernel := "depth_flow_velocity"
  specification := ``MicroSimulator.Flow.Kernels.depthVelocity
  sources := [
    ⟨"cpu", "cpp/core/flow_depth_system.hpp", "depth_velocity", 24⟩,
    ⟨"metal", "cpp/metal/kernels/flow_depth.metal", "depth_pair_velocity", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow_depth.cu", "depth_flow_velocity_double", 24⟩]
  arguments := [
    ⟨"pressure", .sites, .f64⟩, ⟨"mobility", .sites, .f32⟩,
    ⟨"face_conductance", .faces, .f32⟩, ⟨"face_pressure", .faces, .f32⟩]
  outputs := [⟨"velocity", .faces, 7⟩]

end Flow.Kernels

end MicroSimulator

module

public import MicroSimulator.Engine.Buffer /- faceField, siteField, siteBuffer -/
public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Resolved.WallShear.Spec /- Flow.Kernels.wallShear -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/
public import Mathlib.Data.Rat.Sqrt /- Rat.sqrt -/

/-!
# The contract of the wall shear stress

`resolved_flow_wall_shear` returns `Flow.Kernels.wallShear` at every site. Every backend computes it
in binary32, the CPU included. The value is the largest of the stresses of the walls beside a
site, and each stress is a product and quotient of factors that are not negative, so the sum of
the magnitudes of its terms is its own magnitude, and the bound is

  `B = |wallShear|`.

The velocities, the viscosity, the spacings, and `reach` are inputs, exact in binary32, and the
factor `2 μ` is exact. The roundings on the path to a stress are counted as factors `1 + δ` of
the relative error:

* a center `½ (u⁻ + u⁺)` is one rounding, of the sum, and its square carries it twice and adds
  one of its own: three;
* the sum of the three squares of the whole velocity adds two, five; the sum of the two squares
  of the tangential velocity adds one, four;
* the root halves the relative error of its argument, to two and a half or two, and adds one
  rounding of its own, the product by the viscosity one more, and the quotient one more.

On every backend the root and the quotient are correctly rounded: CUDA compiles without fast
math, and Metal compiles the resolved flow library with `safe_math_options()`. So a stress over
`reach` is within `5.5 u` of its value and a stress over the spacing within `5 u`, with `u` the
unit roundoff. The largest of computed stresses is within the largest of their errors of the
largest stress, so the contract allows `k = 6` for every backend. A solid site, and a site with
no wall beside it, returns zero, and its bound is zero: the kernel must return zero exactly.

The arguments are in the order of the Metal kernel: the three flags of periodic axes and the
viscosity are the members of `WallShearData`, each a scalar. The CUDA kernel takes `reach`
before its output and the same scalars as `WallShearParameters`.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The buffers of the wall shear stress**, as `resolved_flow_wall_shear` is handed them: the
velocity of each face, which sites are fluid, which axes are periodic, the viscosity, and the
distance of each site's center from a solid wall, in the layout of `Layout`. -/
structure WallShearBuffers (K : Type*) where
  /-- `velocity`, the velocity of each face -/
  velocity : Array K
  /-- `fluid`, whether each site is fluid -/
  fluid : Array Bool
  /-- `periodic_x`, `periodic_y`, `periodic_z`, whether each axis is periodic -/
  periodic : Fin 3 → Bool
  /-- `viscosity`, `μ` -/
  viscosity : K
  /-- `reach`, the distance of each site's center from a solid wall, or zero -/
  reach : Array K

section WallShear

variable {K : Type*} [Add K] [Mul K] [Div K] [Zero K] [One K] [Max K] [LT K] [DecidableEq K]
  [DecidableRel (α := K) (· < ·)] [Inhabited K]

/-- **The wall shear stress on flat buffers**: `Flow.Kernels.wallShear` at the site of each flat
index. -/
def wallShearBuffer (grid : Grid K) (root : K → K) (buffers : WallShearBuffers K) : Array K :=
  siteBuffer grid.shape fun i =>
    wallShear grid root (faceField grid.shape buffers.velocity)
      (siteField grid.shape buffers.fluid) buffers.periodic buffers.viscosity
      (siteField grid.shape buffers.reach) i

/-- **On buffers the stress is the specification**: at the flat index of a site it is
`Flow.Kernels.wallShear` at that site, of the fields the buffers hold. -/
theorem wallShearBuffer_siteIndex (grid : Grid K) (root : K → K) (buffers : WallShearBuffers K)
    (i : grid.shape.Sites) :
    (wallShearBuffer grid root buffers)[grid.shape.siteIndex i]! =
      wallShear grid root (faceField grid.shape buffers.velocity)
        (siteField grid.shape buffers.fluid) buffers.periodic buffers.viscosity
        (siteField grid.shape buffers.reach) i :=
  siteBuffer_siteIndex _ _ i

end WallShear

/-- **The bound of the wall shear stress on flat buffers**, `B = |wallShear|` at each site, with
the root of `Rat.sqrt`. -/
def wallShearBoundBuffer (grid : Grid ℚ) (buffers : WallShearBuffers ℚ) : Array ℚ :=
  (wallShearBuffer grid Rat.sqrt buffers).map fun value => |value|

/-- **The contract of the wall shear stress.** Every backend computes it in binary32. -/
def wallShearContract : KernelContract where
  kernel := "resolved_flow_wall_shear"
  specification := ``MicroSimulator.Flow.Kernels.wallShear
  sources := [
    ⟨"cpu", "cpp/core/flow_resolved_system.hpp", "site_wall_shear", 24⟩,
    ⟨"metal", "cpp/metal/kernels/flow.metal", "resolved_flow_wall_shear", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow.cu", "resolved_flow_wall_shear", 24⟩]
  arguments := [
    ⟨"velocity", .faces, .f32⟩, ⟨"fluid", .sites, .u8⟩, ⟨"periodic_x", .scalar, .u8⟩,
    ⟨"periodic_y", .scalar, .u8⟩, ⟨"periodic_z", .scalar, .u8⟩, ⟨"viscosity", .scalar, .f32⟩,
    ⟨"reach", .sites, .f32⟩]
  outputs := [⟨"shear", .sites, 6⟩]

end Flow.Kernels

end MicroSimulator

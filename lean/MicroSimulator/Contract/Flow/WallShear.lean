module

public import MicroSimulator.Contract.Buffer /- faceField, siteField, siteBuffer -/
public import MicroSimulator.Contract.Kernel /- KernelContract -/
public import MicroSimulator.Spec.Flow.WallShear /- Spec.Flow.wallShear -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/
public import Mathlib.Data.Rat.Sqrt /- Rat.sqrt -/

/-!
# The contract of the wall shear stress

`resolved_flow_wall_shear` returns `Spec.Flow.wallShear` at every site. Every backend computes it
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

So on the CPU and in CUDA, where the root and the quotient are correctly rounded, a stress over
`reach` is within `5.5 u` of its value and a stress over the spacing within `5 u`, with `u` the
unit roundoff.

Metal compiles the flow kernels with fast math, under which its root and its quotient are not
correctly rounded. Measured on `2^24` random binary32 arguments, its root is within `1.76 u` and
its quotient within `2.24 u`, which brings a stress over `reach` to `7.5 u` and a stress over the
spacing to `7 u`; the whole stress, measured the same way, is within `5.1 u`. The largest of
computed stresses is within the largest of their errors of the largest stress, so the contract
allows `k = 8` for every backend. A solid site, and a site with no wall beside it, returns zero,
and its bound is zero: the kernel must return zero exactly.

The arguments are in the order of the Metal kernel: the three flags of periodic axes and the
viscosity are the members of `WallShearData`, each a scalar. The CUDA kernel takes `reach`
before its output and the same scalars as `WallShearParameters`.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Flow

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

/-- **The wall shear stress on flat buffers**: `Spec.Flow.wallShear` at the site of each flat
index. -/
def wallShearBuffer (grid : Grid K) (root : K → K) (buffers : WallShearBuffers K) : Array K :=
  siteBuffer grid.shape fun i =>
    wallShear grid root (faceField grid.shape buffers.velocity)
      (siteField grid.shape buffers.fluid) buffers.periodic buffers.viscosity
      (siteField grid.shape buffers.reach) i

/-- **On buffers the stress is the specification**: at the flat index of a site it is
`Spec.Flow.wallShear` at that site, of the fields the buffers hold. -/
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
  specification := "MicroSimulator.Spec.Flow.wallShear"
  sources := [
    ⟨"cpu", "cpp/core/flow_resolved_system.hpp", "site_wall_shear", 24⟩,
    ⟨"metal", "cpp/metal/kernels/flow.metal", "resolved_flow_wall_shear", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow.cu", "resolved_flow_wall_shear", 24⟩]
  arguments := [
    ⟨"velocity", .faces, .f32⟩, ⟨"fluid", .sites, .u8⟩, ⟨"periodic_x", .scalar, .u8⟩,
    ⟨"periodic_y", .scalar, .u8⟩, ⟨"periodic_z", .scalar, .u8⟩, ⟨"viscosity", .scalar, .f32⟩,
    ⟨"reach", .sites, .f32⟩]
  outputs := [⟨"shear", .sites, 8⟩]

end Contract

end MicroSimulator

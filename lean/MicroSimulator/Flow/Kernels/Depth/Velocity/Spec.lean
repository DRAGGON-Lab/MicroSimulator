module

public import MicroSimulator.Engine.Grid /- Grid, FaceField, SiteField -/

/-!
# The velocity of the depth-averaged solver

Once the depth-averaged solver has the pressure at every site, it reconstructs the velocity on
every face of the grid. This module specifies what the reconstruction must return at each face,
from what it is handed: the pressure and the mobility of each site, and for each face a
conductance and a pressure beyond it, which the assembly of `DepthAveragedFlowSystem` gives the
open faces of the grid's boundary and leaves zero elsewhere.

A face with a site on each side carries the flux of Darcy's law: the *face mobility*, the
harmonic mean of the two sites' mobilities, `2 a b / (a + b)` and zero where their sum is not
positive, times the fall of the pressure across the face over the spacing,

  `-m_f (p_above - p_below) / h`.

A face at either end of the grid, with a site on one side alone, carries its conductance times
the pressure beyond it less the pressure of its site,

  `c_f (p_f - p_site)`,

which is zero on a closed face, whose conductance is zero. A face of a grid with no site on
either side, which a grid with sites along every axis does not have, carries nothing.

The definition follows the order of operations of the CPU and CUDA: the face mobility as
`harmonic_mean` computes it, the sum first, then twice the first mobility, times the second, over
the sum; its negation times the difference of the pressures; and that over the spacing. Metal
multiplies the reversed difference, `p_below - p_above`, by the face mobility, which is the same
over the real numbers and takes the same roundings, since negating is exact.

`Flow.Kernels.Depth.Velocity.Bridge` proves that over `ℝ` the definition is the flux
`shallowFaceFlux` of `PressureRise` on a face between two sites, and that what it carries out of a
site through its six faces is the site's row of the depth-averaged operator. The engine computes it
as `depth_velocity` in `cpp/core/flow_depth_system.hpp` on the CPU, as `depth_flow_velocity_double`
in `cpp/cuda/kernels/flow_depth.cu`, and as `depth_pair_velocity` in
`cpp/metal/kernels/flow_depth.metal`, each with `harmonic_mean` in binary32.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [OfNat K 2] [LT K]
  [DecidableRel (α := K) (· < ·)]

/-- **The mobility of a face**, the harmonic mean of the mobilities on its two sides, as
`harmonic_mean`: twice the first times the second over their sum, and zero where the sum is not
positive. -/
def faceMobility (first second : K) : K :=
  let sum := first + second
  if 0 < sum then 2 * first * second / sum else 0

variable (grid : Grid K) (pressure : SiteField grid.shape K) (mobility : SiteField grid.shape K)
  (faceConductance : FaceField grid.shape K) (facePressure : FaceField grid.shape K)

/-- **What an exterior face carries**: its conductance times the pressure beyond it less the
pressure of its site. -/
def exteriorVelocity (component : Fin 3) (i : grid.shape.Faces component)
    (site : grid.shape.Sites) : K :=
  faceConductance component i * (facePressure component i - pressure site)

/-- **The depth-averaged velocity at a face.** Between two sites, the negated face mobility times
the pressure above less the pressure below, over the spacing of the face's own axis; at an end of
the grid, what the exterior face carries from its one site; and zero with no site on either
side. -/
def depthVelocity (component : Fin 3) (i : grid.shape.Faces component) : K :=
  match grid.shape.lowerSite component i, grid.shape.upperSite component i with
  | some lower, some upper =>
    -faceMobility (mobility lower) (mobility upper) * (pressure upper - pressure lower) /
      grid.spacing component
  | none, some upper =>
    exteriorVelocity grid pressure faceConductance facePressure component i upper
  | some lower, none =>
    exteriorVelocity grid pressure faceConductance facePressure component i lower
  | none, none => 0

end Flow.Kernels

end MicroSimulator

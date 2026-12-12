module

public import MicroSimulator.Engine.Grid /- Grid, FaceField, SiteField -/

/-!
# The pressure gradient

The resolved solver takes the gradient of a field on the sites, the pressures, onto the faces,
in every step of its outer iteration. This module specifies what the gradient must return at
each face, from what it is handed: the pressures, which sites are fluid, which faces carry flow,
and the grid.

A face of the component along an axis stands between two sites along that axis: the site below
it, one coordinate lower along the axis, and the site above it, at the face's own coordinates.
A face at either end of the grid has a site on one side only. On a face that carries flow the
gradient is the difference of the pressures above and below over the spacing of the axis,

  `(p_above - p_below) / h`,

where the pressure on a side counts as zero if the site there is solid or there is no site. On
any other face the gradient is zero.

The definition follows the kernels' order of operations: the two sides are read, each masked by
the site's fluid mask, and the difference is divided by the spacing. The kernels divide by the
spacing itself, not by a precomputed inverse.

`DivergenceGradient` states the gradient over `ℝ` along one axis, as `axisGradient`, and proves
it is the negative transpose of the divergence. `Flow.Kernels.Resolved.Gradient.Bridge` proves that
the definition here, taken over `ℝ`, is that gradient along each axis, so the relation holds of this
specification. The engine computes it as `gradient_value` in `cpp/metal/kernels/flow.metal` and
`cpp/cuda/kernels/flow.cu`, run by the kernel `resolved_flow_gradient`, and as
`resolved_gradient` in `cpp/core/flow_resolved_system.hpp` on the CPU.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K : Type*} [Sub K] [Div K] [Zero K]

variable (grid : Grid K) (pressure : SiteField grid.shape K) (fluid : SiteField grid.shape Bool)
  (active : FaceField grid.shape Bool)

/-- **The pressure a face reads on one side**: the pressure of the site there if it is fluid,
and zero if it is solid or there is no site. -/
def sidePressure (site : Option grid.shape.Sites) : K :=
  match site with
  | some j => if fluid j then pressure j else 0
  | none => 0

/-- **The pressure gradient at a face.** On a face that carries flow, the pressure above less the
pressure below, over the spacing of the face's own axis; zero on any other face. -/
def gradient (component : Fin 3) (i : grid.shape.Faces component) : K :=
  if active component i then
    (sidePressure grid pressure fluid (grid.shape.upperSite component i) -
        sidePressure grid pressure fluid (grid.shape.lowerSite component i)) /
      grid.spacing component
  else 0

end Flow.Kernels

end MicroSimulator

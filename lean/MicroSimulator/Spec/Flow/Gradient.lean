module

public import MicroSimulator.Spec.Flow.Grid /- Grid, FaceField, SiteField -/
public import Mathlib.Data.Fin.VecNotation /- ![x, y, z] -/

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
it is the negative transpose of the divergence. `Theory.Flow.Gradient` proves that the
definition here, taken over `ℝ`, is that gradient along each axis, so the relation holds of this
specification. The engine computes it as `gradient_value` in `cpp/metal/kernels/flow.metal` and
`cpp/cuda/kernels/flow.cu`, run by the kernel `resolved_flow_gradient`, and as
`resolved_gradient` in `cpp/core/flow_resolved_system.hpp` on the CPU.
-/

@[expose] public section

namespace MicroSimulator

namespace Shape

variable (s : Shape)

/-- **The site at three coordinates**, if they lie in the grid. -/
def siteOf (coordinate : Fin 3 → ℕ) : Option s.Sites :=
  if inX : coordinate 0 < s.nx then
    if inY : coordinate 1 < s.ny then
      if inZ : coordinate 2 < s.nz then some (⟨_, inX⟩, ⟨_, inY⟩, ⟨_, inZ⟩) else none
    else none
  else none

/-- **The coordinates of a face** in its component's lattice. -/
def faceCoordinate {component : Fin 3} (i : s.Faces component) : Fin 3 → ℕ :=
  ![i.1.val, i.2.1.val, i.2.2.val]

/-- **The site below a face**, one coordinate lower along the face's own axis, as `has_lower`
and `lower_coordinate`; none at the lower end of the grid. -/
def lowerSite (component : Fin 3) (i : s.Faces component) : Option s.Sites :=
  if 0 < s.faceCoordinate i component then
    s.siteOf fun axis =>
      if axis = component then s.faceCoordinate i axis - 1 else s.faceCoordinate i axis
  else none

/-- **The site above a face**, at the face's own coordinates, as `has_upper`; none at the upper
end of the grid. -/
def upperSite (component : Fin 3) (i : s.Faces component) : Option s.Sites :=
  if s.faceCoordinate i component < s.dim component then s.siteOf (s.faceCoordinate i)
  else none

end Shape

namespace Spec.Flow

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

end Spec.Flow

end MicroSimulator

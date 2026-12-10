module

public import MicroSimulator.Spec.Flow.Momentum /- Spec.Flow.momentum -/

/-!
# The block operator

The resolved solver solves the block system of the velocity on the faces and the pressure at the
sites, and its outer iteration applies the system's operator to a velocity and a pressure
together. This module specifies what that operator must return, from what it is handed: the
velocity and the pressure, which faces carry flow, which faces exist, the drag of each face,
which sites are fluid, the scale of the continuity rows, the weight of each face, and the grid.

At a face it returns the momentum operator of `Momentum` plus the pressure gradient,

  `A u + G p`.

The *gradient* at a face that carries flow is the difference of the pressures at the site above
the face and the site below it, along the face's own axis, over the spacing of that axis,

  `(p_upper - p_lower) / h`,

where a site that is solid or lies beyond the grid counts as zero. At a face that carries no flow
it is zero.

At a site it returns the scaled divergence of what the faces carry,

  `c D (W u)`.

The *divergence* at a fluid site sums over the three axes, in order, the difference of what its
upper and lower faces along that axis carry, each face's weight times its velocity, over the
spacing,

  `Σ_a (W_upper u_upper - W_lower u_lower) / h_a`,

starting from zero. At a solid site it is zero.

The definitions follow the kernels' order of operations. The upper face of a site along an axis
is the face one step up from the site's own coordinates in that axis, and its lower face the face
at the site's own coordinates. The site above a face is the site at the face's coordinates, where
the face's coordinate along its axis is inside the grid, and the site below it is the site one
step down along the face's axis, where the face's coordinate is not zero.

`Theory.Flow.BlockOperator` proves that, over `ℝ`, the face part is the stencil of `Stencil` plus
the gradient, and that the gradient is the negative transpose of the weighted divergence, the
relation `DivergenceGradient` proves for each axis and `WeightedContinuity` rests on. The engine
computes the operator as the kernel `resolved_flow_block_operator` in
`cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`, from `momentum_value`,
`gradient_value`, and `divergence_value`, and as `apply_resolved_block_operator` in
`cpp/core/flow_resolved_system.hpp` on the CPU.
-/

@[expose] public section

namespace MicroSimulator

namespace Lattice

/-- **The step of an axis along a component**: one along the component's own axis, and zero
across it. -/
def axisStep (component axis : Fin 3) : ℕ :=
  if axis = component then 1 else 0

/-- **The coordinate of a point of a lattice** along an axis. -/
def coordinate {nx ny nz : ℕ} (i : Lattice nx ny nz) (axis : Fin 3) : ℕ :=
  match axis with
  | 0 => i.1.val
  | 1 => i.2.1.val
  | 2 => i.2.2.val

end Lattice

namespace Shape

open _root_.MicroSimulator.Lattice

variable (s : Shape)

/-- A coordinate below the sites along an axis, moved one step along a component, is below the
faces of that component along the axis. -/
theorem add_axisStep_lt_faceDim {component axis : Fin 3} {k : ℕ} (inside : k < s.dim axis) :
    k + axisStep component axis < s.faceDim component axis :=
  Nat.add_lt_add_right inside _

/-- A coordinate below the sites along an axis is below the faces of any component along it. -/
theorem lt_faceDim {component axis : Fin 3} {k : ℕ} (inside : k < s.dim axis) :
    k < s.faceDim component axis :=
  Nat.lt_of_lt_of_le inside (Nat.le_add_right _ _)

/-- **The site at three coordinates**, where they lie inside the grid. -/
def siteAtCoordinates (x y z : ℕ) : Option s.Sites :=
  if inside_x : x < s.nx then
    if inside_y : y < s.ny then
      if inside_z : z < s.nz then some (⟨x, inside_x⟩, ⟨y, inside_y⟩, ⟨z, inside_z⟩) else none
    else none
  else none

/-- **The lower face of a site** along a component's axis: the face of that component at the
site's own coordinates. -/
def lowerFace (component : Fin 3) (i : s.Sites) : s.Faces component :=
  (⟨i.1.val, s.lt_faceDim (axis := 0) i.1.isLt⟩, ⟨i.2.1.val, s.lt_faceDim (axis := 1) i.2.1.isLt⟩,
    ⟨i.2.2.val, s.lt_faceDim (axis := 2) i.2.2.isLt⟩)

/-- **The upper face of a site** along a component's axis: the face of that component one step
up from the site's coordinates along that axis. -/
def upperFace (component : Fin 3) (i : s.Sites) : s.Faces component :=
  (⟨i.1.val + axisStep component 0, s.add_axisStep_lt_faceDim (axis := 0) i.1.isLt⟩,
    ⟨i.2.1.val + axisStep component 1, s.add_axisStep_lt_faceDim (axis := 1) i.2.1.isLt⟩,
    ⟨i.2.2.val + axisStep component 2, s.add_axisStep_lt_faceDim (axis := 2) i.2.2.isLt⟩)

/-- **The site above a face**: the site at the face's coordinates, where the face's coordinate
along its axis is inside the grid. -/
def upperSite (component : Fin 3) (i : s.Faces component) : Option s.Sites :=
  s.siteAtCoordinates i.1.val i.2.1.val i.2.2.val

/-- **The site below a face**: the site one step down along the face's axis, where the face's
coordinate along that axis is not zero. -/
def lowerSite (component : Fin 3) (i : s.Faces component) : Option s.Sites :=
  if 0 < coordinate i component then
    s.siteAtCoordinates (i.1.val - axisStep component 0) (i.2.1.val - axisStep component 1)
      (i.2.2.val - axisStep component 2)
  else none

end Shape

namespace Spec.Flow

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [One K]

variable (grid : Grid K)

/-- **The pressure a face reads at a site**: the pressure of a fluid site, and zero at a solid
site or beyond the grid. -/
def pressureAt (pressure : SiteField grid.shape K) (fluid : SiteField grid.shape Bool) :
    Option grid.shape.Sites → K
  | some j => if fluid j then pressure j else 0
  | none => 0

/-- **The gradient at a face.** On a face that carries flow, the pressure above less the pressure
below, over the spacing of the face's axis; zero on any other face. -/
def gradient (pressure : SiteField grid.shape K) (fluid : SiteField grid.shape Bool)
    (active : FaceField grid.shape Bool) (component : Fin 3) (i : grid.shape.Faces component) :
    K :=
  if active component i then
    (pressureAt grid pressure fluid (grid.shape.upperSite component i) -
      pressureAt grid pressure fluid (grid.shape.lowerSite component i)) /
      grid.spacing component
  else 0

/-- **What one axis adds to the divergence** at a site: what the upper face carries less what
the lower face carries, each its weight times its velocity, over the spacing. -/
def divergenceStep (velocity weight : FaceField grid.shape K) (i : grid.shape.Sites) (total : K)
    (component : Fin 3) : K :=
  total + (weight component (grid.shape.upperFace component i) *
      velocity component (grid.shape.upperFace component i) -
    weight component (grid.shape.lowerFace component i) *
      velocity component (grid.shape.lowerFace component i)) / grid.spacing component

/-- **The divergence at a site.** At a fluid site, the sum over the three axes in order, from
zero, of what each adds; zero at a solid site. -/
def divergence (velocity weight : FaceField grid.shape K) (fluid : SiteField grid.shape Bool)
    (i : grid.shape.Sites) : K :=
  if fluid i then [0, 1, 2].foldl (divergenceStep grid velocity weight i) 0 else 0

variable (velocity : FaceField grid.shape K) (pressure : SiteField grid.shape K)
  (active present : FaceField grid.shape Bool) (faceDrag : FaceField grid.shape K)
  (fluid : SiteField grid.shape Bool) (continuityScale : K) (weight : FaceField grid.shape K)

/-- **The block operator at a face**: the momentum operator of the velocity plus the gradient of
the pressure. -/
def blockFace (component : Fin 3) (i : grid.shape.Faces component) : K :=
  momentum grid velocity active present faceDrag component i +
    gradient grid pressure fluid active component i

/-- **The block operator at a site**: the scale of the continuity rows times the divergence of
what the faces carry. -/
def blockSite (i : grid.shape.Sites) : K :=
  continuityScale * divergence grid velocity weight fluid i

/-- **The block operator**: at a face, the face part, and at a site, the site part. -/
def blockOperator : ((component : Fin 3) × grid.shape.Faces component) ⊕ grid.shape.Sites → K
  | .inl ⟨component, i⟩ =>
    blockFace grid velocity pressure active present faceDrag fluid component i
  | .inr i => blockSite grid velocity fluid continuityScale weight i

end Spec.Flow

end MicroSimulator

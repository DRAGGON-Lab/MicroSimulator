module

public import MicroSimulator.Core.Layout /- Shape, Shape.Faces -/

/-!
# The flow grid as the kernels are handed it

A specification module states what a kernel must compute, as a definition that can be evaluated.
Its arithmetic is left open: a definition takes any type `K` with the operations it uses, so that
one definition serves three purposes. Over `ℝ` it is the definition the theorems are about. Over
`ℚ` it is evaluated exactly, which gives the answer a kernel's binary32 arithmetic approximates.
Over `Float` it is evaluated fast. No theorem is proved over `Float`.

Every flow kernel is handed the same description of the grid, `FlowGridParameters` in
`cpp/shared/device_types.h`: the number of sites along each axis, the spacing of each axis, and
quantities computed from them. The layout of the buffers follows from the shape, in `Layout`.
Of the computed quantities this module states the one the kernels use as arithmetic, the inverse
square of each spacing, as `1 / (h h)`. The kernels receive it rounded to binary32, and that
rounding is one of those the tolerance of a kernel's contract allows for.

A field on the faces holds one value for each face of each velocity component, and a field on
the sites one value for each site. A mask is a field of truth values: which faces carry flow,
which exist, which sites are fluid.
-/

@[expose] public section

namespace MicroSimulator

namespace Spec.Flow

/-- **The flow grid**, as `FlowGridParameters` describes it: the shape, and the spacing of each
axis. -/
structure Grid (K : Type*) where
  /-- the number of sites along each axis -/
  shape : Shape
  /-- `h`, the spacing of each axis -/
  spacing : Fin 3 → K

/-- **A field on the faces**: one value for each face of each velocity component. -/
abbrev FaceField (s : Shape) (α : Type*) : Type _ :=
  (component : Fin 3) → s.Faces component → α

/-- **A field on the sites**: one value for each site. -/
abbrev SiteField (s : Shape) (α : Type*) : Type _ :=
  s.Sites → α

namespace Grid

variable {K : Type*} [Mul K] [Div K] [One K] (grid : Grid K)

/-- **The inverse square of a spacing**, `1 / (h h)`, as `inverse_spacing_squared`. -/
def inverseSpacingSquared (axis : Fin 3) : K :=
  1 / (grid.spacing axis * grid.spacing axis)

end Grid

end Spec.Flow

end MicroSimulator

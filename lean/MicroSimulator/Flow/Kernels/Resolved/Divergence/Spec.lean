module

public import MicroSimulator.Engine.Grid /- Grid, FaceField, SiteField -/

/-!
# The divergence

The resolved solver takes the divergence of what the faces carry to the sites, in its block
operator and in its preconditioner. This module specifies what the divergence must return at each
site, from what it is handed: a field on the faces, the weight of each face, which sites are
fluid, and the grid.

At a fluid site the divergence is the sum over the three axes of the difference of what the site's
upper and lower faces along that axis carry, over the spacing,

  `Σ_c (W_up u_up - W_low u_low) / h_c`.

A face carries its value times its weight. The lower face of a site along an axis has the site's
own coordinates in the lattice of that axis's faces, and the upper face one more along the axis.
At a solid site the divergence is zero. The divergence reads every face of a fluid site, whether
or not the face carries flow.

The definition follows the kernels' order of operations: it starts from zero and adds one axis at
a time, `x`, then `y`, then `z`, each term the difference of the two products over the spacing.
Over the real numbers the order does not matter; over binary32 it is one of the things the
tolerance of the kernel's contract allows for.

`DivergenceGradient` states the divergence over `ℝ`, axis by axis, as `latticeDivergence`, and
proves that it is the negative transpose of the gradient; with weights the relation joins the
pressure to the volume a face carries, the system of `WeightedContinuity`.
`Flow.Kernels.Resolved.Divergence.Bridge` proves that the definition here, taken over `ℝ`, is
`latticeDivergence` of the volumes the faces carry.

The engine computes it as `divergence_value` in `cpp/metal/kernels/flow.metal` and
`cpp/cuda/kernels/flow.cu`, run by the kernel `resolved_flow_divergence`, and as
`apply_resolved_divergence` in `cpp/core/flow_resolved_system.hpp` on the CPU.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open _root_.MicroSimulator.Lattice

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K]

variable (grid : Grid K) (velocity weight : FaceField grid.shape K)
  (fluid : SiteField grid.shape Bool)

/-- **What one axis adds** to the running value at a site: the difference of what its upper and
lower faces along the axis carry, each a weight times a value, over the axis's spacing. -/
def divergenceStep (i : grid.shape.Sites) (value : K) (component : Fin 3) : K :=
  value + (weight component (grid.shape.upperFace component i) *
      velocity component (grid.shape.upperFace component i) -
    weight component (grid.shape.lowerFace component i) *
      velocity component (grid.shape.lowerFace component i)) / grid.spacing component

/-- **The divergence at a site.** At a fluid site, what each axis adds to zero in the kernels'
order; zero at a solid site. -/
def divergence (i : grid.shape.Sites) : K :=
  if fluid i then axes.foldl (divergenceStep grid velocity weight i) 0 else 0

end Flow.Kernels

end MicroSimulator

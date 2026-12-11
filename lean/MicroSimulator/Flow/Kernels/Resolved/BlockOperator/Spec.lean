module

public import MicroSimulator.Flow.Kernels.Resolved.Divergence.Spec /- Flow.Kernels.divergence -/
public import MicroSimulator.Flow.Kernels.Resolved.Gradient.Spec /- Flow.Kernels.gradient -/
public import MicroSimulator.Flow.Kernels.Resolved.Momentum.Spec /- Flow.Kernels.momentum -/

/-!
# The block operator

The resolved solver solves the block system of the velocity on the faces and the pressure at the
sites, and its outer iteration applies the system's operator to a velocity and a pressure
together. This module specifies what that operator must return, from what it is handed: the
velocity and the pressure, which faces carry flow, which faces exist, the drag of each face,
which sites are fluid, the scale of the continuity rows, the weight of each face, and the grid.

At a face it returns the momentum operator of `Momentum` plus the pressure gradient of
`Gradient`,

  `A u + G p`,

and at a site the scale of the continuity rows times the divergence of `Divergence` of what the
faces carry, each face's weight times its velocity,

  `c D (W u)`.

The kernels compute the three operators as those of `Momentum`, `Gradient`, and `Divergence`
compute them, add the gradient to the momentum operator at a face, and multiply the divergence by
the scale at a site, so the definitions here are built from those three.

`Flow.Kernels.Resolved.BlockOperator.Bridge` proves that, over `ℝ`, the face part is the stencil of
`Stencil` plus the gradient, and that the gradient is the negative transpose of the weighted
divergence, the relation `DivergenceGradient` proves for each axis and `WeightedContinuity` rests
on. The engine computes the operator as the kernel `resolved_flow_block_operator` in
`cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`, from `momentum_value`,
`gradient_value`, and `divergence_value`, and as `apply_resolved_block_operator` in
`cpp/core/flow_resolved_system.hpp` on the CPU, from `apply_resolved_momentum`,
`resolved_gradient`, and `apply_resolved_divergence`.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [One K]

variable (grid : Grid K) (velocity : FaceField grid.shape K) (pressure : SiteField grid.shape K)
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

end Flow.Kernels

end MicroSimulator

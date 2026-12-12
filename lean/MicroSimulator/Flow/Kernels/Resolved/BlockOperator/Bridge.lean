module

public import MicroSimulator.Flow.Kernels.Resolved.BlockOperator.Spec /- blockFace, blockSite -/
public import MicroSimulator.Flow.Kernels.Resolved.Divergence.Bridge /-
divergence_eq_latticeDivergence -/
public import MicroSimulator.Flow.Kernels.Resolved.Gradient.Bridge /-
sum_mul_latticeDivergence_eq_neg_sum_gradient -/
public import MicroSimulator.Flow.Kernels.Resolved.Momentum.Bridge /- momentum_eq_stencil -/

/-!
# The block operator of the specification is the block system

`Flow.Kernels.blockFace` and `Flow.Kernels.blockSite` specify the operator of the resolved block
system, `(u, p) ↦ (A u + G p, c D (W u))`, as the kernels evaluate it. `StaggeredGrid` and
`WeightedContinuity` prove what the system determines from two facts about its operators: the
momentum operator is the symmetric positive stencil, and the gradient is the negative transpose
of the divergence. This module proves both facts of the specification over `ℝ`.

* *The face part is the stencil plus the gradient.* `Flow.Kernels.Resolved.Momentum.Bridge` proves
  that the momentum operator of the specification is the stencil `L + diag(e)` of `Stencil`, on a
  field that vanishes on the faces that carry no flow, so the face part is that stencil applied to
  the velocity, plus the gradient.

* *The gradient is the negative transpose of the weighted divergence.* For a velocity that
  vanishes on the faces that carry no flow,

    `Σ_sites p D(W u) = -Σ_faces (G p) (W u)`.

  `Flow.Kernels.Resolved.Divergence.Bridge` proves that the divergence of the specification is
  `latticeDivergence` of `DivergenceGradient` of the volumes the faces carry, and
  `Flow.Kernels.Resolved.Gradient.Bridge` that the gradient of the specification is the negative
  transpose of `latticeDivergence`, so the relation follows from the two, applied to those volumes.
  It holds for any masks, whether or not they are those the engine's assembly makes.

So where the continuity rows of the block operator vanish, with a scale that is not zero, the
pressure does no work on what the faces carry, the fact the uniqueness of `WeightedContinuity`
turns on.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Matrix Flow.Kernels Engine

variable {grid : Grid ℝ} {pressure : SiteField grid.shape ℝ} {fluid : SiteField grid.shape Bool}
  {active : FaceField grid.shape Bool} {velocity weight : FaceField grid.shape ℝ}

/-- **The gradient is the negative transpose of the weighted divergence.** For a velocity that
vanishes on the faces that carry no flow, `Σ_sites p D(W u) = -Σ_faces (G p) (W u)`. -/
theorem sum_mul_divergence_eq_neg_sum_gradient_mul
    (vanishes : ∀ c f, active c f = false → velocity c f = 0) :
    ∑ i, pressure i * divergence grid velocity weight fluid i =
      -∑ component : Fin 3, ∑ f, gradient grid pressure fluid active component f *
        (weight component f * velocity component f) := by
  have carried_vanishes : ∀ c f, active c f = false → carried weight velocity c f = 0 :=
    fun c f idle => by rw [carried, vanishes c f idle, mul_zero]
  have relation := sum_mul_latticeDivergence_eq_neg_sum_gradient pressure fluid active
    (carried weight velocity) carried_vanishes
  simp only [carried] at relation
  rw [← relation]
  exact Finset.sum_congr rfl fun i _ => by rw [divergence_eq_latticeDivergence]; rfl

variable {present : FaceField grid.shape Bool} {faceDrag : FaceField grid.shape ℝ}
  {continuityScale : ℝ}

/-- **Where the continuity rows vanish, the pressure does no work** on what the faces carry: for
a velocity that vanishes on the faces that carry no flow, and a scale that is not zero,
`Σ_faces (G p) (W u) = 0`. -/
theorem sum_gradient_mul_eq_zero (vanishes : ∀ c f, active c f = false → velocity c f = 0)
    (scale_ne_zero : continuityScale ≠ 0)
    (continuity : ∀ i, blockSite grid velocity fluid continuityScale weight i = 0) :
    ∑ component : Fin 3, ∑ f, gradient grid pressure fluid active component f *
      (weight component f * velocity component f) = 0 := by
  have no_divergence : ∀ i, divergence grid velocity weight fluid i = 0 := fun i =>
    (mul_eq_zero.mp (continuity i)).resolve_left scale_ne_zero
  have work := sum_mul_divergence_eq_neg_sum_gradient_mul (pressure := pressure)
    (fluid := fluid) (weight := weight) vanishes
  simp only [no_divergence, mul_zero, Finset.sum_const_zero] at work
  linarith

/-- **The face part is the stencil plus the gradient.** For inputs that meet the momentum
operator's conditions and a velocity that vanishes on the faces of a component that carry no
flow, the block operator at a face of that component is the stencil `L + diag(e)` of `Stencil`
applied to the velocity, plus the gradient of the pressure. -/
theorem blockFace_eq_stencil (valid : IsMomentumInput grid active present faceDrag)
    (component : Fin 3)
    (vanishes : ∀ j, active component j = false → velocity component j = 0)
    (i : grid.shape.Faces component) :
    blockFace grid velocity pressure active present faceDrag fluid component i =
      ((faceLattice valid component).pressureGrid.stencil (faceLattice valid component).e
          *ᵥ velocity component) i +
        gradient grid pressure fluid active component i := by
  rw [blockFace, momentum_eq_stencil valid velocity component vanishes i]

end Flow.Kernels

end MicroSimulator

module

public import MicroSimulator.Flow.Kernels.Resolved.Divergence.Spec /- Flow.Kernels.divergence -/
public import MicroSimulator.Flow.Scheme.Resolved.DivergenceGradient /- latticeDivergence -/

/-!
# The divergence of the specification is the engine's divergence kernel

`Flow.Kernels.divergence` specifies the divergence over any arithmetic, as the kernels evaluate it:
one axis at a time, from flat fields on the faces of all three components. `DivergenceGradient`
states the divergence over `ℝ` as `latticeDivergence`, with the faces across each axis indexed
with that axis first, and proves that it is the negative transpose of the gradient: for a
velocity that vanishes on the faces that carry no flow,

  `Σ_sites p D(W u) = -Σ_faces (G p) (W u)`.

This module joins the two. The faces of each component of a field on the faces are re-indexed as
`DivergenceGradient` indexes them, by `facesX`, `facesY`, and `facesZ` of `Layout`, and over
`ℝ` the specification at every site is `latticeDivergence` of the volumes the faces carry, the
weight times the value: `divergence_eq_latticeDivergence`. So the relation of
`DivergenceGradient`, on which `StaggeredGrid` and `WeightedContinuity` rest, holds of the
specification the kernels are tested against: `sum_mul_divergence`. Neither needs a condition on
the grid, the weights, or the fluid sites: the identities are of sums.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine _root_.MicroSimulator.Lattice

variable {s : Shape}

/-- **The volume a face carries**: its weight times its value. -/
def carried (weight velocity : FaceField s ℝ) : FaceField s ℝ :=
  fun component i => weight component i * velocity component i

variable (grid : Grid ℝ) (velocity weight : FaceField grid.shape ℝ)
  (fluid : SiteField grid.shape Bool)

/-- **The specification is the divergence kernel.** Over `ℝ`, at every site, the divergence the
kernels are tested against is `latticeDivergence` of the volumes the faces carry. -/
theorem divergence_eq_latticeDivergence (i : grid.shape.Sites) :
    divergence grid velocity weight fluid i =
      latticeDivergence (grid.spacing 0) (grid.spacing 1) (grid.spacing 2)
        (fun t => fluid t = true) (fun f => carried weight velocity 0 (grid.shape.facesX.symm f))
        (fun f => carried weight velocity 1 (grid.shape.facesY.symm f))
        (fun f => carried weight velocity 2 (grid.shape.facesZ.symm f)) i := by
  obtain ⟨x, y, z⟩ := i
  unfold divergence latticeDivergence axisDivergence
  simp only [axes, List.foldl_cons, List.foldl_nil, divergenceStep, Shape.lowerFace_zero,
    Shape.upperFace_zero, Shape.lowerFace_one, Shape.upperFace_one, Shape.lowerFace_two,
    Shape.upperFace_two]
  simp only [Shape.facesX_symm_apply, Shape.facesY_symm_apply, Shape.facesZ_symm_apply, carried,
    alongY, alongZ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  by_cases fluid_i : fluid (x, y, z) = true
  · simp only [fluid_i, ↓reduceIte]
    ring
  · simp only [fluid_i, Bool.false_eq_true, ↓reduceIte]
    ring

/-- **The gradient is the negative transpose of the specification's divergence.** For a velocity
that vanishes on the faces that carry no flow, the pressure's work against the divergence of the
volumes the faces carry is the negative of the gradient's work against those volumes, summed
over the three components. -/
theorem sum_mul_divergence (active : FaceField grid.shape Bool) (p : SiteField grid.shape ℝ)
    (vanishes : ∀ component i, active component i = false → velocity component i = 0) :
    ∑ i, p i * divergence grid velocity weight fluid i =
      -(∑ f, axisGradient (grid.spacing 0) (fun t => fluid t = true)
            (fun f => active 0 (grid.shape.facesX.symm f) = true) p f *
              carried weight velocity 0 (grid.shape.facesX.symm f)
        + ∑ f, axisGradient (grid.spacing 1) (fun t => fluid (alongY.symm t) = true)
            (fun f => active 1 (grid.shape.facesY.symm f) = true) (fun t => p (alongY.symm t)) f *
              carried weight velocity 1 (grid.shape.facesY.symm f)
        + ∑ f, axisGradient (grid.spacing 2) (fun t => fluid (alongZ.symm t) = true)
            (fun f => active 2 (grid.shape.facesZ.symm f) = true) (fun t => p (alongZ.symm t)) f *
              carried weight velocity 2 (grid.shape.facesZ.symm f)) := by
  have idle : ∀ component i, ¬ active component i = true →
      carried weight velocity component i = 0 := fun component i carries => by
    rw [carried, vanishes component i (by simpa using carries), mul_zero]
  have same : ∑ i, p i * divergence grid velocity weight fluid i =
      ∑ i, p i * latticeDivergence (grid.spacing 0) (grid.spacing 1) (grid.spacing 2)
        (fun t => fluid t = true) (fun f => carried weight velocity 0 (grid.shape.facesX.symm f))
        (fun f => carried weight velocity 1 (grid.shape.facesY.symm f))
        (fun f => carried weight velocity 2 (grid.shape.facesZ.symm f)) i :=
    Finset.sum_congr rfl fun i _ => by rw [divergence_eq_latticeDivergence]
  rw [same]
  exact sum_mul_latticeDivergence (fun f carries => idle 0 _ carries)
    (fun f carries => idle 1 _ carries) (fun f carries => idle 2 _ carries)

end Flow.Kernels

end MicroSimulator

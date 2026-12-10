module

public import MicroSimulator.Spec.Flow.Divergence /- Spec.Flow.divergence -/
public import MicroSimulator.Scheme.Flow.DivergenceGradient /- latticeDivergence, axisGradient -/

/-!
# The divergence of the specification is the engine's divergence kernel

`Spec.Flow.divergence` specifies the divergence over any arithmetic, as the kernels evaluate it:
one axis at a time, from flat fields on the faces of all three components. `DivergenceGradient`
states the divergence over `ℝ` as `latticeDivergence`, with the faces across each axis indexed
with that axis first, and proves that it is the negative transpose of the gradient: for a
velocity that vanishes on the faces that carry no flow,

  `Σ_sites p D(W u) = -Σ_faces (G p) (W u)`.

This module joins the two. The faces of each component of a field on the faces are re-indexed as
`DivergenceGradient` indexes them, `xFaces`, `yFaces`, and `zFaces`, and over `ℝ` the
specification at every site is `latticeDivergence` of the volumes the faces carry, the weight
times the value: `divergence_eq_latticeDivergence`. So the relation of `DivergenceGradient`, on
which `StaggeredGrid` and `WeightedContinuity` rest, holds of the specification the kernels are
tested against: `sum_mul_divergence`. Neither needs a condition on the grid, the weights, or the
fluid sites: the identities are of sums.
-/

@[expose] public section

namespace MicroSimulator

namespace Theory.Flow

open Spec.Flow

variable {s : Shape} {α : Type*}

/-- **The `x` faces of a field**, indexed with the `x` coordinate first, as `DivergenceGradient`
indexes the faces across the `x` axis. -/
def xFaces (field : FaceField s α) : Fin (s.nx + 1) × (Fin s.ny × Fin s.nz) → α :=
  fun f => field 0 (f.1, f.2.1, f.2.2)

/-- **The `y` faces of a field**, indexed with the `y` coordinate first. -/
def yFaces (field : FaceField s α) : Fin (s.ny + 1) × (Fin s.nx × Fin s.nz) → α :=
  fun f => field 1 (f.2.1, f.1, f.2.2)

/-- **The `z` faces of a field**, indexed with the `z` coordinate first. -/
def zFaces (field : FaceField s α) : Fin (s.nz + 1) × (Fin s.nx × Fin s.ny) → α :=
  fun f => field 2 (f.2.1, f.2.2, f.1)

/-- **The volume a face carries**: its weight times its value. -/
def carried (weight velocity : FaceField s ℝ) : FaceField s ℝ :=
  fun component i => weight component i * velocity component i

section Faces

variable (x : Fin s.nx) (y : Fin s.ny) (z : Fin s.nz)

/-- The lower `x` face of a site has the site's coordinates. -/
theorem lowerFace_zero : lowerFace s 0 (x, y, z) = ((x.castSucc, y, z) : s.Faces 0) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [lowerFace]

/-- The upper `x` face of a site is one more along `x`. -/
theorem upperFace_zero : upperFace s 0 (x, y, z) = ((x.succ, y, z) : s.Faces 0) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [upperFace]

/-- The lower `y` face of a site has the site's coordinates. -/
theorem lowerFace_one : lowerFace s 1 (x, y, z) = ((x, y.castSucc, z) : s.Faces 1) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [lowerFace]

/-- The upper `y` face of a site is one more along `y`. -/
theorem upperFace_one : upperFace s 1 (x, y, z) = ((x, y.succ, z) : s.Faces 1) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [upperFace]

/-- The lower `z` face of a site has the site's coordinates. -/
theorem lowerFace_two : lowerFace s 2 (x, y, z) = ((x, y, z.castSucc) : s.Faces 2) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [lowerFace]

/-- The upper `z` face of a site is one more along `z`. -/
theorem upperFace_two : upperFace s 2 (x, y, z) = ((x, y, z.succ) : s.Faces 2) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [upperFace]

end Faces

variable (grid : Grid ℝ) (velocity weight : FaceField grid.shape ℝ)
  (fluid : SiteField grid.shape Bool)

/-- **The specification is the divergence kernel.** Over `ℝ`, at every site, the divergence the
kernels are tested against is `latticeDivergence` of the volumes the faces carry. -/
theorem divergence_eq_latticeDivergence (i : grid.shape.Sites) :
    divergence grid velocity weight fluid i =
      latticeDivergence (grid.spacing 0) (grid.spacing 1) (grid.spacing 2)
        (fun t => fluid t = true) (xFaces (carried weight velocity))
        (yFaces (carried weight velocity)) (zFaces (carried weight velocity)) i := by
  obtain ⟨x, y, z⟩ := i
  unfold divergence latticeDivergence axisDivergence
  simp only [axes, List.foldl_cons, List.foldl_nil, divergenceStep, lowerFace_zero,
    upperFace_zero, lowerFace_one, upperFace_one, lowerFace_two, upperFace_two]
  simp only [xFaces, yFaces, zFaces, carried, alongY, alongZ, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk]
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
            (fun f => xFaces active f = true) p f * xFaces (carried weight velocity) f
        + ∑ f, axisGradient (grid.spacing 1) (fun t => fluid (alongY.symm t) = true)
            (fun f => yFaces active f = true) (fun t => p (alongY.symm t)) f *
              yFaces (carried weight velocity) f
        + ∑ f, axisGradient (grid.spacing 2) (fun t => fluid (alongZ.symm t) = true)
            (fun f => zFaces active f = true) (fun t => p (alongZ.symm t)) f *
              zFaces (carried weight velocity) f) := by
  have idle : ∀ component i, ¬ active component i = true →
      carried weight velocity component i = 0 := fun component i carries => by
    rw [carried, vanishes component i (by simpa using carries), mul_zero]
  have same : ∑ i, p i * divergence grid velocity weight fluid i =
      ∑ i, p i * latticeDivergence (grid.spacing 0) (grid.spacing 1) (grid.spacing 2)
        (fun t => fluid t = true) (xFaces (carried weight velocity))
        (yFaces (carried weight velocity)) (zFaces (carried weight velocity)) i :=
    Finset.sum_congr rfl fun i _ => by rw [divergence_eq_latticeDivergence]
  rw [same]
  exact sum_mul_latticeDivergence (fun f carries => idle 0 _ carries)
    (fun f carries => idle 1 _ carries) (fun f carries => idle 2 _ carries)

end Theory.Flow

end MicroSimulator

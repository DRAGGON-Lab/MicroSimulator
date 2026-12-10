module

public import MicroSimulator.Spec.Flow.Gradient /- Spec.Flow.gradient -/
public import MicroSimulator.Scheme.Flow.DivergenceGradient /- axisGradient, latticeDivergence -/

/-!
# The pressure gradient of the specification is the engine's gradient

`Spec.Flow.gradient` specifies the pressure gradient over any arithmetic, as the kernels evaluate
it: one face at a time, from a flat description of the grid and its masks. `DivergenceGradient`
states the gradient over `ℝ` along one axis, as `axisGradient`, with the faces across the axis
indexed by their place along it first and the rest of their coordinates after, and proves that
it is the negative transpose of the divergence `latticeDivergence`.

This module joins the two. The faces of each component are indexed as `axisGradient` indexes
them by `facesX`, `facesY`, and `facesZ`, and over `ℝ` the specification at every face is
`axisGradient` along the face's own axis:

  `gradient c i = axisGradient h_c fluid active_c p i`.

So the relation of `DivergenceGradient` holds of the specification the kernels are tested
against: for a velocity that vanishes on the faces that carry no flow,

  `Σ_sites p (D u) = -Σ_faces (G p) u`.

The specification needs no condition on its inputs for this: the gradient is the same function
of the masks and the spacing whatever they are.
-/

@[expose] public section

namespace MicroSimulator

namespace Theory.Flow

open Spec.Flow

variable (s : Shape)

/-- **The faces of the `x` component**, indexed with their place along `x` first, as
`axisGradient` indexes them. -/
def facesX : s.Faces 0 ≃ Fin (s.nx + 1) × (Fin s.ny × Fin s.nz) where
  toFun i := (Fin.cast (by simp [Shape.faceDim, Shape.dim]) i.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) i.2.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) i.2.2)
  invFun f := (Fin.cast (by simp [Shape.faceDim, Shape.dim]) f.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) f.2.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) f.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The faces of the `y` component**, indexed with their place along `y` first, as
`axisGradient` indexes them. -/
def facesY : s.Faces 1 ≃ Fin (s.ny + 1) × (Fin s.nx × Fin s.nz) where
  toFun i := (Fin.cast (by simp [Shape.faceDim, Shape.dim]) i.2.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) i.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) i.2.2)
  invFun f := (Fin.cast (by simp [Shape.faceDim, Shape.dim]) f.2.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) f.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) f.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The faces of the `z` component**, indexed with their place along `z` first, as
`axisGradient` indexes them. -/
def facesZ : s.Faces 2 ≃ Fin (s.nz + 1) × (Fin s.nx × Fin s.ny) where
  toFun i := (Fin.cast (by simp [Shape.faceDim, Shape.dim]) i.2.2,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) i.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) i.2.1)
  invFun f := (Fin.cast (by simp [Shape.faceDim, Shape.dim]) f.2.1,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) f.2.2,
    Fin.cast (by simp [Shape.faceDim, Shape.dim]) f.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {grid : Grid ℝ} (pressure : SiteField grid.shape ℝ) (fluid : SiteField grid.shape Bool)
  (active : FaceField grid.shape Bool)

/-- **Along `x` the specification is `axisGradient`.** -/
theorem gradient_facesX (f : Fin (grid.shape.nx + 1) × (Fin grid.shape.ny × Fin grid.shape.nz)) :
    gradient grid pressure fluid active 0 ((facesX grid.shape).symm f) =
      axisGradient (grid.spacing 0) (fun t => fluid t = true)
        (fun f => active 0 ((facesX grid.shape).symm f) = true) pressure f := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨c, c_lt⟩⟩ := f
  unfold gradient axisGradient
  split_ifs with carries
  · congr 1
    congr 1
    · simp only [Shape.upperSite, Shape.siteOf, Shape.faceCoordinate, facesX, upperValue,
        maskedPressure, sidePressure, Equiv.coe_fn_symm_mk, Fin.val_cast]
      by_cases inside : a < grid.shape.nx <;> simp [Shape.dim, inside, b_lt, c_lt]
    · simp only [Shape.lowerSite, Shape.siteOf, Shape.faceCoordinate, facesX, lowerValue,
        maskedPressure, sidePressure, Equiv.coe_fn_symm_mk, Fin.val_cast]
      by_cases inside : 0 < a
      · have below : a - 1 < grid.shape.nx := by omega
        simp [inside, below, b_lt, c_lt]
      · simp [inside]
  · rfl

/-- **Along `y` the specification is `axisGradient`**, with the sites read along `y` first. -/
theorem gradient_facesY (f : Fin (grid.shape.ny + 1) × (Fin grid.shape.nx × Fin grid.shape.nz)) :
    gradient grid pressure fluid active 1 ((facesY grid.shape).symm f) =
      axisGradient (grid.spacing 1) (fun t => fluid (alongY.symm t) = true)
        (fun f => active 1 ((facesY grid.shape).symm f) = true)
        (fun t => pressure (alongY.symm t)) f := by
  obtain ⟨⟨b, b_lt⟩, ⟨a, a_lt⟩, ⟨c, c_lt⟩⟩ := f
  unfold gradient axisGradient
  split_ifs with carries
  · congr 1
    congr 1
    · simp only [Shape.upperSite, Shape.siteOf, Shape.faceCoordinate, facesY, upperValue,
        maskedPressure, sidePressure, Equiv.coe_fn_symm_mk, Fin.val_cast, alongY]
      by_cases inside : b < grid.shape.ny
      · simp [Shape.dim, inside, a_lt, c_lt]
        rfl
      · simp [Shape.dim, inside]
    · simp only [Shape.lowerSite, Shape.siteOf, Shape.faceCoordinate, facesY, lowerValue,
        maskedPressure, sidePressure, Equiv.coe_fn_symm_mk, Fin.val_cast, alongY]
      by_cases inside : 0 < b
      · have below : b - 1 < grid.shape.ny := by omega
        simp [inside, below, a_lt, c_lt]
        rfl
      · simp [inside]
  · rfl

/-- **Along `z` the specification is `axisGradient`**, with the sites read along `z` first. -/
theorem gradient_facesZ (f : Fin (grid.shape.nz + 1) × (Fin grid.shape.nx × Fin grid.shape.ny)) :
    gradient grid pressure fluid active 2 ((facesZ grid.shape).symm f) =
      axisGradient (grid.spacing 2) (fun t => fluid (alongZ.symm t) = true)
        (fun f => active 2 ((facesZ grid.shape).symm f) = true)
        (fun t => pressure (alongZ.symm t)) f := by
  obtain ⟨⟨c, c_lt⟩, ⟨a, a_lt⟩, ⟨b, b_lt⟩⟩ := f
  unfold gradient axisGradient
  split_ifs with carries
  · congr 1
    congr 1
    · simp only [Shape.upperSite, Shape.siteOf, Shape.faceCoordinate, facesZ, upperValue,
        maskedPressure, sidePressure, Equiv.coe_fn_symm_mk, Fin.val_cast, alongZ]
      by_cases inside : c < grid.shape.nz
      · simp [Shape.dim, inside, a_lt, b_lt]
        rfl
      · simp [Shape.dim, inside]
    · simp only [Shape.lowerSite, Shape.siteOf, Shape.faceCoordinate, facesZ, lowerValue,
        maskedPressure, sidePressure, Equiv.coe_fn_symm_mk, Fin.val_cast, alongZ]
      by_cases inside : 0 < c
      · have below : c - 1 < grid.shape.nz := by omega
        simp [inside, below, a_lt, b_lt]
        rfl
      · simp [inside]
  · rfl

/-- **The gradient of the specification is the negative transpose of the divergence.** For a
velocity on the faces that vanishes on the faces that carry no flow, the pressure's work against
the divergence `latticeDivergence` of `DivergenceGradient` is the negative of the
specification's gradient's work against the velocity, summed over every face of every
component. -/
theorem sum_mul_latticeDivergence_eq_neg_sum_gradient (velocity : FaceField grid.shape ℝ)
    (vanishes : ∀ component i, active component i = false → velocity component i = 0) :
    ∑ t, pressure t * latticeDivergence (grid.spacing 0) (grid.spacing 1) (grid.spacing 2)
        (fun t => fluid t = true) (fun f => velocity 0 ((facesX grid.shape).symm f))
        (fun f => velocity 1 ((facesY grid.shape).symm f))
        (fun f => velocity 2 ((facesZ grid.shape).symm f)) t =
      -∑ component, ∑ i, gradient grid pressure fluid active component i *
        velocity component i := by
  have relation := sum_mul_latticeDivergence (hx := grid.spacing 0) (hy := grid.spacing 1)
    (hz := grid.spacing 2) (fluid := fun t => fluid t = true) (p := pressure)
    (ux := fun f => velocity 0 ((facesX grid.shape).symm f))
    (uy := fun f => velocity 1 ((facesY grid.shape).symm f))
    (uz := fun f => velocity 2 ((facesZ grid.shape).symm f))
    (activeX := fun f => active 0 ((facesX grid.shape).symm f) = true)
    (activeY := fun f => active 1 ((facesY grid.shape).symm f) = true)
    (activeZ := fun f => active 2 ((facesZ grid.shape).symm f) = true)
    (fun f idle => vanishes 0 _ (by simpa using idle))
    (fun f idle => vanishes 1 _ (by simpa using idle))
    (fun f idle => vanishes 2 _ (by simpa using idle))
  have alongX : ∑ i, gradient grid pressure fluid active 0 i * velocity 0 i =
      ∑ f, axisGradient (grid.spacing 0) (fun t => fluid t = true)
        (fun f => active 0 ((facesX grid.shape).symm f) = true) pressure f *
          velocity 0 ((facesX grid.shape).symm f) :=
    Fintype.sum_equiv (facesX grid.shape) _ _ fun i => by
      rw [← gradient_facesX, Equiv.symm_apply_apply]
  have alongYFaces : ∑ i, gradient grid pressure fluid active 1 i * velocity 1 i =
      ∑ f, axisGradient (grid.spacing 1) (fun t => fluid (alongY.symm t) = true)
        (fun f => active 1 ((facesY grid.shape).symm f) = true)
        (fun t => pressure (alongY.symm t)) f * velocity 1 ((facesY grid.shape).symm f) :=
    Fintype.sum_equiv (facesY grid.shape) _ _ fun i => by
      rw [← gradient_facesY, Equiv.symm_apply_apply]
  have alongZFaces : ∑ i, gradient grid pressure fluid active 2 i * velocity 2 i =
      ∑ f, axisGradient (grid.spacing 2) (fun t => fluid (alongZ.symm t) = true)
        (fun f => active 2 ((facesZ grid.shape).symm f) = true)
        (fun t => pressure (alongZ.symm t)) f * velocity 2 ((facesZ grid.shape).symm f) :=
    Fintype.sum_equiv (facesZ grid.shape) _ _ fun i => by
      rw [← gradient_facesZ, Equiv.symm_apply_apply]
  rw [Fin.sum_univ_three, alongX, alongYFaces, alongZFaces]
  exact relation

end Theory.Flow

end MicroSimulator

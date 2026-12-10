module

public import MicroSimulator.Spec.Flow.BlockOperator /- blockFace, blockSite -/
public import MicroSimulator.Theory.Flow.Momentum /- momentum_eq_stencil -/
public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/

/-!
# The block operator of the specification is the block system

`Spec.Flow.blockFace` and `Spec.Flow.blockSite` specify the operator of the resolved block
system, `(u, p) ↦ (A u + G p, c D (W u))`, as the kernels evaluate it. `StaggeredGrid` and
`WeightedContinuity` prove what the system determines from two facts about its operators: the
momentum operator is the symmetric positive stencil, and the gradient is the negative transpose
of the divergence. This module proves both facts of the specification over `ℝ`.

* *The face part is the stencil plus the gradient.* `Theory.Flow.Momentum` proves that the
  momentum operator of the specification is the stencil `L + diag(e)` of `Stencil`, on a field
  that vanishes on the faces that carry no flow, so the face part is that stencil applied to the
  velocity, plus the gradient.

* *The gradient is the negative transpose of the weighted divergence.* For a velocity that
  vanishes on the faces that carry no flow,

    `Σ_sites p D(W u) = -Σ_faces (G p) (W u)`.

  The proof sums by parts on the lattice itself. A face is the lower face of exactly the site
  above it, and the upper face of exactly the site below it, so the pressure a face reads above
  it, summed against what the faces carry, is the pressure of each site against what its lower
  face carries, and likewise below. A face with no site above or below reads zero there, as a
  site beyond the grid has no face to contribute. This is the relation `DivergenceGradient`
  proves along one row, stated for the specification's own flat description of the grid and its
  masks; it holds for any masks, whether or not they are those the engine's assembly makes.

So where the continuity rows of the block operator vanish, with a scale that is not zero, the
pressure does no work on what the faces carry, the fact the uniqueness of `WeightedContinuity`
turns on.
-/

@[expose] public section

namespace MicroSimulator

namespace Shape

open _root_.MicroSimulator.Lattice

variable {s : Shape}

/-- **The site at three coordinates** is the site whose coordinates they are. -/
theorem siteAtCoordinates_eq_some_iff {x y z : ℕ} {i : s.Sites} :
    s.siteAtCoordinates x y z = some i ↔ x = i.1.val ∧ y = i.2.1.val ∧ z = i.2.2.val := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨c, c_lt⟩⟩ := i
  unfold siteAtCoordinates
  split_ifs with inside_x inside_y inside_z
  · simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]
  all_goals
    simp only [false_iff, not_and]
    intro x_eq y_eq z_eq
    omega

/-- **The site above a face** is the site whose lower face it is. -/
theorem upperSite_eq_some_iff {component : Fin 3} {f : s.Faces component} {i : s.Sites} :
    s.upperSite component f = some i ↔ f = s.lowerFace component i := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨c, c_lt⟩⟩ := f
  rw [upperSite, siteAtCoordinates_eq_some_iff]
  simp only [lowerFace, Prod.mk.injEq, Fin.mk.injEq]

/-- **The site below a face** is the site whose upper face it is. -/
theorem lowerSite_eq_some_iff {component : Fin 3} {f : s.Faces component} {i : s.Sites} :
    s.lowerSite component f = some i ↔ f = s.upperFace component i := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨c, c_lt⟩⟩ := f
  unfold lowerSite
  simp only [upperFace, Prod.mk.injEq, Fin.mk.injEq]
  split_ifs with positive
  · rw [siteAtCoordinates_eq_some_iff]
    fin_cases component <;> simp [axisStep, coordinate] at positive ⊢ <;> omega
  · simp only [false_iff, not_and]
    fin_cases component <;> simp [axisStep, coordinate] at positive ⊢ <;> omega

end Shape

namespace Theory.Flow

open Matrix Spec.Flow _root_.MicroSimulator.Lattice

variable {grid : Grid ℝ} (pressure : SiteField grid.shape ℝ) (fluid : SiteField grid.shape Bool)

/-- **The pressure of a site as the face reads it**: the pressure of a fluid site, and zero at a
solid one. -/
def maskedPressure (i : grid.shape.Sites) : ℝ :=
  if fluid i then pressure i else 0

/-- What a face reads at a site, or beyond the grid, is a sum over the sites. -/
theorem pressureAt_eq_sum (o : Option grid.shape.Sites) :
    pressureAt grid pressure fluid o =
      ∑ j, if o = some j then maskedPressure pressure fluid j else 0 := by
  cases o with
  | none => simp [pressureAt]
  | some k => simp [pressureAt, maskedPressure]

/-- **The pressure above each face**, summed against a face field, is the pressure of each site
against the field at its lower face. -/
theorem sum_pressureAt_upperSite_mul (component : Fin 3) (x : grid.shape.Faces component → ℝ) :
    ∑ f, pressureAt grid pressure fluid (grid.shape.upperSite component f) * x f =
      ∑ j, maskedPressure pressure fluid j * x (grid.shape.lowerFace component j) := by
  simp_rw [pressureAt_eq_sum, Finset.sum_mul, ite_mul, zero_mul, Shape.upperSite_eq_some_iff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq']
  simp

/-- **The pressure below each face**, summed against a face field, is the pressure of each site
against the field at its upper face. -/
theorem sum_pressureAt_lowerSite_mul (component : Fin 3) (x : grid.shape.Faces component → ℝ) :
    ∑ f, pressureAt grid pressure fluid (grid.shape.lowerSite component f) * x f =
      ∑ j, maskedPressure pressure fluid j * x (grid.shape.upperFace component j) := by
  simp_rw [pressureAt_eq_sum, Finset.sum_mul, ite_mul, zero_mul, Shape.lowerSite_eq_some_iff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq']
  simp

variable {pressure fluid} {active : FaceField grid.shape Bool}
  {velocity weight : FaceField grid.shape ℝ}

/-- **The divergence against a pressure** is, axis by axis, the masked pressure of each site
against the difference of what its faces carry. -/
theorem sum_mul_divergence_eq :
    ∑ i, pressure i * divergence grid velocity weight fluid i =
      ∑ component : Fin 3, ∑ i, maskedPressure pressure fluid i *
        ((weight component (grid.shape.upperFace component i) *
            velocity component (grid.shape.upperFace component i) -
          weight component (grid.shape.lowerFace component i) *
            velocity component (grid.shape.lowerFace component i)) / grid.spacing component) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold divergence divergenceStep maskedPressure
  simp only [List.foldl_cons, List.foldl_nil, Fin.sum_univ_three]
  split_ifs <;> ring

/-- **The gradient against what the faces carry**, along one component, is the masked pressure
of each site against what its lower face carries less what its upper face carries, over the
spacing. -/
theorem sum_gradient_mul_eq (vanishes : ∀ c f, active c f = false → velocity c f = 0)
    (component : Fin 3) :
    ∑ f, gradient grid pressure fluid active component f *
        (weight component f * velocity component f) =
      (∑ i, maskedPressure pressure fluid i *
          (weight component (grid.shape.lowerFace component i) *
            velocity component (grid.shape.lowerFace component i)) -
        ∑ i, maskedPressure pressure fluid i *
          (weight component (grid.shape.upperFace component i) *
            velocity component (grid.shape.upperFace component i))) /
        grid.spacing component := by
  have carried : ∀ f, gradient grid pressure fluid active component f *
      (weight component f * velocity component f) =
      (pressureAt grid pressure fluid (grid.shape.upperSite component f) *
          (weight component f * velocity component f) -
        pressureAt grid pressure fluid (grid.shape.lowerSite component f) *
          (weight component f * velocity component f)) / grid.spacing component := by
    intro f
    unfold gradient
    cases carries : active component f
    · rw [vanishes component f carries]
      simp
    · simp only [↓reduceIte]
      ring
  simp_rw [carried]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_pressureAt_upperSite_mul,
    sum_pressureAt_lowerSite_mul]

/-- **The gradient is the negative transpose of the weighted divergence.** For a velocity that
vanishes on the faces that carry no flow, `Σ_sites p D(W u) = -Σ_faces (G p) (W u)`. -/
theorem sum_mul_divergence (vanishes : ∀ c f, active c f = false → velocity c f = 0) :
    ∑ i, pressure i * divergence grid velocity weight fluid i =
      -∑ component : Fin 3, ∑ f, gradient grid pressure fluid active component f *
        (weight component f * velocity component f) := by
  rw [sum_mul_divergence_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun component _ => ?_
  rw [sum_gradient_mul_eq vanishes component, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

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
  have work :=
    sum_mul_divergence (pressure := pressure) (fluid := fluid) (weight := weight) vanishes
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

end Theory.Flow

end MicroSimulator

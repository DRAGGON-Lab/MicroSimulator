module

public import MicroSimulator.Flow.Kernels.Resolved.BlockSystem.Spec /- force, blockRightHandSide,
blockResidual -/
public import MicroSimulator.Flow.Kernels.Resolved.BlockOperator.Bridge /- summation by parts -/
public import MicroSimulator.Flow.Scheme.Resolved.WeightedContinuity /- IsWeightedFlow -/
public import Mathlib.Data.Matrix.Block /- blockDiagonal' -/

/-!
# The block system of the kernels is a staggered grid

`Flow.Kernels.blockOperator` is the operator the resolved solver applies, and
`Flow.Kernels.blockRightHandSide` the right-hand side it solves for. `StaggeredGrid`, `Solvability`,
and `WeightedContinuity` prove what a block system `A u + G p = f`, `D (W u) = 0` determines, for
a symmetric positive definite `A` and a gradient `G = -Dᵀ`. This module builds, from the inputs of
the kernels, the two matrices of that system, and proves that the system the engine solves is the
system of those matrices, so that those theorems are about the engine's own system.

*The unknowns.* The faces of the three components are one index, `AllFaces`, the sum of the
lattices of the faces of each component, and the sites another. A field on the faces is a vector
on that index. The engine's system holds the velocity of a face that carries flow, and zero on any
other face, `IsBlockSolution.idle`.

*The momentum operator.* `Flow.Kernels.Resolved.Momentum.Bridge` proves that the momentum operator
of each component is the stencil `L + diag(e)` of `Stencil` on a field that vanishes on the faces
that carry no flow. The momentum matrix, `momentumMatrix`, is the block diagonal matrix of the three
stencils. It is positive definite where every face of every component is joined, through faces
that carry flow, to one whose own coefficient is positive, `IsHeld`; a face that carries no flow
has the coefficient one, and holds itself. That holds wherever every face that carries flow has a
positive coefficient, which a positive drag or a step with inertia gives, and on a grid with no
drag wherever fluid is joined to a wall or a boundary: `isHeld_of_coefficient_pos` proves the
first, and `IsHeld` is the condition in general.

*The divergence.* The divergence matrix, `divergenceMatrix`, takes at a fluid site the difference
of what its upper and lower faces along each axis carry over the spacing, from the faces that
carry flow alone. On a field that vanishes on the faces that carry no flow it is the divergence of
`Divergence` with every weight one, and its negative transpose is the gradient of `Gradient` at
every face, `G_mulVec`: on a face that carries flow by the summation by parts of
`Flow.Kernels.Resolved.BlockOperator.Bridge`, and on any other face both are zero. Neither needs a
condition on the masks.

So, for masks and drag that meet the momentum operator's conditions and hold every face, a scale
of the continuity rows that is not zero, and a forcing that vanishes on the faces that carry no
flow, as the engine's forcing does:

* with every weight one and no continuity target, the engine's solutions are exactly the flows of
  the staggered grid `blockGrid`, `isBlockSolution_iff_isFlow`. So the engine's system has exactly
  one velocity, `existsUnique_isBlockSolution`, and with the engine's own forcing
  `Flow.Kernels.force`, which vanishes on the faces that carry no flow, `force_eq_zero_of_idle`,
  `existsUnique_isBlockSolution_force`; its solution minimizes the dissipation among the
  fields with no divergence, `IsBlockSolution.isMinOn_dissipation`; and the fluxes of two forcings
  through each other's ports are equal, `IsBlockSolution.conductance_symm`;
* with any weights, the engine's solutions are the weighted flows of `WeightedContinuity` on the
  same grid, `isBlockSolution_iff_isWeightedFlow`, and so the system has exactly one velocity
  wherever the weighted form `y · W A⁻¹ y` is positive on the gradients that do not vanish,
  `existsUnique_isBlockSolution_of_definite`. Weights within `α / β` of one meet that condition,
  for bounds `α` and `β` of `A` below and above, as `WeightedContinuity` proves; whether the
  weights the engine assembles meet it is not known. The weighted system is not symmetric, and the
  minimality of the dissipation and the symmetry of the conductances are not claimed for it;
* the residual of an approximate solution is the right-hand side of the system its correction
  solves: a correction that solves that system, added to the approximation, solves the system,
  `IsBlockSolution.add_correction`. Refinement over `ℝ` loses nothing.
-/

@[expose] public section

namespace MicroSimulator

open Matrix

section BlockDiagonal

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : κ → Type*} [∀ k, Fintype (m k)]

/-- **A block diagonal matrix acts block by block.** -/
theorem blockDiagonal'_mulVec_apply (M : ∀ k, Matrix (m k) (m k) ℝ) (v : (Σ k, m k) → ℝ) (k : κ)
    (i : m k) : (blockDiagonal' M *ᵥ v) ⟨k, i⟩ = (M k *ᵥ fun j => v ⟨k, j⟩) i := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp only [blockDiagonal'_apply_eq]
  · intro k' _ different
    exact Finset.sum_eq_zero fun j _ => by
      rw [blockDiagonal'_apply_ne M i j (Ne.symm different), zero_mul]
  · intro outside
    exact absurd (Finset.mem_univ k) outside

/-- **A block diagonal matrix of positive definite blocks is positive definite.** -/
theorem posDef_blockDiagonal' {ν : Type*} [Finite ν] [DecidableEq ν] {n : ν → Type*}
    [∀ k, Finite (n k)] (M : ∀ k, Matrix (n k) (n k) ℝ) (positive : ∀ k, (M k).PosDef) :
    (blockDiagonal' M).PosDef := by
  have := Fintype.ofFinite ν
  have : ∀ k, Fintype (n k) := fun k => Fintype.ofFinite (n k)
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [IsHermitian, blockDiagonal'_conjTranspose]
    exact congrArg blockDiagonal' (funext fun k => (positive k).isHermitian)
  · intro x x_ne_zero
    rw [star_trivial]
    have by_block : x ⬝ᵥ blockDiagonal' M *ᵥ x =
        ∑ k, (fun j => x ⟨k, j⟩) ⬝ᵥ M k *ᵥ fun j => x ⟨k, j⟩ := by
      simp only [dotProduct]
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        rw [blockDiagonal'_mulVec_apply]
    obtain ⟨⟨k, i⟩, nonzero⟩ := Function.ne_iff.mp x_ne_zero
    have block_ne_zero : (fun j => x ⟨k, j⟩) ≠ 0 := fun vanishes =>
      nonzero (congrFun vanishes i)
    have nonneg : ∀ k', 0 ≤ (fun j => x ⟨k', j⟩) ⬝ᵥ M k' *ᵥ fun j => x ⟨k', j⟩ := by
      intro k'
      by_cases zero : (fun j => x ⟨k', j⟩) = 0
      · rw [zero, mulVec_zero, dotProduct_zero]
      · have positive' := (positive k').dotProduct_mulVec_pos zero
        rw [star_trivial] at positive'
        exact positive'.le
    have positive_k := (positive k).dotProduct_mulVec_pos block_ne_zero
    rw [star_trivial] at positive_k
    rw [by_block]
    exact lt_of_lt_of_le positive_k
      (Finset.single_le_sum (fun k' _ => nonneg k') (Finset.mem_univ k))

end BlockDiagonal

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine _root_.MicroSimulator.Lattice

/-- **The faces of every component**, as one index. -/
abbrev AllFaces (s : Shape) : Type :=
  (component : Fin 3) × s.Faces component

variable {s : Shape}

/-- **A field on the faces as a vector** on the faces of every component. -/
def faceVector (field : FaceField s ℝ) : AllFaces s → ℝ :=
  fun x => field x.1 x.2

/-- **A vector on the faces as a field** on the faces of each component. -/
def faceFieldOf (v : AllFaces s → ℝ) : FaceField s ℝ :=
  fun component i => v ⟨component, i⟩

/-- A field on the faces is the field of its vector. -/
@[simp]
theorem faceFieldOf_faceVector (field : FaceField s ℝ) : faceFieldOf (faceVector field) = field :=
  rfl

/-- A vector on the faces is the vector of its field. -/
@[simp]
theorem faceVector_faceFieldOf (v : AllFaces s → ℝ) : faceVector (faceFieldOf v) = v :=
  rfl

/-- **The dot product of two fields on the faces**, summed component by component. -/
theorem faceVector_dotProduct (x y : FaceField s ℝ) :
    faceVector x ⬝ᵥ faceVector y = ∑ component, ∑ i, x component i * y component i := by
  simp only [dotProduct, faceVector]
  rw [Fintype.sum_sigma]

variable {grid : Grid ℝ}

section Divergence

variable (grid) (active : FaceField grid.shape Bool) (fluid : SiteField grid.shape Bool)

/-- **The divergence matrix**: at a fluid site and a face that carries flow, `1 / h` if the face
is the site's upper face along its axis, `-1 / h` if it is the lower, and zero at any other site
or face. -/
noncomputable def divergenceMatrix : Matrix grid.shape.Sites (AllFaces grid.shape) ℝ :=
  fun t x =>
    if fluid t = true ∧ active x.1 x.2 = true then
      ((if x.2 = grid.shape.upperFace x.1 t then 1 else 0) -
        (if x.2 = grid.shape.lowerFace x.1 t then 1 else 0)) / grid.spacing x.1
    else 0

variable {grid active fluid}

/-- **The divergence at a fluid site, axis by axis**, of the volumes the faces carry. -/
theorem divergence_eq_sum (velocity weight : FaceField grid.shape ℝ) {t : grid.shape.Sites}
    (fluid_t : fluid t = true) :
    divergence grid velocity weight fluid t =
      ∑ component : Fin 3,
        (weight component (grid.shape.upperFace component t) *
            velocity component (grid.shape.upperFace component t) -
          weight component (grid.shape.lowerFace component t) *
            velocity component (grid.shape.lowerFace component t)) / grid.spacing component := by
  simp only [divergence, fluid_t, ↓reduceIte, axes, List.foldl_cons, List.foldl_nil,
    divergenceStep, Fin.sum_univ_three]
  ring

/-- **The divergence matrix is the divergence** of the volumes the faces carry, on a field of
volumes that vanishes on the faces that carry no flow. -/
theorem divergenceMatrix_mulVec (velocity weight : FaceField grid.shape ℝ)
    (vanishes : ∀ c f, active c f = false → weight c f * velocity c f = 0) (t : grid.shape.Sites) :
    (divergenceMatrix grid active fluid *ᵥ faceVector fun c f => weight c f * velocity c f) t =
      divergence grid velocity weight fluid t := by
  by_cases fluid_t : fluid t = true
  · rw [divergence_eq_sum velocity weight fluid_t]
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    have unmasked : ∀ f, divergenceMatrix grid active fluid t ⟨c, f⟩ *
          faceVector (fun c f => weight c f * velocity c f) ⟨c, f⟩ =
        ((if f = grid.shape.upperFace c t then (1 : ℝ) else 0) -
            (if f = grid.shape.lowerFace c t then 1 else 0)) / grid.spacing c *
          (weight c f * velocity c f) := by
      intro f
      simp only [divergenceMatrix, faceVector, fluid_t, true_and]
      by_cases carries : active c f = true
      · simp only [carries, ↓reduceIte]
      · have idle : active c f = false := by simpa using carries
        simp only [idle, Bool.false_eq_true, ↓reduceIte, vanishes c f idle, mul_zero]
    rw [Finset.sum_congr rfl fun f _ => unmasked f]
    simp only [sub_div, sub_mul, Finset.sum_sub_distrib, ite_div, zero_div, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [mulVec, dotProduct, divergenceMatrix, fluid_t, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, divergence, Bool.false_eq_true]

/-- **With every weight one, the divergence matrix is the divergence** of a velocity that
vanishes on the faces that carry no flow. -/
theorem divergenceMatrix_mulVec_one (velocity : FaceField grid.shape ℝ)
    (vanishes : ∀ c f, active c f = false → velocity c f = 0) (t : grid.shape.Sites) :
    (divergenceMatrix grid active fluid *ᵥ faceVector velocity) t =
      divergence grid velocity (fun _ _ => 1) fluid t := by
  have same := divergenceMatrix_mulVec (fluid := fluid) velocity (fun _ _ => 1)
    (fun c f idle => by rw [vanishes c f idle, mul_zero]) t
  simpa only [one_mul] using same

/-- **The negative transpose of the divergence matrix is the gradient** of the specification, at
every face. -/
theorem neg_transpose_divergenceMatrix_mulVec (pressure : SiteField grid.shape ℝ)
    (x : AllFaces grid.shape) :
    (-(divergenceMatrix grid active fluid)ᵀ *ᵥ pressure) x =
      gradient grid pressure fluid active x.1 x.2 := by
  classical
  obtain ⟨c, f⟩ := x
  by_cases carries : active c f = true
  · -- the unit field at the face vanishes on every face that carries no flow
    let unit : FaceField grid.shape ℝ := faceFieldOf (Pi.single ⟨c, f⟩ 1)
    have unit_vanishes : ∀ c' f', active c' f' = false → unit c' f' = 0 := by
      intro c' f' idle
      have different : (⟨c', f'⟩ : AllFaces grid.shape) ≠ ⟨c, f⟩ := by
        intro same
        cases same
        rw [carries] at idle
        exact Bool.noConfusion idle
      simp only [unit, faceFieldOf, Pi.single_apply, different, ↓reduceIte]
    have parts := sum_mul_divergence_eq_neg_sum_gradient_mul (grid := grid) (pressure := pressure)
      (fluid := fluid) (active := active) (velocity := unit) (weight := fun _ _ => 1)
      unit_vanishes
    have column : ∀ t, divergence grid unit (fun _ _ => 1) fluid t =
        divergenceMatrix grid active fluid t ⟨c, f⟩ := by
      intro t
      rw [← divergenceMatrix_mulVec_one unit unit_vanishes t]
      simp only [unit, faceVector_faceFieldOf, mulVec_single_one, col_apply]
    have picks : ∑ c', ∑ f', gradient grid pressure fluid active c' f' *
        ((fun _ _ => (1 : ℝ)) c' f' * unit c' f') = gradient grid pressure fluid active c f := by
      have as_vector := faceVector_dotProduct (s := grid.shape)
        (fun c' f' => gradient grid pressure fluid active c' f') unit
      simp only [one_mul]
      rw [← as_vector]
      simp only [unit, faceVector_faceFieldOf, dotProduct_single, mul_one, faceVector]
    simp only [column, picks] at parts
    have swapped : ∑ t, divergenceMatrix grid active fluid t ⟨c, f⟩ * pressure t =
        ∑ t, pressure t * divergenceMatrix grid active fluid t ⟨c, f⟩ :=
      Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [neg_mulVec, Pi.neg_apply]
    simp only [mulVec, dotProduct, transpose_apply]
    linarith
  · have idle_column : ∀ t, divergenceMatrix grid active fluid t ⟨c, f⟩ = 0 := by
      intro t
      simp only [divergenceMatrix, carries, Bool.false_eq_true, and_false, ↓reduceIte]
    rw [neg_mulVec, Pi.neg_apply]
    simp only [mulVec, dotProduct, transpose_apply, idle_column, zero_mul, Finset.sum_const_zero,
      neg_zero, gradient, carries, Bool.false_eq_true, ↓reduceIte]

end Divergence

section Momentum

variable {active present : FaceField grid.shape Bool} {faceDrag : FaceField grid.shape ℝ}
  (valid : IsMomentumInput grid active present faceDrag)

/-- **The momentum matrix**: the block diagonal matrix of the stencils `L + diag(e)` of the three
components. -/
noncomputable def momentumMatrix : Matrix (AllFaces grid.shape) (AllFaces grid.shape) ℝ :=
  blockDiagonal' fun component =>
    (faceLattice valid component).pressureGrid.stencil (faceLattice valid component).e

/-- **Every face is held**: every face of every component is joined, through faces that carry
flow, to one whose own coefficient is positive. -/
def IsHeld : Prop :=
  ∀ component i, ∃ k,
    Relation.ReflTransGen (fun a b => 0 < (faceLattice valid component).w a b) i k ∧
      0 < (faceLattice valid component).e k

variable {valid}

/-- **The momentum matrix is positive definite** where every face is held. -/
theorem posDef_momentumMatrix (held : IsHeld valid) : (momentumMatrix valid).PosDef :=
  posDef_blockDiagonal' _ fun component => posDef_stencil valid component (held component)

/-- **Every face is held where every face that carries flow has a positive coefficient**, its
drag and what the operator's own arithmetic adds, as a positive drag or a step with inertia
gives. -/
theorem isHeld_of_coefficient_pos
    (positive : ∀ component i, active component i = true →
      0 < faceDrag component i + ∑ d : Direction,
        hold component (fun j => active component j = true) (fun j => present component j = true)
          i d / grid.spacing d.1 ^ 2) :
    IsHeld valid := by
  intro component i
  refine ⟨i, Relation.ReflTransGen.refl, ?_⟩
  by_cases carries : active component i = true
  · have own : (faceLattice valid component).e i =
        faceDrag component i + ∑ d, (faceLattice valid component).wallTerm i d := by
      simp [FaceLattice.e, faceLattice, carries]
    rw [own]
    exact positive component i carries
  · simp [FaceLattice.e, faceLattice, carries]

/-- **The momentum matrix is the momentum operator** of the specification, on a velocity that
vanishes on the faces that carry no flow. -/
theorem momentumMatrix_mulVec (velocity : FaceField grid.shape ℝ)
    (vanishes : ∀ c f, active c f = false → velocity c f = 0) (x : AllFaces grid.shape) :
    (momentumMatrix valid *ᵥ faceVector velocity) x =
      momentum grid velocity active present faceDrag x.1 x.2 := by
  obtain ⟨c, i⟩ := x
  rw [momentumMatrix, blockDiagonal'_mulVec_apply,
    momentum_eq_stencil valid velocity c (vanishes c) i]
  rfl

/-- **A face that carries no flow holds its own value**: its row of the momentum matrix is the
identity's. -/
theorem momentumMatrix_mulVec_of_idle (v : AllFaces grid.shape → ℝ) {c : Fin 3}
    {i : grid.shape.Faces c} (idle : active c i = false) :
    (momentumMatrix valid *ᵥ v) ⟨c, i⟩ = v ⟨c, i⟩ := by
  rw [momentumMatrix, blockDiagonal'_mulVec_apply]
  set faces := faceLattice valid c
  have applied : (faces.pressureGrid.stencil faces.e *ᵥ fun j => v ⟨c, j⟩) i =
      ∑ j, faces.w i j * (v ⟨c, i⟩ - v ⟨c, j⟩) + faces.e i * v ⟨c, i⟩ := by
    rw [PressureGrid.stencil, add_mulVec, Pi.add_apply, PressureGrid.laplacian_mulVec,
      mulVec_diagonal]
    rfl
  have no_weight : ∀ j, faces.w i j = 0 := fun j =>
    Finset.sum_eq_zero fun d _ => by simp [faces, faceLattice, idle]
  have own : faces.e i = 1 := by simp [faces, FaceLattice.e, faceLattice, idle]
  rw [applied, own]
  simp only [no_weight, zero_mul, Finset.sum_const_zero, one_mul, zero_add]

end Momentum

section System

variable (grid) in
/-- **A solution of the engine's block system**: a velocity that vanishes on the faces that carry
no flow, and a pressure, at which the block operator is the right-hand side at every face and
every site. -/
structure IsBlockSolution (active present : FaceField grid.shape Bool)
    (faceDrag : FaceField grid.shape ℝ) (fluid : SiteField grid.shape Bool) (continuityScale : ℝ)
    (weight forcing : FaceField grid.shape ℝ) (continuity : SiteField grid.shape ℝ)
    (velocity : FaceField grid.shape ℝ) (pressure : SiteField grid.shape ℝ) : Prop where
  /-- the velocity of a face that carries no flow is zero -/
  idle : ∀ c i, active c i = false → velocity c i = 0
  /-- the block operator is the right-hand side -/
  solves : ∀ x, blockOperator grid velocity pressure active present faceDrag fluid continuityScale
    weight x = blockRightHandSide grid forcing continuity x

variable {active present : FaceField grid.shape Bool} {faceDrag : FaceField grid.shape ℝ}
  {continuityScale : ℝ} {weight forcing velocity : FaceField grid.shape ℝ}
  {continuity : SiteField grid.shape ℝ} {pressure : SiteField grid.shape ℝ}

variable {fluid : SiteField grid.shape Bool}

/-- **The momentum rows of a solution**: at every face, the block operator is the forcing. -/
theorem IsBlockSolution.balance
    (solution : IsBlockSolution grid active present faceDrag fluid continuityScale weight forcing
      continuity velocity pressure) (c : Fin 3) (i : grid.shape.Faces c) :
    blockFace grid velocity pressure active present faceDrag fluid c i = forcing c i :=
  solution.solves (.inl ⟨c, i⟩)

/-- **The continuity rows of a solution**: at every site, the block operator is the continuity
target. -/
theorem IsBlockSolution.conserves
    (solution : IsBlockSolution grid active present faceDrag fluid continuityScale weight forcing
      continuity velocity pressure) (t : grid.shape.Sites) :
    blockSite grid velocity fluid continuityScale weight t = continuity t :=
  solution.solves (.inr t)

variable (valid : IsMomentumInput grid active present faceDrag) (held : IsHeld valid)
  {fluid : SiteField grid.shape Bool}

variable (fluid) in
/-- **The block system of the kernels as a staggered grid**: the momentum matrix and the
divergence matrix. -/
noncomputable def blockGrid : StaggeredGrid (AllFaces grid.shape) grid.shape.Sites where
  A := momentumMatrix valid
  D := divergenceMatrix grid active fluid
  posDef_A := posDef_momentumMatrix held

/-- **The gradient of the grid is the gradient of the specification.** -/
theorem blockGrid_G_mulVec (p : SiteField grid.shape ℝ) :
    (blockGrid valid held fluid).G *ᵥ p = faceVector (gradient grid p fluid active) := by
  funext x
  exact neg_transpose_divergenceMatrix_mulVec p x

/-- **The face part of the block operator is the grid's momentum balance**, on a velocity that
vanishes on the faces that carry no flow. -/
theorem blockFace_eq (vanishes : ∀ c f, active c f = false → velocity c f = 0)
    (x : AllFaces grid.shape) :
    blockFace grid velocity pressure active present faceDrag fluid x.1 x.2 =
      ((blockGrid valid held fluid).A *ᵥ faceVector velocity +
        (blockGrid valid held fluid).G *ᵥ pressure) x := by
  rw [Pi.add_apply, blockGrid_G_mulVec, blockFace]
  exact congrArg₂ (· + ·) (momentumMatrix_mulVec velocity vanishes x).symm rfl

/-- **The site part of the block operator is the scale times the grid's divergence of the volumes
the faces carry**, on a velocity that vanishes on the faces that carry no flow. -/
theorem blockSite_eq (vanishes : ∀ c f, active c f = false → velocity c f = 0)
    (t : grid.shape.Sites) :
    blockSite grid velocity fluid continuityScale weight t =
      continuityScale *
        ((blockGrid valid held fluid).D *ᵥ (faceVector weight * faceVector velocity)) t := by
  have carried := divergenceMatrix_mulVec (fluid := fluid) velocity weight
    (fun c f idle => by rw [vanishes c f idle, mul_zero]) t
  rw [blockSite, ← carried]
  rfl

/-- **The engine's solutions are the weighted flows of the grid.** For a scale of the continuity
rows that is not zero and a forcing that vanishes on the faces that carry no flow, a velocity and
a pressure solve the engine's block system with no continuity target exactly when they are a
weighted flow of `WeightedContinuity` on `blockGrid`. -/
theorem isBlockSolution_iff_isWeightedFlow (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0) :
    IsBlockSolution grid active present faceDrag fluid continuityScale weight forcing 0 velocity
        pressure ↔
      (blockGrid valid held fluid).IsWeightedFlow (faceVector weight) (faceVector forcing)
        (faceVector velocity) pressure := by
  constructor
  · intro solution
    refine ⟨funext fun x => ?_, funext fun t => ?_⟩
    · rw [← blockFace_eq valid held solution.idle x, solution.balance]
      rfl
    · have site := solution.conserves t
      rw [blockSite_eq valid held solution.idle] at site
      exact (mul_eq_zero.mp site).resolve_left scale_ne_zero
  · intro flow
    have idle : ∀ c i, active c i = false → velocity c i = 0 := by
      intro c i inactive
      have row := congrFun flow.momentum ⟨c, i⟩
      rw [Pi.add_apply, blockGrid_G_mulVec] at row
      change (momentumMatrix valid *ᵥ faceVector velocity) ⟨c, i⟩ +
        gradient grid pressure fluid active c i = forcing c i at row
      rw [momentumMatrix_mulVec_of_idle _ inactive, forcing_idle c i inactive] at row
      simpa [gradient, inactive, faceVector] using row
    refine ⟨idle, ?_⟩
    rintro (⟨c, i⟩ | t)
    · change blockFace grid velocity pressure active present faceDrag fluid c i = forcing c i
      rw [blockFace_eq valid held idle ⟨c, i⟩, flow.momentum]
      rfl
    · change blockSite grid velocity fluid continuityScale weight t = 0
      rw [blockSite_eq valid held idle, flow.incompressible, Pi.zero_apply, mul_zero]

/-- **With every weight one, the engine's solutions are the flows of the grid**, the system of
`StaggeredGrid`. -/
theorem isBlockSolution_iff_isFlow (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0) :
    IsBlockSolution grid active present faceDrag fluid continuityScale (fun _ _ => 1) forcing 0
        velocity pressure ↔
      (blockGrid valid held fluid).IsFlow (faceVector forcing) (faceVector velocity) pressure := by
  rw [isBlockSolution_iff_isWeightedFlow valid held scale_ne_zero forcing_idle]
  exact StaggeredGrid.isWeightedFlow_one_iff

include valid held in
/-- **The engine's block system has exactly one velocity**, with every weight one, for every
forcing that vanishes on the faces that carry no flow. -/
theorem existsUnique_isBlockSolution (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0) :
    ∃! velocity : FaceField grid.shape ℝ, ∃ pressure,
      IsBlockSolution grid active present faceDrag fluid continuityScale (fun _ _ => 1) forcing 0
        velocity pressure := by
  obtain ⟨u, ⟨p, flow⟩, unique⟩ :=
    (blockGrid valid held fluid).existsUnique_velocity (faceVector forcing)
  refine ⟨faceFieldOf u, ⟨p, (isBlockSolution_iff_isFlow valid held scale_ne_zero
    forcing_idle).mpr flow⟩, fun v ⟨q, solution⟩ => ?_⟩
  have same := unique (faceVector v)
    ⟨q, (isBlockSolution_iff_isFlow valid held scale_ne_zero forcing_idle).mp solution⟩
  rw [← same]
  rfl

/-- **The engine's forcing vanishes on the faces that carry no flow**, whatever the fluid mask,
pressures, and force of the cells it is formed from. -/
theorem force_eq_zero_of_idle (forceFluid : SiteField grid.shape Bool)
    (boundaryPressure : FaceField grid.shape ℝ) (hasKnown : Bool)
    (knownPressure : SiteField grid.shape ℝ) (hasCells : Bool)
    (source : Fin 3 → SiteField grid.shape ℝ) (c : Fin 3) (i : grid.shape.Faces c)
    (idle : active c i = false) :
    force grid active forceFluid boundaryPressure hasKnown knownPressure hasCells source c i = 0 :=
  by simp [force, idle]

include valid held in
/-- **The engine's block system has exactly one velocity for the engine's forcing**, with every
weight one: the forcing `Flow.Kernels.force` meets the condition of
`existsUnique_isBlockSolution` for any inputs. -/
theorem existsUnique_isBlockSolution_force (scale_ne_zero : continuityScale ≠ 0)
    (forceFluid : SiteField grid.shape Bool) (boundaryPressure : FaceField grid.shape ℝ)
    (hasKnown : Bool) (knownPressure : SiteField grid.shape ℝ) (hasCells : Bool)
    (source : Fin 3 → SiteField grid.shape ℝ) :
    ∃! velocity : FaceField grid.shape ℝ, ∃ pressure,
      IsBlockSolution grid active present faceDrag fluid continuityScale (fun _ _ => 1)
        (force grid active forceFluid boundaryPressure hasKnown knownPressure hasCells source) 0
        velocity pressure :=
  existsUnique_isBlockSolution valid held scale_ne_zero
    (force_eq_zero_of_idle forceFluid boundaryPressure hasKnown knownPressure hasCells source)

include valid held in
/-- **The engine's weighted block system has exactly one velocity** for every forcing that
vanishes on the faces that carry no flow, where the weighted form `y · W A⁻¹ y` is positive on
every gradient `y = Dᵀ q` that does not vanish. Whether the weights the engine assembles meet
that condition is not known. -/
theorem existsUnique_isBlockSolution_of_definite (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (definite : ∀ q : grid.shape.Sites → ℝ, (divergenceMatrix grid active fluid)ᵀ *ᵥ q ≠ 0 →
      0 < ((divergenceMatrix grid active fluid)ᵀ *ᵥ q) ⬝ᵥ
        (faceVector weight * ((momentumMatrix valid)⁻¹ *ᵥ
          ((divergenceMatrix grid active fluid)ᵀ *ᵥ q)))) :
    ∃! velocity : FaceField grid.shape ℝ, ∃ pressure,
      IsBlockSolution grid active present faceDrag fluid continuityScale weight forcing 0
        velocity pressure := by
  classical
  obtain ⟨u, ⟨p, flow⟩, unique⟩ :=
    (blockGrid valid held fluid).existsUnique_weighted_velocity definite (faceVector forcing)
  refine ⟨faceFieldOf u, ⟨p, (isBlockSolution_iff_isWeightedFlow valid held scale_ne_zero
    forcing_idle).mpr flow⟩, fun v ⟨q, solution⟩ => ?_⟩
  have same := unique (faceVector v)
    ⟨q, (isBlockSolution_iff_isWeightedFlow valid held scale_ne_zero forcing_idle).mp solution⟩
  rw [← same]
  rfl

variable (grid active present faceDrag) in
/-- **The dissipation of a velocity**, `½ Σ u (A u) - Σ f u`, with the momentum operator of the
specification. -/
noncomputable def dissipation (forcing velocity : FaceField grid.shape ℝ) : ℝ :=
  1 / 2 * ∑ c, ∑ i, velocity c i * momentum grid velocity active present faceDrag c i -
    ∑ c, ∑ i, forcing c i * velocity c i

/-- **The dissipation of the specification is the grid's**, on a velocity that vanishes on the
faces that carry no flow. -/
theorem dissipation_eq (vanishes : ∀ c f, active c f = false → velocity c f = 0) :
    dissipation grid active present faceDrag forcing velocity =
      (blockGrid valid held fluid).dissipation (faceVector forcing) (faceVector velocity) := by
  have applied : (blockGrid valid held fluid).A *ᵥ faceVector velocity =
      faceVector (momentum grid velocity active present faceDrag) :=
    funext fun x => momentumMatrix_mulVec velocity vanishes x
  rw [StaggeredGrid.dissipation, applied, faceVector_dotProduct, faceVector_dotProduct,
    dissipation]

include valid held in
/-- **The engine's solution minimizes the dissipation**, with every weight one, among the
velocities that vanish on the faces that carry no flow and have no divergence at any site. -/
theorem IsBlockSolution.isMinOn_dissipation (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (solution : IsBlockSolution grid active present faceDrag fluid continuityScale (fun _ _ => 1)
      forcing 0 velocity pressure) :
    IsMinOn (dissipation grid active present faceDrag forcing)
      {v | (∀ c i, active c i = false → v c i = 0) ∧
        ∀ t, divergence grid v (fun _ _ => 1) fluid t = 0} velocity := by
  have flow := (isBlockSolution_iff_isFlow valid held scale_ne_zero forcing_idle).mp solution
  have least := flow.isMinOn_dissipation
  rw [isMinOn_iff] at least ⊢
  rintro v ⟨idle, no_divergence⟩
  have allowed : (blockGrid valid held fluid).D *ᵥ faceVector v = 0 :=
    funext fun t => (divergenceMatrix_mulVec_one v idle t).trans (no_divergence t)
  rw [dissipation_eq valid held solution.idle, dissipation_eq valid held idle]
  exact least (faceVector v) allowed

include valid held in
/-- **The engine's ports are reciprocal**, with every weight one: for two forcings that vanish on
the faces that carry no flow, the work of each on the other's solution is the same,
`Σ f_j u_k = Σ f_k u_j`. -/
theorem IsBlockSolution.conductance_symm {κ : Type*}
    {forcings velocities : κ → FaceField grid.shape ℝ}
    {pressures : κ → SiteField grid.shape ℝ} (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ k c i, active c i = false → forcings k c i = 0)
    (solutions : ∀ k, IsBlockSolution grid active present faceDrag fluid continuityScale
      (fun _ _ => 1) (forcings k) 0 (velocities k) (pressures k)) (j k : κ) :
    ∑ c, ∑ i, forcings j c i * velocities k c i = ∑ c, ∑ i, forcings k c i * velocities j c i := by
  have flows := fun k =>
    (isBlockSolution_iff_isFlow valid held scale_ne_zero (forcing_idle k)).mp (solutions k)
  have symmetric := StaggeredGrid.conductance_symm flows j k
  rwa [faceVector_dotProduct, faceVector_dotProduct] at symmetric

end System

section Correction

variable {active present : FaceField grid.shape Bool} {faceDrag : FaceField grid.shape ℝ}
  {fluid : SiteField grid.shape Bool} {continuityScale : ℝ}
  {weight forcing velocity velocity' : FaceField grid.shape ℝ}
  {continuity : SiteField grid.shape ℝ} {pressure pressure' : SiteField grid.shape ℝ}
  (valid : IsMomentumInput grid active present faceDrag)

include valid in
/-- **The face part of the block operator is linear** in velocities that vanish on the faces
that carry no flow. -/
theorem blockFace_add (vanishes : ∀ c f, active c f = false → velocity c f = 0)
    (vanishes' : ∀ c f, active c f = false → velocity' c f = 0) (c : Fin 3)
    (i : grid.shape.Faces c) :
    blockFace grid (velocity + velocity') (pressure + pressure') active present faceDrag fluid c i =
      blockFace grid velocity pressure active present faceDrag fluid c i +
        blockFace grid velocity' pressure' active present faceDrag fluid c i := by
  have sum_vanishes : ∀ c f, active c f = false → (velocity + velocity') c f = 0 :=
    fun c f idle => by simp [vanishes c f idle, vanishes' c f idle]
  have sum_momentum : (momentumMatrix valid *ᵥ faceVector (velocity + velocity')) ⟨c, i⟩ =
      momentum grid (velocity + velocity') active present faceDrag c i :=
    momentumMatrix_mulVec (valid := valid) _ sum_vanishes ⟨c, i⟩
  have own_momentum : (momentumMatrix valid *ᵥ faceVector velocity) ⟨c, i⟩ =
      momentum grid velocity active present faceDrag c i :=
    momentumMatrix_mulVec (valid := valid) _ vanishes ⟨c, i⟩
  have other_momentum : (momentumMatrix valid *ᵥ faceVector velocity') ⟨c, i⟩ =
      momentum grid velocity' active present faceDrag c i :=
    momentumMatrix_mulVec (valid := valid) _ vanishes' ⟨c, i⟩
  have gradients : ∀ q : SiteField grid.shape ℝ,
      (-(divergenceMatrix grid active fluid)ᵀ *ᵥ q) ⟨c, i⟩ = gradient grid q fluid active c i :=
    fun q => neg_transpose_divergenceMatrix_mulVec q ⟨c, i⟩
  have split : faceVector (velocity + velocity') = faceVector velocity + faceVector velocity' :=
    rfl
  rw [blockFace, blockFace, blockFace, ← sum_momentum, ← own_momentum, ← other_momentum,
    ← gradients, ← gradients, ← gradients, split, mulVec_add, mulVec_add, Pi.add_apply,
    Pi.add_apply]
  ring

/-- **The site part of the block operator is linear** in velocities that vanish on the faces
that carry no flow. -/
theorem blockSite_add (vanishes : ∀ c f, active c f = false → velocity c f = 0)
    (vanishes' : ∀ c f, active c f = false → velocity' c f = 0) (t : grid.shape.Sites) :
    blockSite grid (velocity + velocity') fluid continuityScale weight t =
      blockSite grid velocity fluid continuityScale weight t +
        blockSite grid velocity' fluid continuityScale weight t := by
  have carried : ∀ u : FaceField grid.shape ℝ, (∀ c f, active c f = false → u c f = 0) →
      (divergenceMatrix grid active fluid *ᵥ faceVector fun c f => weight c f * u c f) t =
        divergence grid u weight fluid t :=
    fun u idle => divergenceMatrix_mulVec u weight (fun c f off => by rw [idle c f off, mul_zero]) t
  have sum_vanishes : ∀ c f, active c f = false → (velocity + velocity') c f = 0 :=
    fun c f idle => by simp [vanishes c f idle, vanishes' c f idle]
  have split : (faceVector fun c f => weight c f * (velocity + velocity') c f) =
      (faceVector fun c f => weight c f * velocity c f) +
        faceVector fun c f => weight c f * velocity' c f :=
    funext fun x => mul_add _ _ _
  rw [blockSite, blockSite, blockSite, ← carried _ sum_vanishes, ← carried _ vanishes,
    ← carried _ vanishes', split, mulVec_add, Pi.add_apply]
  ring

include valid in
/-- **A correction solves for the residual.** For a forcing that vanishes on the faces that carry
no flow and a continuity target that vanishes at solid sites: if `(u, p)` vanishes on the faces
that carry no flow and `(δu, δp)` solves the block system whose right-hand side is the residual of
`(u, p)`, then `(u + δu, p + δp)` solves the block system. -/
theorem IsBlockSolution.add_correction {correction : FaceField grid.shape ℝ}
    {pressureCorrection : SiteField grid.shape ℝ}
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (continuity_solid : ∀ t, fluid t = false → continuity t = 0)
    (vanishes : ∀ c f, active c f = false → velocity c f = 0)
    (corrects : IsBlockSolution grid active present faceDrag fluid continuityScale weight
      (fun c i => blockResidual grid velocity pressure active present faceDrag fluid
        continuityScale weight forcing continuity (.inl ⟨c, i⟩))
      (fun t => blockResidual grid velocity pressure active present faceDrag fluid
        continuityScale weight forcing continuity (.inr t))
      correction pressureCorrection) :
    IsBlockSolution grid active present faceDrag fluid continuityScale weight forcing continuity
      (velocity + correction) (pressure + pressureCorrection) := by
  refine ⟨fun c i idle => by simp [vanishes c i idle, corrects.idle c i idle], ?_⟩
  rintro (⟨c, i⟩ | t)
  · change blockFace grid (velocity + correction) (pressure + pressureCorrection) active present
      faceDrag fluid c i = forcing c i
    by_cases carries : active c i = true
    · have corrected := corrects.balance c i
      simp only [blockResidual, carries, ↓reduceIte] at corrected
      rw [blockFace_add valid vanishes corrects.idle, corrected]
      ring
    · have idle : active c i = false := by simpa using carries
      simp [blockFace, momentum, gradient, idle, forcing_idle c i idle]
  · change blockSite grid (velocity + correction) fluid continuityScale weight t = continuity t
    by_cases fluid_t : fluid t = true
    · have corrected := corrects.conserves t
      simp only [blockResidual, fluid_t, ↓reduceIte] at corrected
      rw [blockSite_add vanishes corrects.idle, corrected]
      ring
    · have solid : fluid t = false := by simpa using fluid_t
      simp [blockSite, divergence, solid, continuity_solid t solid]

end Correction

end Flow.Kernels

end MicroSimulator

module

public import MicroSimulator.Flow.Scheme.PressureGrid /- PressureGrid, its energy -/
public import MicroSimulator.Flow.Scheme.Resolved.StaggeredGrid /- StaggeredGrid -/

/-!
# The momentum operator of the engine's stencil

`StaggeredGrid` proves its theorems for any momentum operator that is symmetric and positive
definite. This module shows that the operator the resolved solver assembles is one.

On each face the viscous term is the centered second difference along each axis: the face is
joined to each neighboring face that carries flow by a weight `1 / h²`, and it gives up
`w (u_i - u_j)` to each. That part of the operator is the outflow of a pressure grid whose
"columns" are the faces.

Everything else lands on the face's own coefficient, and none of it is negative.

* A *wall* beside the face holds a zero at its distance. A wall at distance `θ h` adds the
  coefficient `1 / (θ h²)`: `2 / h²` for a wall half a spacing away, which is the reflected
  ghost value of a wall on the faces between sites, and `1 / h²` for a held zero one spacing
  away.
* The *drag* of the cells and of any porous region adds its density.
* The *inertia* of a step adds the density over the viscosity and the step.

So the operator is `A = L + diag(e)` with `e ≥ 0`, and

  `x · A x = ½ Σ_i Σ_j w_ij (x_i - x_j)² + Σ_i e_i x_i²`.

This vanishes only if `x` is uniform along every chain of joined faces and zero wherever `e` is
positive. If the faces are connected and one of them has a wall, drag, or inertia, then `x = 0`.
The operator is positive definite, and every theorem of `StaggeredGrid` and `Solvability` applies
to it: the engine's system has exactly one velocity for every forcing.

A velocity component in a channel is connected through its own faces, and every channel has a
wall, so the condition is the ordinary one. It fails only for a set of faces with no wall, no
drag, and no inertia anywhere, which is fluid that nothing holds.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-- **The coefficient a wall adds** to the face beside it, `1 / (θ h²)`, for a wall at the
distance `θ` spacings. -/
noncomputable def wallCoefficient (θ h : ℝ) : ℝ :=
  1 / (θ * h ^ 2)

variable {θ h : ℝ}

/-- A wall half a spacing away adds `2 / h²`: the reflected ghost value. -/
theorem wallCoefficient_half : wallCoefficient (1 / 2) h = 2 / h ^ 2 := by
  unfold wallCoefficient
  rw [one_div_mul_eq_div, one_div_div]

/-- A held zero one spacing away adds `1 / h²`. -/
theorem wallCoefficient_one : wallCoefficient 1 h = 1 / h ^ 2 := by
  simp [wallCoefficient]

/-- A wall never lowers a face's coefficient. -/
theorem wallCoefficient_pos (θ_pos : 0 < θ) (h_ne_zero : h ≠ 0) : 0 < wallCoefficient θ h := by
  unfold wallCoefficient
  positivity

namespace PressureGrid

variable {φ : Type*} [Fintype φ] [DecidableEq φ] (faces : PressureGrid φ)

/-- **The matrix of the outflow**: `Σ_m w_im` on the diagonal, less `w_ij`. -/
def laplacian : Matrix φ φ ℝ :=
  fun i j => (if i = j then ∑ m, faces.w i m else 0) - faces.w i j

/-- **The momentum operator of a stencil**, `A = L + diag(e)`: the viscous differences between
joined faces, and on each face what its walls, the drag, and the inertia add. -/
def stencil (e : φ → ℝ) : Matrix φ φ ℝ :=
  faces.laplacian + diagonal e

variable {faces} {e x : φ → ℝ}

/-- The matrix of the outflow applied to a field is its outflow. -/
theorem laplacian_mulVec (i : φ) : (faces.laplacian *ᵥ x) i = faces.outflow x i := by
  simp only [laplacian, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, outflow, mul_sub, Finset.sum_mul]

/-- The matrix of the outflow is symmetric. -/
theorem transpose_laplacian : faces.laplacianᵀ = faces.laplacian := by
  ext i j
  simp only [transpose_apply, laplacian, faces.w_symm j i]
  by_cases same : i = j
  · rw [same]
  · simp [same, Ne.symm same]

/-- **The energy of the stencil**,
`x · A x = Σ_i x_i (L x)_i + Σ_i e_i x_i²`. -/
theorem dotProduct_stencil :
    x ⬝ᵥ faces.stencil e *ᵥ x = ∑ i, x i * faces.outflow x i + ∑ i, e i * x i ^ 2 := by
  simp only [stencil, add_mulVec, dotProduct_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [laplacian_mulVec]
  · simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **The stencil is positive definite** where nothing lowers a face's coefficient and every face
is joined, through faces that are joined to one another, to a face that has a wall, drag, or
inertia. -/
theorem posDef_stencil_of_reaches (e_nonneg : ∀ i, 0 ≤ e i)
    (reaches : ∀ i, ∃ k, Relation.ReflTransGen (fun a b => 0 < faces.w a b) i k ∧ 0 < e k) :
    (faces.stencil e).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, stencil, transpose_add,
      transpose_laplacian, diagonal_transpose]
  · intro x x_ne_zero
    rw [star_trivial, dotProduct_stencil]
    have viscous_nonneg := faces.sum_mul_outflow_nonneg (p := x)
    have held_nonneg : ∀ i ∈ Finset.univ, 0 ≤ e i * x i ^ 2 :=
      fun i _ => mul_nonneg (e_nonneg i) (sq_nonneg _)
    have held_sum_nonneg := Finset.sum_nonneg held_nonneg
    by_contra not_positive
    have viscous_zero : ∑ i, x i * faces.outflow x i = 0 := by linarith
    have held_zero : ∑ i, e i * x i ^ 2 = 0 := by linarith
    have across := faces.eq_across_of_energy_eq_zero viscous_zero
    have along : ∀ i k, Relation.ReflTransGen (fun a b => 0 < faces.w a b) i k → x i = x k := by
      intro i k chain
      induction chain with
      | refl => rfl
      | tail _ step previous => rw [previous, across _ _ step]
    apply x_ne_zero
    funext i
    obtain ⟨k, chain, k_held⟩ := reaches i
    have term_zero := (Finset.sum_eq_zero_iff_of_nonneg held_nonneg).mp held_zero k
      (Finset.mem_univ k)
    have x_k_zero : x k = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp term_zero).resolve_left k_held.ne')
    rw [along i k chain, x_k_zero]
    rfl

/-- **The stencil is positive definite** where the faces are connected, nothing lowers a face's
coefficient, and some face has a wall, drag, or inertia. -/
theorem posDef_stencil (connected : faces.IsConnected) (e_nonneg : ∀ i, 0 ≤ e i)
    (held : ∃ i, 0 < e i) : (faces.stencil e).PosDef := by
  obtain ⟨k, k_held⟩ := held
  exact posDef_stencil_of_reaches e_nonneg fun i => ⟨k, connected i k, k_held⟩

/-- **The flow system of a stencil.** A stencil whose faces are all joined, with any divergence, is
a staggered grid, so its system has exactly one velocity for every forcing. The engine's operator
joins the faces of one component at a time, and only those that flow can reach from one another;
`Flow.Kernels.blockGrid` is the staggered grid of the engine's own. -/
def staggeredGrid {ι : Type*} [Fintype ι] (D : Matrix ι φ ℝ) (connected : faces.IsConnected)
    (e_nonneg : ∀ i, 0 ≤ e i) (held : ∃ i, 0 < e i) : StaggeredGrid φ ι where
  A := faces.stencil e
  D := D
  posDef_A := posDef_stencil connected e_nonneg held

end PressureGrid

end MicroSimulator

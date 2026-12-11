module

public import MicroSimulator.Flow.Scheme.Resolved.StaggeredGrid /- StaggeredGrid, IsFlow -/
public import Mathlib.LinearAlgebra.Dual.Lemmas /- range_dualMap_eq_dualAnnihilator_ker -/
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse /- A⁻¹ -/

/-!
# The flow system has a solution

`StaggeredGrid` shows that the block system `A u + G p = f`, `D u = 0` has at most one velocity.
This module shows that it has one, for every forcing.

Eliminate the velocity. The momentum operator is invertible, so the balance of momentum gives
`u = A⁻¹ (f + Dᵀ p)`, and the velocity has no divergence exactly when the pressure solves

  `S p = -D A⁻¹ f`,   `S = D A⁻¹ Dᵀ`.

`S` is the *Schur complement* of the system, the operator the pressure solve of the engine
approximates. It is symmetric, and `p · S p = (Dᵀ p) · A⁻¹ (Dᵀ p)`, so `S p = 0` exactly when
`Dᵀ p = 0`: the Schur complement annihilates what the gradient annihilates and nothing more.

That is what makes the pressure equation solvable even where the pressure is not unique. A
symmetric system `S p = r` has a solution when `r` is orthogonal to everything `S` annihilates,
and the right side here is: for `w` with `Dᵀ w = 0`,
`(D A⁻¹ f) · w = (A⁻¹ f) · (Dᵀ w) = 0`.

The step from "orthogonal to the kernel" to "in the range" is the one fact of linear algebra the
proof needs, `exists_transpose_mulVec_eq`.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-- **A vector orthogonal to the kernel of a matrix is in the range of its transpose.** -/
theorem exists_transpose_mulVec_eq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (r : n → ℝ) (orthogonal : ∀ w, M *ᵥ w = 0 → r ⬝ᵥ w = 0) : ∃ p, Mᵀ *ᵥ p = r := by
  classical
  -- the functional `w ↦ r · w` annihilates the kernel of `M`
  let functional : Module.Dual ℝ (n → ℝ) :=
    { toFun := fun w => r ⬝ᵥ w
      map_add' := fun w w' => dotProduct_add r w w'
      map_smul' := fun a w => by simp [dotProduct_smul] }
  have annihilates : functional ∈ (LinearMap.ker M.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w w_in_kernel
    exact orthogonal w (LinearMap.mem_ker.mp w_in_kernel)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at annihilates
  obtain ⟨ψ, ψ_maps⟩ := annihilates
  refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
  funext j
  have at_basis := congrArg (fun g : Module.Dual ℝ (n → ℝ) => g (Pi.single j 1)) ψ_maps
  simp only [LinearMap.dualMap_apply, functional, LinearMap.coe_mk, AddHom.coe_mk,
    dotProduct_single, mul_one, Matrix.mulVecLin_apply] at at_basis
  rw [← at_basis, LinearMap.pi_apply_eq_sum_univ ψ]
  simp only [mulVec, dotProduct, transpose_apply, Pi.single_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have sum_eq : (∑ x, M i x * if x = j then (1 : ℝ) else 0) = M i j := by simp
  have basis_eq : (fun l => if i = l then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext l
    simp [Pi.single_apply, eq_comm]
  rw [sum_eq, basis_eq]

namespace StaggeredGrid

variable {φ ι : Type*} [Fintype φ] [Fintype ι] [DecidableEq φ] (grid : StaggeredGrid φ ι)

/-- **The Schur complement**, `S = D A⁻¹ Dᵀ`: the operator of the pressure equation. -/
noncomputable def schur : Matrix ι ι ℝ :=
  grid.D * grid.A⁻¹ * grid.Dᵀ

variable {grid}

/-- The Schur complement is symmetric. -/
theorem transpose_schur : grid.schurᵀ = grid.schur := by
  simp only [schur, transpose_mul, transpose_transpose, transpose_nonsing_inv, grid.transpose_A,
    Matrix.mul_assoc]

/-- The energy of the Schur complement, `w · S w = (Dᵀ w) · A⁻¹ (Dᵀ w)`. -/
theorem dotProduct_schur (w : ι → ℝ) :
    w ⬝ᵥ grid.schur *ᵥ w = (grid.Dᵀ *ᵥ w) ⬝ᵥ grid.A⁻¹ *ᵥ (grid.Dᵀ *ᵥ w) := by
  rw [schur, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

/-- **The Schur complement annihilates exactly what the gradient annihilates.** -/
theorem transpose_D_mulVec_eq_zero {w : ι → ℝ} (annihilated : grid.schur *ᵥ w = 0) :
    grid.Dᵀ *ᵥ w = 0 := by
  have energy := dotProduct_schur (grid := grid) w
  rw [annihilated, dotProduct_zero] at energy
  by_contra nonzero
  have positive := grid.posDef_A.inv.dotProduct_mulVec_pos nonzero
  simp only [star_trivial] at positive
  linarith

omit [DecidableEq φ] in
/-- **A flow exists for every forcing.** -/
theorem exists_isFlow (f : φ → ℝ) : ∃ u p, grid.IsFlow f u p := by
  classical
  have invertible : IsUnit grid.A.det := isUnit_iff_ne_zero.mpr grid.posDef_A.det_pos.ne'
  -- the right side of the pressure equation is orthogonal to what the Schur complement kills
  have orthogonal : ∀ w, grid.schur *ᵥ w = 0 →
      (-(grid.D *ᵥ (grid.A⁻¹ *ᵥ f))) ⬝ᵥ w = 0 := by
    intro w annihilated
    have no_gradient := transpose_D_mulVec_eq_zero annihilated
    rw [neg_dotProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, no_gradient,
      zero_dotProduct, neg_zero]
  obtain ⟨p, pressure⟩ := exists_transpose_mulVec_eq grid.schur _ orthogonal
  rw [transpose_schur] at pressure
  refine ⟨grid.A⁻¹ *ᵥ (f + grid.Dᵀ *ᵥ p), p, ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ invertible, one_mulVec, G, neg_mulVec]
    abel
  · have split : grid.D *ᵥ (grid.A⁻¹ *ᵥ (f + grid.Dᵀ *ᵥ p)) =
        grid.D *ᵥ (grid.A⁻¹ *ᵥ f) + grid.schur *ᵥ p := by
      rw [mulVec_add, mulVec_add, schur, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [split, pressure]
    abel

omit [DecidableEq φ] in
/-- **The flow system has exactly one velocity for every forcing.** -/
theorem existsUnique_velocity (f : φ → ℝ) : ∃! u, ∃ p, grid.IsFlow f u p := by
  obtain ⟨u, p, flow⟩ := exists_isFlow (grid := grid) f
  exact ⟨u, ⟨p, flow⟩, fun u' ⟨_, flow'⟩ => flow'.u_unique flow⟩

end StaggeredGrid

end MicroSimulator

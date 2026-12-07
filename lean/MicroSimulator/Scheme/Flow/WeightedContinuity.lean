module

public import MicroSimulator.Scheme.Flow.Solvability /- StaggeredGrid, A⁻¹ -/

/-!
# Continuity with walls between sites

`StaggeredGrid` proves that the block system `A u + G p = f`, `D u = 0` has exactly one velocity,
and the proof uses one fact about the two equations: the gradient is the negative transpose of
the divergence, so the pressure does no work on a field the continuity equation allows.

Where a grid states its distance from its walls, the resolved solver's continuity equation is a
different one. Each face carries its velocity times a *weight* `W`, the volume of `WallWeight`,
and continuity balances what the faces carry:

  `A u + G p = f`,   `D (W u) = 0`,

while the gradient is still `G = -Dᵀ`, with no weight. The pressure then does work on a field
that continuity allows, and the argument of `StaggeredGrid` does not go through. With every
weight equal to one, which is a grid whose walls stand on the faces between its sites, this is
the system of `StaggeredGrid` again.

This module states what the weighted system needs in order to have one velocity. Two flows of one
forcing differ by a field `e = A⁻¹ Dᵀ q` with `D (W e) = 0`, so

  `(Dᵀ q) · W A⁻¹ (Dᵀ q) = 0`.

The velocity is therefore unique if the form `y · W A⁻¹ y` is positive on the gradients `y = Dᵀ q`
that do not vanish, and under the same condition a flow exists for every forcing: the pressure
equation's operator `D W A⁻¹ Dᵀ` is not symmetric, but its transpose annihilates only what the
gradient annihilates, and the right side is a divergence. For `W = 1` the form always is
positive, because `A⁻¹` is positive definite. For other
weights `W A⁻¹` is not symmetric, and the condition is a property of the grid: it holds for
weights near one, and nothing proved here says how far from one they may go. The engine bounds
the weights by holding a wall no nearer than a tenth of a spacing and reaching for it no farther
than one and a half.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

namespace StaggeredGrid

variable {φ ι : Type*} [Fintype φ] [Fintype ι] (grid : StaggeredGrid φ ι)

/-- **Flows with weighted continuity.** A face field `u` and a site field `p` with
`A u + G p = f` and `D (W u) = 0`, for the weight `W` of each face. -/
structure IsWeightedFlow (W f u : φ → ℝ) (p : ι → ℝ) : Prop where
  /-- the balance of momentum on every face -/
  momentum : grid.A *ᵥ u + grid.G *ᵥ p = f
  /-- no site gains or loses the volume its faces carry -/
  incompressible : grid.D *ᵥ (W * u) = 0

variable {grid} {W f u u' : φ → ℝ} {p p' : ι → ℝ}

/-- **With every weight one, the system is that of `StaggeredGrid`.** -/
theorem isWeightedFlow_one_iff : grid.IsWeightedFlow 1 f u p ↔ grid.IsFlow f u p := by
  constructor
  · intro flow
    exact ⟨flow.momentum, by simpa using flow.incompressible⟩
  · intro flow
    exact ⟨flow.momentum, by simpa using flow.incompressible⟩

/-- **The velocity is unique where the weighted form is positive on gradients.** If
`y · W A⁻¹ y > 0` for every gradient `y = Dᵀ q` that does not vanish, two flows of one forcing
have the same velocity. -/
theorem IsWeightedFlow.u_unique [DecidableEq φ]
    (definite : ∀ q : ι → ℝ, grid.Dᵀ *ᵥ q ≠ 0 →
      0 < (grid.Dᵀ *ᵥ q) ⬝ᵥ (W * (grid.A⁻¹ *ᵥ (grid.Dᵀ *ᵥ q))))
    (flow : grid.IsWeightedFlow W f u p) (flow' : grid.IsWeightedFlow W f u' p') : u = u' := by
  have invertible : IsUnit grid.A.det := isUnit_iff_ne_zero.mpr grid.posDef_A.det_pos.ne'
  -- the difference of the two flows is driven by a gradient
  have driven : grid.A *ᵥ (u - u') = grid.Dᵀ *ᵥ (p - p') := by
    have momentum := flow.momentum
    have momentum' := flow'.momentum
    rw [G, neg_mulVec] at momentum momentum'
    rw [mulVec_sub, mulVec_sub]
    have same : grid.A *ᵥ u + -(grid.Dᵀ *ᵥ p) = grid.A *ᵥ u' + -(grid.Dᵀ *ᵥ p') := by
      rw [momentum, momentum']
    have rearranged : grid.A *ᵥ u - grid.A *ᵥ u' = grid.Dᵀ *ᵥ p - grid.Dᵀ *ᵥ p' :=
      calc grid.A *ᵥ u - grid.A *ᵥ u'
          = grid.A *ᵥ u + -(grid.Dᵀ *ᵥ p) - grid.A *ᵥ u' + grid.Dᵀ *ᵥ p := by abel
        _ = grid.A *ᵥ u' + -(grid.Dᵀ *ᵥ p') - grid.A *ᵥ u' + grid.Dᵀ *ᵥ p := by rw [same]
        _ = grid.Dᵀ *ᵥ p - grid.Dᵀ *ᵥ p' := by abel
    exact rearranged
  have solved : u - u' = grid.A⁻¹ *ᵥ (grid.Dᵀ *ᵥ (p - p')) := by
    rw [← driven, mulVec_mulVec, nonsing_inv_mul _ invertible, one_mulVec]
  -- continuity allows the difference
  have allowed : grid.D *ᵥ (W * (u - u')) = 0 := by
    rw [mul_sub, mulVec_sub, flow.incompressible, flow'.incompressible, sub_zero]
  have no_work : (grid.Dᵀ *ᵥ (p - p')) ⬝ᵥ (W * (grid.A⁻¹ *ᵥ (grid.Dᵀ *ᵥ (p - p')))) = 0 := by
    rw [← solved, mulVec_transpose, ← dotProduct_mulVec, allowed, dotProduct_zero]
  have no_gradient : grid.Dᵀ *ᵥ (p - p') = 0 := by
    by_contra nonzero
    have positive := definite (p - p') nonzero
    linarith
  rw [no_gradient, mulVec_zero] at solved
  exact sub_eq_zero.mp solved

/-- **With every weight one the form is positive on gradients**, because `A⁻¹` is positive
definite. -/
theorem weighted_form_pos_one [DecidableEq φ] (q : ι → ℝ) (nonzero : grid.Dᵀ *ᵥ q ≠ 0) :
    0 < (grid.Dᵀ *ᵥ q) ⬝ᵥ ((1 : φ → ℝ) * (grid.A⁻¹ *ᵥ (grid.Dᵀ *ᵥ q))) := by
  have positive := grid.posDef_A.inv.dotProduct_mulVec_pos nonzero
  simpa only [star_trivial, one_mul] using positive

/-! ## Existence -/

section Existence

variable [DecidableEq φ] (grid) (W)

/-- **The weighted Schur complement**, `D W A⁻¹ Dᵀ`: the operator of the pressure equation when
continuity is weighted. It is not symmetric unless the weights are equal. -/
noncomputable def weightedSchur : Matrix ι ι ℝ :=
  grid.D * diagonal W * grid.A⁻¹ * grid.Dᵀ

variable {grid} {W}

omit [Fintype ι] in
/-- A diagonal matrix multiplies a field face by face. -/
theorem diagonal_mulVec_eq_mul (x : φ → ℝ) : diagonal W *ᵥ x = W * x := by
  funext i
  simp [mulVec_diagonal]

/-- The weighted Schur complement, applied. -/
theorem weightedSchur_mulVec (q : ι → ℝ) :
    grid.weightedSchur W *ᵥ q = grid.D *ᵥ (W * (grid.A⁻¹ *ᵥ (grid.Dᵀ *ᵥ q))) := by
  simp only [weightedSchur, Matrix.mul_assoc, ← mulVec_mulVec, diagonal_mulVec_eq_mul]

/-- The transpose of the weighted Schur complement, applied. -/
theorem transpose_weightedSchur_mulVec (w : ι → ℝ) :
    (grid.weightedSchur W)ᵀ *ᵥ w = grid.D *ᵥ (grid.A⁻¹ *ᵥ (W * (grid.Dᵀ *ᵥ w))) := by
  simp only [weightedSchur, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    grid.transpose_A, diagonal_transpose, Matrix.mul_assoc, ← mulVec_mulVec,
    diagonal_mulVec_eq_mul]

/-- The energy of the transpose is the weighted form of the gradient. -/
theorem dotProduct_transpose_weightedSchur (w : ι → ℝ) :
    w ⬝ᵥ (grid.weightedSchur W)ᵀ *ᵥ w =
      (grid.Dᵀ *ᵥ w) ⬝ᵥ (W * (grid.A⁻¹ *ᵥ (grid.Dᵀ *ᵥ w))) := by
  have symmetric : (grid.A⁻¹)ᵀ = grid.A⁻¹ := by
    rw [transpose_nonsing_inv, grid.transpose_A]
  rw [transpose_weightedSchur_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_mulVec,
    ← mulVec_transpose, symmetric]
  simp only [dotProduct, Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A weighted flow exists for every forcing where the weighted form is positive on
gradients.** The transpose of the weighted Schur complement then annihilates only what the
gradient annihilates, and the right side of the pressure equation is a divergence, which every
such field is orthogonal to. -/
theorem exists_isWeightedFlow
    (definite : ∀ q : ι → ℝ, grid.Dᵀ *ᵥ q ≠ 0 →
      0 < (grid.Dᵀ *ᵥ q) ⬝ᵥ (W * (grid.A⁻¹ *ᵥ (grid.Dᵀ *ᵥ q))))
    (f : φ → ℝ) : ∃ u p, grid.IsWeightedFlow W f u p := by
  have invertible : IsUnit grid.A.det := isUnit_iff_ne_zero.mpr grid.posDef_A.det_pos.ne'
  have orthogonal : ∀ w, (grid.weightedSchur W)ᵀ *ᵥ w = 0 →
      (-(grid.D *ᵥ (W * (grid.A⁻¹ *ᵥ f)))) ⬝ᵥ w = 0 := by
    intro w annihilated
    have no_gradient : grid.Dᵀ *ᵥ w = 0 := by
      have energy := dotProduct_transpose_weightedSchur (grid := grid) (W := W) w
      rw [annihilated, dotProduct_zero] at energy
      by_contra nonzero
      have positive := definite w nonzero
      linarith
    rw [neg_dotProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, no_gradient,
      zero_dotProduct, neg_zero]
  obtain ⟨p, pressure⟩ := exists_transpose_mulVec_eq (grid.weightedSchur W)ᵀ _ orthogonal
  rw [transpose_transpose, weightedSchur_mulVec] at pressure
  refine ⟨grid.A⁻¹ *ᵥ (f + grid.Dᵀ *ᵥ p), p, ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ invertible, one_mulVec, G, neg_mulVec]
    abel
  · rw [mulVec_add, mul_add, mulVec_add, pressure]
    abel

/-- **Under that condition the weighted system has exactly one velocity for every forcing.** -/
theorem existsUnique_weighted_velocity
    (definite : ∀ q : ι → ℝ, grid.Dᵀ *ᵥ q ≠ 0 →
      0 < (grid.Dᵀ *ᵥ q) ⬝ᵥ (W * (grid.A⁻¹ *ᵥ (grid.Dᵀ *ᵥ q))))
    (f : φ → ℝ) : ∃! u, ∃ p, grid.IsWeightedFlow W f u p := by
  obtain ⟨u, p, flow⟩ := exists_isWeightedFlow definite f
  exact ⟨u, ⟨p, flow⟩, fun u' ⟨_, flow'⟩ => flow'.u_unique definite flow⟩

end Existence

end StaggeredGrid

end MicroSimulator

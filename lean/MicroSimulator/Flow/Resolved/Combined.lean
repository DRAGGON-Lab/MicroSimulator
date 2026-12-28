module

public import MicroSimulator.Flow.Resolved.Corners /- FluidGrid.leak -/

/-!
# What a combination of solves leaves

A flow through ports is put together from solves that each hold one port at a pressure, and one that
has the push of the cells. The pressures of the ports are its coefficients. They follow from the
speeds that the ports state, so they are known only after the solves.

The leak of the whole counts the volume that each solve loses under the pressures of all of them. So
a small leak of every solve by itself does not give a small leak of the whole. It does when what
each loses is counted under the pressures of all, each by its size, and this test can be made before
the coefficients are known. The leak of any combination is then at most what the solves are allowed,
times a factor that has only the pressures of the combination, `FluidGrid.leak_sum_le`. What the
solves leave of the balance of forces adds up in the same way, `abs_residual_sum_le`.
-/

@[expose] public section

open scoped Matrix

namespace MicroSimulator

variable {J : Type*} [Fintype J]

/-- **The leak of a combination** `∑ⱼ cⱼ (Uⱼ, Qⱼ)` of solves. Each solve `j` loses at most `τⱼ` by
volume, counted once and once more for the pressure of every solve as a share of its size `mₖ`. No
pressure in the combination has a size above `C`. -/
theorem FluidGrid.leak_sum_le {g : FluidGrid ℝ} (h_pos : ∀ a, 0 < g.h a) (c m τ : J → ℝ) {C : ℝ}
    (U : J → g.shape.Face → ℝ) (Q : J → g.shape.Sites → ℝ) (m_pos : ∀ k, 0 < m k) (one_le : 1 ≤ C)
    (sizes : ∀ k, |c k| * m k ≤ C)
    (loses : ∀ j, (∏ a, g.h a) * ∑ t, |(g.D *ᵥ U j) t| * (1 + ∑ k, |Q k t| / m k) ≤ τ j) :
    g.leak (∑ j, c j • U j) (∑ k, c k • Q k) ≤ C * ∑ j, |c j| * τ j := by
  have V_nonneg := Finset.prod_nonneg fun a (_ : a ∈ Finset.univ) => (h_pos a).le
  have C_nonneg : 0 ≤ C := zero_le_one.trans one_le
  have lost (t : g.shape.Sites) :
      |(g.D *ᵥ ∑ j, c j • U j) t| ≤ ∑ j, |c j| * |(g.D *ᵥ U j) t| := by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  have pressed (t : g.shape.Sites) :
      1 + |(∑ k, c k • Q k) t| ≤ C * (1 + ∑ k, |Q k t| / m k) := by
    rw [Finset.sum_apply, mul_add, mul_one, Finset.mul_sum]
    refine add_le_add one_le ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_))
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_div_assoc, le_div_iff₀ (m_pos k), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (sizes k) (abs_nonneg _)
  have each (t : g.shape.Sites) :
      |(g.D *ᵥ ∑ j, c j • U j) t| * (1 + |(∑ k, c k • Q k) t|) ≤
        C * ∑ j, |c j| * (|(g.D *ᵥ U j) t| * (1 + ∑ k, |Q k t| / m k)) := by
    refine (mul_le_mul (lost t) (pressed t) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_left_comm, Finset.sum_mul]
    simp only [mul_assoc]
  unfold leak
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => each t) V_nonneg).trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ C_nonneg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (loses j) (abs_nonneg _)

/-- **What a combination leaves of the balance** of a face. The balance is linear in the solve, and
each solve `j` leaves at most `ρⱼ` of its own. -/
theorem abs_residual_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → ℝ) (G : κ → ℝ)
    (c f ρ : J → ℝ) (U : J → ι → ℝ) (Q : J → κ → ℝ)
    (left : ∀ j, |A ⬝ᵥ U j + G ⬝ᵥ Q j - f j| ≤ ρ j) :
    |A ⬝ᵥ (∑ j, c j • U j) + G ⬝ᵥ (∑ j, c j • Q j) - ∑ j, c j * f j| ≤ ∑ j, |c j| * ρ j := by
  have split : A ⬝ᵥ (∑ j, c j • U j) + G ⬝ᵥ (∑ j, c j • Q j) - ∑ j, c j * f j =
      ∑ j, c j * (A ⬝ᵥ U j + G ⬝ᵥ Q j - f j) := by
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [split]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (left j) (abs_nonneg _)

end MicroSimulator

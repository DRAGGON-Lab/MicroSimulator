module

public import MicroSimulator.Foundations.Calculus /- ℝ³ -/
public import Mathlib.MeasureTheory.Integral.Bochner.Set /- integral_mono_of_nonneg -/
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace /- volume in space -/

/-!
# Uptake follows a signal in its amount

A cell takes up a signal around it at a rate `r w c`, by its weight `w` and the concentration `c`,
where `r` is what it takes over what it reads, `∫ w c`. Where little is left of the signal, `r` may
change much with little. What the cell takes in all does not, because then there is little to take.
So the difference of two uptakes is small in the integral over all places, and in the mean square it
need not be. `integral_abs_made_sub_le` says this of all that cells make of a signal, take up of it,
and break down.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **What is taken over what is read** changes little against what there is to read. -/
theorem abs_ratio_sub_mul_le {x x₀ h h₀ L δ : ℝ} (x_nonneg : 0 ≤ x) (x_le : x ≤ L * h)
    (x₀_nonneg : 0 ≤ x₀) (x₀_le : x₀ ≤ L * h₀) (h_nonneg : 0 ≤ h) (h₀_nonneg : 0 ≤ h₀)
    (L_nonneg : 0 ≤ L) (near : |x - x₀| ≤ L * δ) (reads : |h - h₀| ≤ δ) :
    |x / h - x₀ / h₀| * h₀ ≤ 2 * L * δ := by
  have δ_nonneg : 0 ≤ δ := (abs_nonneg _).trans reads
  have ratio : x / h ≤ L := div_le_of_le_mul₀ h_nonneg L_nonneg x_le
  have ratio_nonneg : 0 ≤ x / h := by positivity
  have whole : x / h * h = x := by
    rcases h_nonneg.eq_or_lt with none | some
    · rw [← none] at x_le ⊢
      rw [mul_zero] at x_le
      rw [mul_zero]
      exact le_antisymm x_nonneg x_le
    · exact div_mul_cancel₀ _ some.ne'
  have whole₀ : x₀ / h₀ * h₀ = x₀ := by
    rcases h₀_nonneg.eq_or_lt with none | some
    · rw [← none] at x₀_le ⊢
      rw [mul_zero] at x₀_le
      rw [mul_zero]
      exact le_antisymm x₀_nonneg x₀_le
    · exact div_mul_cancel₀ _ some.ne'
  have split : (x / h - x₀ / h₀) * h₀ = (x - x₀) - x / h * (h - h₀) := by
    rw [sub_mul, whole₀, mul_sub, whole]
    ring
  rw [← abs_of_nonneg h₀_nonneg, ← abs_mul, abs_of_nonneg h₀_nonneg, split]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ratio_nonneg]
  have := mul_le_mul ratio reads (abs_nonneg _) L_nonneg
  linarith

/-- **What is made of a signal**, for the release `m`, the uptakes `r j w_j c`, and the breakdown
`ℓ φ`. -/
noncomputable def madeBy {C : Type*} [Fintype C] (m : ℝ³ → ℝ) (r : C → ℝ) (w : C → ℝ³ → ℝ)
    (c ℓ φ : ℝ³ → ℝ) (x : ℝ³) : ℝ :=
  m x - (∑ j, r j * w j x) * c x - ℓ x * φ x

/-- **What cells make of a signal changes little in all** with what decides it, by the amount of the
difference. -/
theorem integral_abs_made_sub_le {C : Type*} [Fintype C] {ν : Measure ℝ³} [IsFiniteMeasure ν]
    {m m₀ ℓ ℓ₀ c c₀ φ : ℝ³ → ℝ} {w w₀ : C → ℝ³ → ℝ} {r r₀ : C → ℝ} {L δ M ρ : ℝ}
    (L_nonneg : 0 ≤ L) (δ_nonneg : 0 ≤ δ) (r_mem : ∀ j, r j ∈ Icc 0 L)
    (near : ∀ᵐ x ∂ν, |m x - m₀ x| ≤ δ ∧ |ℓ x - ℓ₀ x| ≤ δ ∧ ℓ x ∈ Icc 0 L ∧ c₀ x ∈ Icc 0 M ∧
      ∀ j, w j x ∈ Icc 0 L ∧ |w j x - w₀ j x| ≤ δ ∧ 0 ≤ w₀ j x)
    (first : Integrable (fun x => |c x - c₀ x|) ν) (second : Integrable (fun x => |φ x - c₀ x|) ν)
    (read : ∀ j, Integrable (fun x => w₀ j x * c₀ x) ν)
    (ratio : ∀ j, |r j - r₀ j| * ∫ x, w₀ j x * c₀ x ∂ν ≤ ρ) :
    ∫ x, |madeBy m r w c ℓ φ x - madeBy m₀ r₀ w₀ c₀ ℓ₀ c₀ x| ∂ν ≤
      Fintype.card C * (L ^ 2 * (∫ x, |c x - c₀ x| ∂ν) + L * δ * M * ν.real univ + ρ) +
        L * (∫ x, |φ x - c₀ x| ∂ν) + δ * (1 + M) * ν.real univ := by
  let bound (x : ℝ³) : ℝ := ∑ j, (L ^ 2 * |c x - c₀ x| + L * δ * M +
    |r j - r₀ j| * (w₀ j x * c₀ x)) + L * |φ x - c₀ x| + δ * (1 + M)
  have parts (j : C) : Integrable (fun x => L ^ 2 * |c x - c₀ x| + L * δ * M +
      |r j - r₀ j| * (w₀ j x * c₀ x)) ν :=
    ((first.const_mul _).add (integrable_const _)).add ((read j).const_mul _)
  have sums : Integrable (fun x => ∑ j, (L ^ 2 * |c x - c₀ x| + L * δ * M +
      |r j - r₀ j| * (w₀ j x * c₀ x))) ν := integrable_finsetSum _ fun j _ => parts j
  refine (integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _)
    ((sums.add (second.const_mul L)).add (integrable_const _)) (g := bound) ?_).trans ?_
  · filter_upwards [near] with x ⟨m_near, ℓ_near, ℓ_mem, c_mem, weights⟩
    have each (j : C) : |r j * w j x * c x - r₀ j * w₀ j x * c₀ x| ≤ L ^ 2 * |c x - c₀ x| +
        L * δ * M + |r j - r₀ j| * (w₀ j x * c₀ x) := by
      obtain ⟨w_mem, w_near, w₀_nonneg⟩ := weights j
      have split : r j * w j x * c x - r₀ j * w₀ j x * c₀ x = r j * w j x * (c x - c₀ x) +
          r j * (w j x - w₀ j x) * c₀ x + (r j - r₀ j) * (w₀ j x * c₀ x) := by ring
      rw [split]
      refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (r_mem j).1, abs_of_nonneg w_mem.1, sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (r_mem j).2 w_mem.2 w_mem.1 L_nonneg)
          (abs_nonneg _)
      · rw [abs_mul, abs_mul, abs_of_nonneg (r_mem j).1, abs_of_nonneg c_mem.1]
        exact mul_le_mul (mul_le_mul (r_mem j).2 w_near (abs_nonneg _) L_nonneg) c_mem.2 c_mem.1
          (by positivity)
      · rw [abs_mul, abs_of_nonneg (mul_nonneg w₀_nonneg c_mem.1)]
    have taken : |(∑ j, r j * w j x) * c x - (∑ j, r₀ j * w₀ j x) * c₀ x| ≤
        ∑ j, (L ^ 2 * |c x - c₀ x| + L * δ * M + |r j - r₀ j| * (w₀ j x * c₀ x)) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => each j)
    have lost : |ℓ x * φ x - ℓ₀ x * c₀ x| ≤ L * |φ x - c₀ x| + δ * M := by
      have split : ℓ x * φ x - ℓ₀ x * c₀ x = ℓ x * (φ x - c₀ x) + (ℓ x - ℓ₀ x) * c₀ x := by ring
      rw [split]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg ℓ_mem.1]
        exact mul_le_mul_of_nonneg_right ℓ_mem.2 (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg c_mem.1]
        exact mul_le_mul ℓ_near c_mem.2 c_mem.1 δ_nonneg
    have split : madeBy m r w c ℓ φ x - madeBy m₀ r₀ w₀ c₀ ℓ₀ c₀ x = (m x - m₀ x) -
        ((∑ j, r j * w j x) * c x - (∑ j, r₀ j * w₀ j x) * c₀ x) -
          (ℓ x * φ x - ℓ₀ x * c₀ x) := by
      unfold madeBy
      ring
    simp only [bound]
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add m_near taken))
      lost).trans (le_of_eq ?_))
    ring
  · have two : Integrable (fun x => ∑ j, (L ^ 2 * |c x - c₀ x| + L * δ * M +
        |r j - r₀ j| * (w₀ j x * c₀ x)) + L * |φ x - c₀ x|) ν := sums.add (second.const_mul L)
    simp only [bound]
    rw [integral_add two (integrable_const _),
      integral_add sums (second.const_mul L), integral_finsetSum _ fun j _ => parts j,
      integral_const_mul, integral_const, smul_eq_mul, mul_comm (ν.real univ)]
    refine add_le_add_left (add_le_add_left ?_ _) _
    refine (Finset.sum_le_card_nsmul _ _ (L ^ 2 * (∫ x, |c x - c₀ x| ∂ν) +
      L * δ * M * ν.real univ + ρ) fun j _ => ?_).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul])
    have one : Integrable (fun x => L ^ 2 * |c x - c₀ x| + L * δ * M) ν :=
      (first.const_mul _).add (integrable_const _)
    rw [integral_add one ((read j).const_mul _),
      integral_add (first.const_mul _) (integrable_const _), integral_const_mul (L ^ 2),
      integral_const, smul_eq_mul, integral_const_mul (|r j - r₀ j|)]
    linarith [ratio j]

end MicroSimulator

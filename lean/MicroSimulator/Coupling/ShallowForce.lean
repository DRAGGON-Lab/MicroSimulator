module

public import MicroSimulator.Flow.Shallow.BrinkmanClosure /- the closure and its bound -/
public import MicroSimulator.Flow.Shallow.FaceFlux /- shallowFaceFlux -/
public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_range_sub' -/

/-!
# Cells that push shallow flow

Cells in a gap act on the fluid twice. Their drag lowers the mobility of each column of fluid, as
`Flow.Shallow.BrinkmanClosure` describes, and cells that move push the fluid along. A push `f` on a
unit volume acts as a fall `G` of the pressure does: the flow under both is the Brinkman profile for
`G + f`, `momentum_brinkmanChannel_add_force`, and the shallow mobility gives its flux to within the
same fifth-order term, `abs_shallow_sub_integral_brinkmanChannel_le`.

Along a run of columns between two ports the columns are resistors in series. They carry one flux
`Q`, and the pushes of the cells add to the difference of the pressures at the ports,

  `Q h Σ_i 1 / c_i = p_lower - p_upper + h Σ_i f_i`,

by `CarriesFlux.flux_mul_resistance`. So with the two ports at one pressure, cells that push the
fluid drive a flow in the direction they push, `CarriesFlux.flux_pos`.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-! ## One column -/

section Column

variable {G f μ k H y : ℝ}

/-- The Brinkman profile turns with its drive. -/
theorem brinkmanChannel_neg : brinkmanChannel (-G) μ k H y = -brinkmanChannel G μ k H y := by
  unfold brinkmanChannel
  ring

/-- **The balance of momentum with a body force**, `μ (u'' - k² u) + f = -G`. The Brinkman
profile for the fall `G + f` is the flow under the fall `G` and the force `f` on a unit volume:
a force along the channel acts as a fall of pressure. -/
theorem momentum_brinkmanChannel_add_force (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    μ * (-((G + f) / μ) * (cosh (k * (y - H / 2)) / cosh (k * H / 2))
      - k ^ 2 * brinkmanChannel (G + f) μ k H y) + f = -G := by
  have balance := momentum_brinkmanChannel (G := G + f) (H := H) (y := y) μ_ne_zero k_ne_zero
  linarith

/-- **The shallow flux under a push is within a fifth-order term of the exact one.** With
`a = k H / 2`, the flux `H m (G + f)` differs from the flux of the Brinkman profile by at most
`(2 |G + f| / (μ k³)) a⁵ (1 + 2a²) / (15 (3 + a²))`, whatever the signs of the fall and the
force. -/
theorem abs_shallow_sub_integral_brinkmanChannel_le (μ_pos : 0 < μ) (k_pos : 0 < k)
    (H_pos : 0 < H) :
    |H * shallowMobility μ H (k ^ 2) * (G + f)
        - ∫ y in (0 : ℝ)..H, brinkmanChannel (G + f) μ k H y| ≤
      2 * |G + f| / (μ * k ^ 3) *
        ((k * H / 2) ^ 5 * (1 + 2 * (k * H / 2) ^ 2) / (15 * (3 + (k * H / 2) ^ 2))) := by
  rcases le_total 0 (G + f) with forward | backward
  · have below := integral_brinkmanChannel_le_shallow forward μ_pos k_pos H_pos
    have close := shallow_sub_integral_brinkmanChannel_le forward μ_pos k_pos H_pos
    rw [abs_of_nonneg forward, abs_of_nonneg (by linarith)]
    exact close
  · have below := integral_brinkmanChannel_le_shallow (G := -(G + f)) (by linarith) μ_pos k_pos
      H_pos
    have close := shallow_sub_integral_brinkmanChannel_le (G := -(G + f)) (by linarith) μ_pos
      k_pos H_pos
    simp only [brinkmanChannel_neg, intervalIntegral.integral_neg] at below close
    rw [abs_of_nonpos backward, abs_of_nonpos (by linarith)]
    linarith

end Column

/-! ## A run of columns between two ports -/

section Run

variable {h Q lower upper : ℝ} {c p f : ℕ → ℝ} {n : ℕ}

/-- Half of the first and of the last of a row of numbers, with the means of each two neighbors, is
the sum of the row. -/
private theorem half_add_sum_means (x : ℕ → ℝ) (n : ℕ) :
    x 0 / 2 + ∑ j ∈ Finset.range n, (x j + x (j + 1)) / 2 + x n / 2 =
      ∑ i ∈ Finset.range (n + 1), x i := by
  induction n with
  | zero => simp
  | succ n step =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1)]
    linarith

/-- **A run carries one flux `Q`** through the columns `0, …, n`: in through the open face of the
first, half a spacing from its center, from each to the next, and out through the open face of the
last. -/
structure CarriesFlux (h : ℝ) (c p f : ℕ → ℝ) (lower upper : ℝ) (n : ℕ) (Q : ℝ) : Prop where
  /-- the flux in from the lower port -/
  first : Q = 2 * c 0 * ((lower - p 0) / h + f 0 / 2)
  /-- the flux from each column to the next -/
  between : ∀ i < n, Q = shallowFaceFlux h (c i) (c (i + 1)) (p i) (p (i + 1)) (f i) (f (i + 1))
  /-- the flux out to the upper port -/
  last : Q = 2 * c n * ((p n - upper) / h + f n / 2)

/-- **A run of columns is resistors in series, and the pushes add to the pressure difference.** -/
theorem CarriesFlux.flux_mul_resistance (run : CarriesFlux h c p f lower upper n Q)
    (h_ne_zero : h ≠ 0) (conducts : ∀ i ≤ n, 0 < c i) :
    Q * (h * ∑ i ∈ Finset.range (n + 1), 1 / c i) =
      lower - upper + h * ∑ i ∈ Finset.range (n + 1), f i := by
  have at_lower : Q * h * (1 / c 0 / 2) = lower - p 0 + h * (f 0 / 2) := by
    have := (conducts 0 n.zero_le).ne'
    rw [run.first]
    field_simp
  have at_upper : Q * h * (1 / c n / 2) = p n - upper + h * (f n / 2) := by
    have := (conducts n le_rfl).ne'
    rw [run.last]
    field_simp
  have inside : ∀ i ∈ Finset.range n, Q * h * ((1 / c i + 1 / c (i + 1)) / 2) =
      (p i - p (i + 1)) + h * ((f i + f (i + 1)) / 2) := by
    intro i i_in
    have i_lt := Finset.mem_range.mp i_in
    have drop := sub_eq_of_shallowFaceFlux (pl := p i) (pu := p (i + 1)) (fl := f i)
      (fu := f (i + 1)) h_ne_zero (conducts i i_lt.le) (conducts (i + 1) i_lt)
    rw [← run.between i i_lt] at drop
    linarith
  have summed := Finset.sum_congr rfl inside
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub', ← Finset.mul_sum] at summed
  rw [← half_add_sum_means (fun i => 1 / c i) n, ← half_add_sum_means f n]
  linear_combination at_lower + at_upper + summed

/-- **Cells that push the fluid drive a flow in the direction they push**, where the two ports stand
at one pressure. -/
theorem CarriesFlux.flux_pos (run : CarriesFlux h c p f lower lower n Q) (h_pos : 0 < h)
    (conducts : ∀ i ≤ n, 0 < c i) (pushes : 0 < ∑ i ∈ Finset.range (n + 1), f i) : 0 < Q := by
  have series := run.flux_mul_resistance h_pos.ne' conducts
  have resistance : 0 < h * ∑ i ∈ Finset.range (n + 1), 1 / c i :=
    mul_pos h_pos (Finset.sum_pos (fun i i_in =>
      one_div_pos.mpr (conducts i (Nat.lt_succ_iff.mp (Finset.mem_range.mp i_in)))) (by simp))
  refine (mul_pos_iff_of_pos_right resistance).mp ?_
  rw [series, sub_self, zero_add]
  exact mul_pos h_pos pushes

end Run

end MicroSimulator

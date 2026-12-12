module

public import MicroSimulator.Transport.Scheme.FaceFlux /- TransportGrid, rate, gain, loss -/
public import Mathlib.Data.Matrix.Mul /- B *ᵥ c -/

/-!
# Time steps that keep a concentration from going negative

A concentration is never negative, and a time step of the transport scheme should not make it
so. This module proves when the two first-order steps of the engine keep that promise.

## Forward Euler

The explicit step evaluates the rate from the old concentrations,

  `c' = c + Δt · rate(c)`.

Each site keeps the share `1 - Δt · loss_i` of its own concentration and receives shares of its
neighbors' that are not negative. So the step keeps a non-negative field non-negative as long as
no site loses more than it holds:

  `Δt · loss_i ≤ 1`,   where `loss_i = Σ_j (k_ij + max(u_ij, 0)) + λ_i`.

The engine checks a stricter bound before an explicit step, one number for the whole grid:
`Δt (2 D Σ_a 1/h_a² + Σ_a |u_a| / h_a + the greatest outflow + the greatest loss) ≤ 1`, with the
advective part doubled for the limited scheme. That the engine's number implies the bound at every
site is not proved here.

## Backward Euler

The implicit step evaluates the transport and the loss from the new concentrations,

  `c' - Δt · rate(c') = c + Δt · s`,

which is a linear system `B c' = r` for the *step matrix* `B`. Its entries off the diagonal are
`-Δt · gain_ij ≤ 0`, and each of its columns sums to `1 + Δt λ_j > 0`, because transport is
conservative: what the other sites receive of site `j` is what site `j` loses to them.

A matrix with those two properties sends only non-negative vectors to non-negative vectors. For
suppose `B c ≥ 0` and `c` is negative on a set `N` of sites. Sum the rows of `N`. A column of
`N` contributes its negative concentration times a positive number, since leaving out rows
outside `N` only drops entries that are not positive from a positive column sum. Every other
column contributes a concentration that is not negative times entries that are not positive. The
total is negative, which contradicts `B c ≥ 0`.

So the implicit step keeps a non-negative field non-negative at any step length and any loss
rate, with no bound to check. The argument uses the upwind flux through the sign of the gains: a
flux that took part of its face value from the downwind site would put a positive entry off the
diagonal. That is why the limited scheme and the Crank-Nicolson step refuse a step whose result
is negative instead of promising that it is not.

The same column sums give the balance of the step: summed over the grid, the new concentrations
weighted by `1 + Δt λ` are the old ones plus `Δt` times the sources.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-- **A matrix that keeps signs.** If the entries of `B` off the diagonal are not positive and
each of its columns has a positive sum, then `B c ≥ 0` gives `c ≥ 0`. -/
theorem nonneg_of_mulVec_nonneg {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} {c : ι → ℝ}
    (off_diagonal : ∀ i j, i ≠ j → B i j ≤ 0) (column_sum : ∀ j, 0 < ∑ i, B i j)
    (image_nonneg : ∀ i, 0 ≤ (B *ᵥ c) i) : ∀ i, 0 ≤ c i := by
  classical
  by_contra some_negative
  push Not at some_negative
  obtain ⟨i₀, negative₀⟩ := some_negative
  set N : Finset ι := Finset.univ.filter fun i => c i < 0 with N_def
  have mem_N : ∀ i, i ∈ N ↔ c i < 0 := by simp [N_def]
  -- the rows of `N`, summed
  have rows_nonneg : 0 ≤ ∑ i ∈ N, (B *ᵥ c) i := Finset.sum_nonneg fun i _ => image_nonneg i
  have by_column : ∑ i ∈ N, (B *ᵥ c) i = ∑ j, (∑ i ∈ N, B i j) * c j := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  -- a column outside `N` contributes nothing positive
  have column_le : ∀ j, (∑ i ∈ N, B i j) * c j ≤ 0 := by
    intro j
    by_cases j_in_N : j ∈ N
    · have whole := column_sum j
      have split : ∑ i, B i j = ∑ i ∈ N, B i j + ∑ i ∈ Finset.univ.filter (fun i => ¬ c i < 0),
          B i j := by
        rw [N_def, Finset.sum_filter_add_sum_filter_not]
      have outside_le : ∑ i ∈ Finset.univ.filter (fun i => ¬ c i < 0), B i j ≤ 0 := by
        apply Finset.sum_nonpos
        intro i i_outside
        have i_not_negative : ¬ c i < 0 := (Finset.mem_filter.mp i_outside).2
        have i_ne_j : i ≠ j := fun same => i_not_negative (same ▸ (mem_N j).mp j_in_N)
        exact off_diagonal i j i_ne_j
      have inside_pos : 0 < ∑ i ∈ N, B i j := by linarith
      exact (mul_neg_of_pos_of_neg inside_pos ((mem_N j).mp j_in_N)).le
    · have c_nonneg : 0 ≤ c j := not_lt.mp fun negative => j_in_N ((mem_N j).mpr negative)
      have inside_le : ∑ i ∈ N, B i j ≤ 0 := by
        apply Finset.sum_nonpos
        intro i i_in_N
        have i_ne_j : i ≠ j := fun same => j_in_N (same ▸ i_in_N)
        exact off_diagonal i j i_ne_j
      exact mul_nonpos_of_nonpos_of_nonneg inside_le c_nonneg
  -- the column of a negative site contributes something negative
  have column_lt : (∑ i ∈ N, B i i₀) * c i₀ < 0 := by
    have whole := column_sum i₀
    have split : ∑ i, B i i₀ = ∑ i ∈ N, B i i₀ + ∑ i ∈ Finset.univ.filter (fun i => ¬ c i < 0),
        B i i₀ := by
      rw [N_def, Finset.sum_filter_add_sum_filter_not]
    have outside_le : ∑ i ∈ Finset.univ.filter (fun i => ¬ c i < 0), B i i₀ ≤ 0 := by
      apply Finset.sum_nonpos
      intro i i_outside
      have i_not_negative : ¬ c i < 0 := (Finset.mem_filter.mp i_outside).2
      have i_ne : i ≠ i₀ := fun same => i_not_negative (same ▸ negative₀)
      exact off_diagonal i i₀ i_ne
    have inside_pos : 0 < ∑ i ∈ N, B i i₀ := by linarith
    exact mul_neg_of_pos_of_neg inside_pos negative₀
  have total_neg : ∑ j, (∑ i ∈ N, B i j) * c j < 0 := by
    have compared : ∑ j, (∑ i ∈ N, B i j) * c j < ∑ _j : ι, (0 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => column_le j) ⟨i₀, Finset.mem_univ i₀, column_lt⟩
    simpa using compared
  linarith

namespace TransportGrid

variable {ι : Type*} [Fintype ι] (grid : TransportGrid ι)

/-- **The forward Euler step**, `c' = c + Δt · rate(c)`. -/
def forwardEuler (Δt : ℝ) (c s : ι → ℝ) : ι → ℝ :=
  fun i => c i + Δt * grid.rate c s i

/-- **The step matrix** of backward Euler, `B = 1 - Δt · L`, where `L` is the matrix of the
rate: `B_ii = 1 + Δt (loss_i - gain_ii)` and `B_ij = -Δt · gain_ij`. -/
def stepMatrix [DecidableEq ι] (Δt : ℝ) : Matrix ι ι ℝ :=
  fun i j => (if i = j then 1 + Δt * grid.loss i else 0) - Δt * grid.gain i j

/-- **A backward Euler step.** New concentrations `c'` with `c' - Δt · rate(c') = c + Δt · s`,
the transport and the loss taken from the new concentrations and the source from the step. -/
def IsBackwardEuler (Δt : ℝ) (c s c' : ι → ℝ) : Prop :=
  ∀ i, c' i - Δt * grid.rate c' 0 i = c i + Δt * s i

variable {grid} {Δt : ℝ} {c s c' : ι → ℝ}

/-- **Forward Euler keeps a concentration from going negative** as long as no site loses more
than it holds in one step, `Δt · loss_i ≤ 1`. -/
theorem forwardEuler_nonneg (Δt_nonneg : 0 ≤ Δt) (stable : ∀ i, Δt * grid.loss i ≤ 1)
    (c_nonneg : ∀ i, 0 ≤ c i) (s_nonneg : ∀ i, 0 ≤ s i) (i : ι) :
    0 ≤ grid.forwardEuler Δt c s i := by
  have received : 0 ≤ ∑ j, grid.gain i j * c j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (grid.gain_nonneg i j) (c_nonneg j)
  have kept : 0 ≤ (1 - Δt * grid.loss i) * c i :=
    mul_nonneg (by linarith [stable i]) (c_nonneg i)
  have fed : 0 ≤ Δt * s i := mul_nonneg Δt_nonneg (s_nonneg i)
  have received_scaled : 0 ≤ Δt * ∑ j, grid.gain i j * c j := mul_nonneg Δt_nonneg received
  unfold forwardEuler
  rw [grid.rate_eq]
  nlinarith

/-- The step matrix applied to a field is the field less `Δt` times its rate without source. -/
theorem stepMatrix_mulVec [DecidableEq ι] (i : ι) :
    (grid.stepMatrix Δt *ᵥ c) i = c i - Δt * grid.rate c 0 i := by
  rw [grid.rate_eq]
  simp only [stepMatrix, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, add_zero, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- The entries of the step matrix off the diagonal are not positive. -/
theorem stepMatrix_off_diagonal [DecidableEq ι] (Δt_nonneg : 0 ≤ Δt) (i j : ι) (i_ne_j : i ≠ j) :
    grid.stepMatrix Δt i j ≤ 0 := by
  have gained := mul_nonneg Δt_nonneg (grid.gain_nonneg i j)
  simp only [stepMatrix, i_ne_j, ↓reduceIte]
  linarith

/-- **Each column of the step matrix sums to `1 + Δt λ_j`**, because transport is
conservative. -/
theorem sum_stepMatrix [DecidableEq ι] (j : ι) :
    ∑ i, grid.stepMatrix Δt i j = 1 + Δt * grid.lam j := by
  simp only [stepMatrix, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum, grid.sum_gain]
  ring

/-- **Backward Euler keeps a concentration from going negative**, at any step length and any
loss rate. -/
theorem IsBackwardEuler.nonneg (step : grid.IsBackwardEuler Δt c s c') (Δt_nonneg : 0 ≤ Δt)
    (c_nonneg : ∀ i, 0 ≤ c i) (s_nonneg : ∀ i, 0 ≤ s i) : ∀ i, 0 ≤ c' i := by
  classical
  apply nonneg_of_mulVec_nonneg (B := grid.stepMatrix Δt)
    (fun i j i_ne_j => stepMatrix_off_diagonal Δt_nonneg i j i_ne_j)
  · intro j
    rw [sum_stepMatrix]
    have lost := mul_nonneg Δt_nonneg (grid.lam_nonneg j)
    linarith
  · intro i
    rw [stepMatrix_mulVec, step i]
    exact add_nonneg (c_nonneg i) (mul_nonneg Δt_nonneg (s_nonneg i))

/-- **The balance of a backward Euler step.** Summed over the grid, the new concentrations
weighted by `1 + Δt λ` are the old ones plus `Δt` times the sources. -/
theorem IsBackwardEuler.sum_eq (step : grid.IsBackwardEuler Δt c s c') :
    ∑ i, (1 + Δt * grid.lam i) * c' i = ∑ i, (c i + Δt * s i) := by
  have summed : ∑ i, (c' i - Δt * grid.rate c' 0 i) = ∑ i, (c i + Δt * s i) :=
    Finset.sum_congr rfl fun i _ => step i
  rw [← summed, Finset.sum_sub_distrib, ← Finset.mul_sum, grid.sum_rate]
  simp only [Pi.zero_apply, zero_sub, Finset.sum_neg_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib, mul_neg, sub_neg_eq_add]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A theta step.** New concentrations with the share `θ` of the transport and the loss taken
from the new field and the rest from the old: `θ = 1` is backward Euler and `θ = 1/2` is
Crank-Nicolson. -/
def IsThetaStep (θ Δt : ℝ) (c s c' : ι → ℝ) : Prop :=
  ∀ i, c' i - θ * Δt * grid.rate c' 0 i = c i + (1 - θ) * Δt * grid.rate c 0 i + Δt * s i

/-- **The balance of a theta step.** Summed over the grid, the new and old concentrations differ
by the sources and by the loss of each, in the shares `θ` and `1 - θ`. A Crank-Nicolson step
conserves the solute as a backward Euler step does, though it does not promise a concentration
that is not negative. -/
theorem IsThetaStep.sum_eq {θ : ℝ} (step : grid.IsThetaStep θ Δt c s c') :
    ∑ i, (1 + θ * Δt * grid.lam i) * c' i =
      ∑ i, ((1 - (1 - θ) * Δt * grid.lam i) * c i + Δt * s i) := by
  have summed : ∑ i, (c' i - θ * Δt * grid.rate c' 0 i) =
      ∑ i, (c i + (1 - θ) * Δt * grid.rate c 0 i + Δt * s i) :=
    Finset.sum_congr rfl fun i _ => step i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    grid.sum_rate] at summed
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_sub, mul_neg, sub_neg_eq_add] at summed
  have new_side : ∑ i, (1 + θ * Δt * grid.lam i) * c' i =
      ∑ i, c' i + θ * Δt * ∑ i, grid.lam i * c' i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have old_side : ∑ i, ((1 - (1 - θ) * Δt * grid.lam i) * c i + Δt * s i) =
      ∑ i, c i - (1 - θ) * Δt * ∑ i, grid.lam i * c i + Δt * ∑ i, s i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [new_side, old_side]
  linarith

end TransportGrid

end MicroSimulator

module

public import MicroSimulator.Transport.Scheme.Jacobi /- existsUnique_isBackwardEuler -/
public import MicroSimulator.Transport.Scheme.Laid /- IsLaid.rate_eq -/

/-!
# What the levels at the ports do to a run

A run may give its ports levels that are a little off, because it takes them from a flow that is a
little off, or at a time that is. What a port feeds the site beside it is in proportion to its level
over the square of the spacing, so on a fine grid a small change of a level feeds a large amount.
The site gives nearly all of it back through the same side. A step with levels of at most `M` keeps
concentrations below `M`, but for what the flow gathers, `IsLaid.abs_le_of_levels`. So two runs that
are fed the same, but for the levels, stay as near as the levels do, `IsLaid.exists_releveled`.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.IsLaid

variable {ι σ : Type*} [Fintype ι] {grid : TransportGrid ι}
  {behind : ι → Direction → Behind ι σ} {D w : ι → Direction → ℝ} {h : Fin 3 → ℝ} {lam : ι → ℝ}

/-- **Levels of at most `M` keep a step below `M`**, but for what the flow gathers in it. -/
theorem abs_le_of_levels (laid : IsLaid grid behind D h w lam) (lam_nonneg : ∀ i, 0 ≤ lam i)
    (conserves : ∀ i, -1 ≤ ∑ d, w i d / h d.1) {Δt M : ℝ} (Δt_nonneg : 0 ≤ Δt) (Δt_lt : Δt < 1)
    {ℓ : σ → ℝ} (ℓ_le : ∀ p, |ℓ p| ≤ M) {c c' : ι → ℝ} (c_le : ∀ i, |c i| ≤ M)
    (step : grid.IsBackwardEuler Δt c (fun i => ∑ d, sideFeed (D i) h (w i) ℓ (behind i) d) c')
    (i : ι) : |c' i| ≤ M / (1 - Δt) := by
  have M_nonneg : 0 ≤ M := (abs_nonneg _).trans (c_le i)
  have rest_pos : 0 < 1 - Δt := by linarith
  have M'_nonneg : 0 ≤ M / (1 - Δt) := by positivity
  have M_le : M ≤ M / (1 - Δt) := le_div_self M_nonneg rest_pos (by linarith)
  -- a constant stays above what is given in either sign
  have above (s : ℝ) (sign : |s| = 1) : ∀ i, 0 ≤ M / (1 - Δt) - s * c' i := by
    let feed (ℓ : σ → ℝ) (i : ι) : ℝ := ∑ d, sideFeed (D i) h (w i) ℓ (behind i) d
    have linear (i : ι) : grid.rate (fun i => M / (1 - Δt) - s * c' i) 0 i =
        grid.rate (fun _ => M / (1 - Δt)) 0 i - s * grid.rate c' 0 i := by
      simp only [TransportGrid.rate_eq, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib,
        mul_left_comm _ s, ← Finset.mul_sum]
      ring
    have split (c s : ι → ℝ) (i : ι) : grid.rate c s i = grid.rate c 0 i + s i := by
      simp [TransportGrid.rate]
    have flat (i : ι) : grid.rate (fun _ => M / (1 - Δt)) 0 i =
        -(M / (1 - Δt)) * (∑ d, w i d / h d.1) - lam i * (M / (1 - Δt)) -
          feed (fun _ => M / (1 - Δt)) i := by
      have whole := laid.rate_eq (fun _ => M / (1 - Δt)) 0 (fun _ => M / (1 - Δt)) i
      have same (d : Direction) : (behind i d).value (fun _ => M / (1 - Δt))
          (fun _ => M / (1 - Δt)) (M / (1 - Δt)) = M / (1 - Δt) := by
        cases behind i d <;> rfl
      have through (d : Direction) : sideRate (D i d) (h d.1) (w i d) (M / (1 - Δt))
          (M / (1 - Δt)) = -(M / (1 - Δt)) * (w i d / h d.1) := by
        have parts := max_zero_sub_max_neg_zero_eq_self (w i d)
        unfold sideRate
        linear_combination (-(M / (1 - Δt)) / h d.1) * parts
      rw [split] at whole
      simp only [same, through, ← Finset.mul_sum, Pi.zero_apply, zero_add, add_zero] at whole
      linarith
    have fed (i : ι) : 0 ≤ feed (fun _ => M / (1 - Δt)) i - s * feed ℓ i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun d _ => ?_
      have pos := laid.h_pos d.1
      have diffuses := laid.D_nonneg i d
      unfold sideFeed
      cases behind i d with
      | port p =>
        have le : s * ℓ p ≤ M / (1 - Δt) := (le_abs_self _).trans
          (by rw [abs_mul, sign, one_mul]; exact (ℓ_le p).trans M_le)
        have : 0 ≤ D i d / h d.1 ^ 2 + max (-w i d) 0 / h d.1 := by positivity
        have := mul_le_mul_of_nonneg_left le this
        dsimp only
        linarith
      | site j => simp
      | wall => simp
    refine TransportGrid.IsBackwardEuler.nonneg (grid := grid) (Δt := Δt)
      (c := fun i => M - s * c i) (s := fun i => M / (1 - Δt) * (1 + ∑ d, w i d / h d.1) +
        lam i * (M / (1 - Δt)) + (feed (fun _ => M / (1 - Δt)) i - s * feed ℓ i))
      (fun i => ?_) Δt_nonneg (fun i => ?_) fun i => ?_
    · have solved := step i
      rw [linear i, flat i]
      have whole : M / (1 - Δt) * (1 - Δt) = M := div_mul_cancel₀ _ rest_pos.ne'
      change c' i - Δt * grid.rate c' 0 i = c i + Δt * feed ℓ i at solved
      linear_combination -s * solved + whole
    · have : s * c i ≤ M := (le_abs_self _).trans (by rw [abs_mul, sign, one_mul]; exact c_le i)
      linarith
    · have := mul_nonneg M'_nonneg (by linarith [conserves i] : 0 ≤ 1 + ∑ d, w i d / h d.1)
      have := mul_nonneg (lam_nonneg i) M'_nonneg
      linarith [fed i]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [above (-1) (by simp) i]
  · linarith [above 1 (by simp) i]

/-- One step adds little where the steps are short. -/
private theorem div_one_sub_le {M Δt a : ℝ} (M_nonneg : 0 ≤ M) (Δt_nonneg : 0 ≤ Δt)
    (Δt_le : Δt ≤ 1 / 2) : M * Real.exp a / (1 - Δt) ≤ M * Real.exp (a + 2 * Δt) := by
  have grows : 1 ≤ Real.exp (2 * Δt) * (1 - Δt) := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * Δt))
      (by linarith : 0 ≤ 1 - Δt)
    nlinarith
  rw [div_le_iff₀ (by linarith), Real.exp_add, ← mul_assoc, mul_assoc (M * _)]
  exact le_mul_of_one_le_right (by positivity) grows

/-- **Two runs that differ in the levels at their ports stay as near as these.** Where a run takes
steps with the sources `f` and the levels `ℓ n`, there is one from the same start with the levels
`ℓ' n`. The two differ by at most `δ n e²ᵀ` before the step `n`, where the levels differ by at most
`δ n` in it and by no more in any before. -/
theorem exists_releveled {N : ℕ} {Δt T : ℝ} (Δt_nonneg : 0 ≤ Δt) (Δt_le : Δt ≤ 1 / 2)
    (ends : N * Δt ≤ T) {grid : ℕ → TransportGrid ι} {D w : ℕ → ι → Direction → ℝ}
    {lam : ℕ → ι → ℝ} (laid : ∀ n < N, IsLaid (grid n) behind (D n) h (w n) (lam n))
    (lam_nonneg : ∀ n < N, ∀ i, 0 ≤ lam n i) (conserves : ∀ n < N, ∀ i, -1 ≤ ∑ d, w n i d / h d.1)
    {ℓ ℓ' : ℕ → σ → ℝ} {δ : ℕ → ℝ} (near : ∀ n < N, ∀ p, |ℓ' n p - ℓ n p| ≤ δ n)
    (monotone : Monotone δ) (δ_nonneg : 0 ≤ δ 0)
    {f c : ℕ → ι → ℝ} (steps : ∀ n < N, (grid n).IsBackwardEuler Δt (c n)
      (fun i => f n i + ∑ d, sideFeed (D n i) h (w n i) (ℓ n) (behind i) d) (c (n + 1))) :
    ∃ c' : ℕ → ι → ℝ, c' 0 = c 0 ∧
      (∀ n < N, (grid n).IsBackwardEuler Δt (c' n)
        (fun i => f n i + ∑ d, sideFeed (D n i) h (w n i) (ℓ' n) (behind i) d) (c' (n + 1))) ∧
      ∀ n ≤ N, ∀ i, |c' n i - c n i| ≤ δ n * Real.exp (2 * T) := by
  choose next next_step using fun (n : ℕ) (y : ι → ℝ) =>
    ((grid n).existsUnique_isBackwardEuler Δt_nonneg y
      (fun i => f n i + ∑ d, sideFeed (D n i) h (w n i) (ℓ' n) (behind i) d)).exists
  let c' (n : ℕ) : ι → ℝ := n.rec (c 0) next
  have stepped (n : ℕ) := next_step n (c' n)
  refine ⟨c', rfl, fun n _ => stepped n, fun n n_le i => ?_⟩
  have nonneg (n : ℕ) : 0 ≤ δ n := δ_nonneg.trans (monotone (Nat.zero_le n))
  have each : ∀ n ≤ N, ∀ i, |c' n i - c n i| ≤ δ n * Real.exp (2 * (n * Δt)) := by
    intro n
    induction n with
    | zero =>
      intro _ i
      simpa [c'] using δ_nonneg
    | succ n before =>
      intro n_lt i
      have step : (grid n).IsBackwardEuler Δt (fun i => c' n i - c n i)
          (fun i => ∑ d, sideFeed (D n i) h (w n i) (fun p => ℓ' n p - ℓ n p) (behind i) d)
          fun i => c' (n + 1) i - c (n + 1) i := by
        intro i
        have linear : (grid n).rate (fun i => c' (n + 1) i - c (n + 1) i) 0 i =
            (grid n).rate (c' (n + 1)) 0 i - (grid n).rate (c (n + 1)) 0 i := by
          simp only [TransportGrid.rate_eq, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
          ring
        have feeds : ∑ d, sideFeed (D n i) h (w n i) (fun p => ℓ' n p - ℓ n p) (behind i) d =
            ∑ d, sideFeed (D n i) h (w n i) (ℓ' n) (behind i) d -
              ∑ d, sideFeed (D n i) h (w n i) (ℓ n) (behind i) d := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          unfold sideFeed
          cases behind i d <;> simp [mul_sub]
        beta_reduce
        rw [linear, feeds]
        have one := stepped n i
        have two := steps n n_lt i
        change c' (n + 1) i - Δt * (grid n).rate (c' (n + 1)) 0 i = _ at one
        dsimp only at one two
        linear_combination one - two
      have grown : δ n ≤ δ n * Real.exp (2 * (n * Δt)) :=
        le_mul_of_one_le_right (nonneg n) (Real.one_le_exp (by positivity))
      refine ((laid n n_lt).abs_le_of_levels (lam_nonneg n n_lt) (conserves n n_lt) Δt_nonneg
        (by linarith) (fun p => (near n n_lt p).trans grown) (before (by omega)) step i).trans
          ((div_one_sub_le (nonneg n) Δt_nonneg Δt_le).trans ?_)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (monotone n.le_succ)
        (Real.exp_nonneg _))
      push_cast
      ring_nf
  refine (each n n_le i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (nonneg n))
  have := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr n_le) Δt_nonneg).trans ends
  linarith

end MicroSimulator.IsLaid

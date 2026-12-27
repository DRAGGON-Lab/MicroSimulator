module

public import Mathlib.Analysis.Calculus.Deriv.Add /- slopes of lines -/
public import Mathlib.Analysis.Calculus.Deriv.Mul /- slopes of multiples -/
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz /- LipschitzWith -/

/-!
# States between the ends of blocks

A state that is given at the ends `h k` of equal blocks of time goes along a line from each to the
next. As a sum over the ends it is `∑ₖ hat h k t • f k`, where the weight `hat h k` of an end falls
from one there to zero at the ends beside it. Within a block only two weights count,
`sum_hat_smul`, and the state changes at the rate `(f (k + 1) - f k) / h`,
`sum_deriv_hat_smul`.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace MicroSimulator

/-- **The weight of the end `h k`** at the time `t`. -/
noncomputable def hat (h : ℝ) (k : ℕ) (t : ℝ) : ℝ := max 0 (1 - |t / h - k|)

variable {h t : ℝ} {k N : ℕ}

/-- A weight changes at a bounded rate. -/
theorem lipschitzWith_hat (h : ℝ) (k : ℕ) : LipschitzWith |h⁻¹|.toNNReal (hat h k) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq, Real.dist_eq]
  have bent : |max 0 (1 - |s / h - k|) - max 0 (1 - |t / h - k|)| ≤
      |(1 - |s / h - k|) - (1 - |t / h - k|)| := by
    simpa only [max_comm (0 : ℝ)] using
      abs_max_sub_max_le_abs (1 - |s / h - k|) (1 - |t / h - k|) 0
  refine bent.trans ?_
  have turned := abs_abs_sub_abs_le_abs_sub (t / h - k) (s / h - k)
  have same : t / h - k - (s / h - k) = h⁻¹ * (t - s) := by ring
  rw [same, abs_mul, abs_sub_comm t s] at turned
  convert turned using 2
  ring

/-- Within its block the weight of the first end falls. -/
theorem hat_first (h_pos : 0 < h) (t_mem : t ∈ Icc (h * k) (h * (k + 1))) :
    hat h k t = 1 - (t / h - k) := by
  have low : (k : ℝ) ≤ t / h := (le_div_iff₀ h_pos).mpr (by linarith [t_mem.1])
  have high : t / h ≤ k + 1 := (div_le_iff₀ h_pos).mpr (by linarith [t_mem.2])
  rw [hat, abs_of_nonneg (by linarith), max_eq_right (by linarith)]

/-- That of the next end rises. -/
theorem hat_next (h_pos : 0 < h) (t_mem : t ∈ Icc (h * k) (h * (k + 1))) :
    hat h (k + 1) t = t / h - k := by
  have low : (k : ℝ) ≤ t / h := (le_div_iff₀ h_pos).mpr (by linarith [t_mem.1])
  have high : t / h ≤ k + 1 := (div_le_iff₀ h_pos).mpr (by linarith [t_mem.2])
  rw [hat, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

/-- No other end counts. -/
theorem hat_other (h_pos : 0 < h) (t_mem : t ∈ Icc (h * k) (h * (k + 1))) {j : ℕ} (first : j ≠ k)
    (next : j ≠ k + 1) : hat h j t = 0 := by
  have low : (k : ℝ) ≤ t / h := (le_div_iff₀ h_pos).mpr (by linarith [t_mem.1])
  have high : t / h ≤ k + 1 := (div_le_iff₀ h_pos).mpr (by linarith [t_mem.2])
  refine max_eq_left (sub_nonpos.mpr ?_)
  rcases (by omega : j + 1 ≤ k ∨ k + 2 ≤ j) with before | after
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast before
    exact le_abs.mpr (.inl (by linarith))
  · have : (k : ℝ) + 2 ≤ j := by exact_mod_cast after
    exact le_abs.mpr (.inr (by linarith))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sum over the ends that has two terms. -/
private theorem sum_two {a : ℕ → ℝ} (f : ℕ → E) (k_lt : k < N)
    (other : ∀ j, j ≠ k → j ≠ k + 1 → a j = 0) :
    ∑ j : Fin (N + 1), a j • f j = a k • f k + a (k + 1) • f (k + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => a j • f j) (N + 1)]
  have two : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
    intro j j_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at j_mem
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset two fun j _ outside => ?_, Finset.sum_pair (by omega)]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at outside
  rw [other j outside.1 outside.2, zero_smul]

/-- **Within a block the state is between those at its ends.** -/
theorem sum_hat_smul (h_pos : 0 < h) (k_lt : k < N) (t_mem : t ∈ Icc (h * k) (h * (k + 1)))
    (f : ℕ → E) : ∑ j : Fin (N + 1), hat h j t • f j =
      (1 - (t / h - k)) • f k + (t / h - k) • f (k + 1) := by
  rw [sum_two (a := fun j => hat h j t) f k_lt fun j => hat_other h_pos t_mem,
    hat_first h_pos t_mem, hat_next h_pos t_mem]

/-- **Within a block the state changes at one rate.** -/
theorem sum_deriv_hat_smul (h_pos : 0 < h) (k_lt : k < N) (t_mem : t ∈ Ioo (h * k) (h * (k + 1)))
    (f : ℕ → E) : ∑ j : Fin (N + 1), deriv (hat h j) t • f j = h⁻¹ • (f (k + 1) - f k) := by
  have near : ∀ᶠ s in 𝓝 t, s ∈ Icc (h * k) (h * (k + 1)) :=
    mem_of_superset (isOpen_Ioo.mem_nhds t_mem) Ioo_subset_Icc_self
  have line : HasDerivAt (fun s : ℝ => s / h - k) h⁻¹ t := by
    simpa using ((hasDerivAt_id t).div_const h).sub_const (k : ℝ)
  have first : deriv (hat h k) t = -h⁻¹ := by
    have same : hat h k =ᶠ[𝓝 t] fun s => 1 - (s / h - k) := near.mono fun s => hat_first h_pos
    rw [same.deriv_eq]
    exact (line.const_sub 1).deriv
  have next : deriv (hat h (k + 1)) t = h⁻¹ := by
    have same : hat h (k + 1) =ᶠ[𝓝 t] fun s => s / h - k := near.mono fun s => hat_next h_pos
    rw [same.deriv_eq]
    exact line.deriv
  rw [sum_two (a := fun j => deriv (hat h j) t) f k_lt fun j not_first not_next => ?_, first, next]
  · module
  · have same : hat h j =ᶠ[𝓝 t] fun _ => 0 :=
      near.mono fun s s_mem => hat_other h_pos s_mem not_first not_next
    rw [same.deriv_eq, deriv_const]

end MicroSimulator

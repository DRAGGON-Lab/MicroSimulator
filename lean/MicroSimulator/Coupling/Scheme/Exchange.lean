module

public import Mathlib.Algebra.BigOperators.Ring.Finset /- Finset.mul_sum -/
public import Mathlib.Algebra.Order.BigOperators.Group.Finset /- Finset.sum_nonneg -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as an ordered field -/

/-!
# Reading and spreading

A cell exchanges with the grid through *weights*: `w_ki` is the share of site `i` in the exchange
of cell `k`. A cell *reads* a field `c` of the grid as the weighted sum

  `read(c)_k = Σ_i w_ki c_i`,

and the cells *spread* amounts `a` over the grid as

  `spread(a)_i = Σ_k w_ki a_k`.

The same weights serve both, so the two operations are transposes of each other:

  `Σ_k a_k read(c)_k = Σ_i spread(a)_i c_i`.

This is what makes an exchange conserve. Where the weights of each cell sum to one, everything a
cell deposits lands on the grid, `Σ_i spread(a)_i = Σ_k a_k`, and a cell in a uniform field
reads that field's value. Beside a wall the engine drops the weights of solid sites and divides
the rest by their sum, which keeps the sum at one.

The engine exchanges solutes this way with trilinear weights, in `signal_grid_stencil`, in
`cpp/core/signals.cpp`, and in `sample_signal` and `cell_scatter_weight`, in
`cpp/cuda/kernels/coupled_rates.cu` and `cpp/metal/kernels/coupled_rates.metal`.

It exchanges momentum and biomass with the tent weights of `Deposition`: the engine computes
them in `axis_weight`, in `cpp/cpu/cpu_deposition.cpp`, `cpp/cuda/cuda_cell_kernels.cu`, and
`cpp/metal/kernels/deposition.metal`.
-/

@[expose] public section

namespace MicroSimulator

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (w : κ → ι → ℝ)

/-- **Reading.** What each cell reads of a field `c` of the grid, `Σ_i w_ki c_i`. -/
def read (c : ι → ℝ) (k : κ) : ℝ :=
  ∑ i, w k i * c i

/-- **Spreading.** What each site receives of the cells' amounts `a`, `Σ_k w_ki a_k`. -/
def spread (a : κ → ℝ) (i : ι) : ℝ :=
  ∑ k, w k i * a k

variable {w} {a : κ → ℝ} {c : ι → ℝ}

/-- **Reading and spreading are transposes**, `Σ_k a_k read(c)_k = Σ_i spread(a)_i c_i`. -/
theorem sum_mul_read : ∑ k, a k * read w c k = ∑ i, spread w a i * c i := by
  simp only [read, spread, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Spreading conserves.** Where the weights of each cell sum to one, the grid receives what
the cells deposit. -/
theorem sum_spread (normalized : ∀ k, ∑ i, w k i = 1) : ∑ i, spread w a i = ∑ k, a k := by
  simp only [spread]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, normalized k, one_mul]

omit [Fintype κ] in
/-- **A cell in a uniform field reads its value.** -/
theorem read_const (normalized : ∀ k, ∑ i, w k i = 1) (value : ℝ) (k : κ) :
    read w (fun _ => value) k = value := by
  simp only [read]
  rw [← Finset.sum_mul, normalized k, one_mul]

omit [Fintype κ] in
/-- A cell reads nothing negative from a field that is nowhere negative. -/
theorem read_nonneg (w_nonneg : ∀ k i, 0 ≤ w k i) (c_nonneg : ∀ i, 0 ≤ c i) (k : κ) :
    0 ≤ read w c k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w_nonneg k i) (c_nonneg i)

end MicroSimulator

module

public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/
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

This is what makes a release conserve. Where the weights of each cell sum to one, everything a
cell deposits lands on the grid, `Σ_i spread(a)_i = Σ_k a_k`, and a cell in a uniform field
reads that field's value. Beside a wall, where the weights of solid sites are dropped, dividing the
rest by their sum keeps the sum at one.

What cells *take* is spread by what the sites hold as well. Cell `k` takes the amount `a_k` from
the sites in the shares `w_ki c_i / read(c)_k`, so site `i` gives

  `take(a, c)_i = Σ_k a_k w_ki c_i / read(c)_k = c_i Σ_k a_k w_ki / read(c)_k`.

The shares of a cell sum to one, because its reading is the sum of `w_ki c_i`, so the grid loses
what the cells take. A site that holds nothing gives nothing, and a site keeps a concentration that
is not negative as long as the cells ask for no more than the fraction
`Σ_k a_k w_ki / read(c)_k ≤ 1` of what it holds. Spreading by weight alone would take from an empty
site near a full one.

Cells exchange solutes, momentum and biomass with the tent weights of `Deposition`.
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

variable (w) in
/-- **Taking.** What each site gives of the cells' demands `a`, in proportion to each cell's weight
there and to what the site holds, `Σ_k a_k w_ki c_i / read(c)_k`. -/
noncomputable def take (a : κ → ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  ∑ k, a k * (w k i * c i / read w c k)

/-- **Taking conserves.** Where every cell reads something, the grid loses what the cells take. -/
theorem sum_take (reads : ∀ k, read w c k ≠ 0) : ∑ i, take w a c i = ∑ k, a k := by
  simp only [take]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, ← read, div_self (reads k), mul_one]

/-- **A site gives a fraction of what it holds.** -/
theorem take_eq (i : ι) :
    take w a c i = c i * ∑ k, a k * w k i / read w c k := by
  simp only [take, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **An empty site gives nothing.** -/
theorem take_eq_zero {i : ι} (empty : c i = 0) : take w a c i = 0 := by
  rw [take_eq, empty, zero_mul]

/-- **A taking that is affordable leaves nothing negative.** -/
theorem sub_take_nonneg {i : ι} (c_nonneg : 0 ≤ c i)
    (affordable : ∑ k, a k * w k i / read w c k ≤ 1) : 0 ≤ c i - take w a c i := by
  rw [take_eq]
  nlinarith

end MicroSimulator

module

public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_range_sub -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_id -/

/-!
# The tent kernel

A cell spreads what it deposits on the grid, and reads the grid back, through a kernel of fixed
physical radius `R`. Along each axis the kernel is a *tent*: the density

  `max(0, 1 - |t|)`

in the coordinate `t = (x - center) / R`, which falls in a straight line from one at the cell's
center to zero at the radius. In three dimensions the kernel is the product of the three.

The weight of a voxel is the integral of the tent over the voxel, and the kernel evaluates it
exactly, from the tent's cumulative integral

  `tentCdf(x) = ∫_{-1}^{x} max(0, 1 - |t|) dt`,

which is `(x + 1)² / 2` on `[-1, 0]`, `1 - (1 - x)² / 2` on `[0, 1]`, zero below and one above.
The weight of a voxel with edges `lower ≤ upper` is `tentCdf(upper) - tentCdf(lower)`.

Because each weight is a difference of the cumulative integral at two edges, the weights of a
row of voxels telescope: they sum to the cumulative integral at the last edge less that at the
first, and to one as soon as the row covers the tent. So a cell whose tent lies
within the grid has weights that are already normalized, whatever the grid spacing. The engine
clips the row at the edge of the grid and drops the weights of solid voxels, and always divides
by what is left, a number that is at most one.

The engine computes the weights in `tent_cdf` and `axis_weight`, in `cpp/cpu/cpu_deposition.cpp`,
`cpp/cuda/cuda_cell_kernels.cu`, and `cpp/metal/kernels/deposition.metal`.
-/

@[expose] public section

namespace MicroSimulator

/-- **The cumulative integral of the tent**: zero up to `-1`, `(x + 1)² / 2` up to zero,
`1 - (1 - x)² / 2` up to one, and one beyond. -/
noncomputable def tentCdf (edge : ℝ) : ℝ :=
  if edge ≤ -1 then 0
  else if edge < 0 then 1 / 2 * (edge + 1) * (edge + 1)
  else if edge < 1 then 1 - 1 / 2 * (1 - edge) * (1 - edge)
  else 1

/-- **The weight of a voxel along one axis**: the tent's integral between the voxel's edges. -/
noncomputable def axisWeight (lower upper : ℝ) : ℝ :=
  tentCdf upper - tentCdf lower

variable {x y lower upper : ℝ}

/-- The cumulative integral is not negative. -/
theorem tentCdf_nonneg : 0 ≤ tentCdf x := by
  unfold tentCdf
  split_ifs <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (1 - x)]

/-- The cumulative integral is at most one. -/
theorem tentCdf_le_one : tentCdf x ≤ 1 := by
  unfold tentCdf
  split_ifs <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (1 - x)]

/-- Below the tent there is nothing. -/
theorem tentCdf_of_le (below : x ≤ -1) : tentCdf x = 0 := by
  simp [tentCdf, below]

/-- Above the tent there is all of it. -/
theorem tentCdf_of_ge (above : 1 ≤ x) : tentCdf x = 1 := by
  unfold tentCdf
  have not_below : ¬ x ≤ -1 := by linarith
  have not_negative : ¬ x < 0 := by linarith
  have not_inside : ¬ x < 1 := by linarith
  simp only [not_below, not_negative, not_inside, ↓reduceIte]

/-- **The cumulative integral never decreases.** -/
theorem tentCdf_mono : Monotone tentCdf := by
  intro x y x_le_y
  unfold tentCdf
  split_ifs <;>
    nlinarith [sq_nonneg (x + 1), sq_nonneg (1 - x), sq_nonneg (y + 1), sq_nonneg (1 - y)]

/-- **A weight is not negative.** -/
theorem axisWeight_nonneg (ordered : lower ≤ upper) : 0 ≤ axisWeight lower upper :=
  sub_nonneg.mpr (tentCdf_mono ordered)

/-- **The weights of a row telescope.** For voxels with common edges `e 0, e 1, …, e N`, the
weights sum to the cumulative integral at the last edge less that at the first. -/
theorem sum_axisWeight (e : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, axisWeight (e k) (e (k + 1)) = tentCdf (e N) - tentCdf (e 0) := by
  unfold axisWeight
  exact Finset.sum_range_sub (fun k => tentCdf (e k)) N

/-- **A row that covers the tent has weights that sum to one**, whatever its spacing. -/
theorem sum_axisWeight_of_covers (e : ℕ → ℝ) (N : ℕ) (starts_below : e 0 ≤ -1)
    (ends_above : 1 ≤ e N) :
    ∑ k ∈ Finset.range N, axisWeight (e k) (e (k + 1)) = 1 := by
  rw [sum_axisWeight, tentCdf_of_le starts_below, tentCdf_of_ge ends_above, sub_zero]

/-- **On the rising side the cumulative integral is the integral of the tent.** -/
theorem tentCdf_eq_integral_of_nonpos (above : -1 ≤ x) (nonpos : x ≤ 0) :
    tentCdf x = ∫ t in (-1 : ℝ)..x, max 0 (1 - |t|) := by
  have rising : ∫ t in (-1 : ℝ)..x, max 0 (1 - |t|) = ∫ t in (-1 : ℝ)..x, (1 + t) := by
    apply intervalIntegral.integral_congr
    intro t t_between
    rw [Set.uIcc_of_le above] at t_between
    have t_nonpos : t ≤ 0 := t_between.2.trans nonpos
    have t_above : -1 ≤ t := t_between.1
    simp only [abs_of_nonpos t_nonpos, sub_neg_eq_add]
    exact max_eq_right (by linarith)
  have value : ∫ t in (-1 : ℝ)..x, (1 + t) = 1 / 2 * (x + 1) * (x + 1) := by
    rw [intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) (g := fun t => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [rising, value]
  unfold tentCdf
  rcases above.eq_or_lt with at_edge | inside
  · simp [← at_edge]
  · rcases nonpos.eq_or_lt with at_peak | negative
    · simp only [at_peak, lt_irrefl, ↓reduceIte]
      norm_num
    · have not_below : ¬ x ≤ -1 := by linarith
      simp only [not_below, negative, ↓reduceIte]

/-- The tent is continuous, so it can be integrated over any interval. -/
theorem intervalIntegrable_tent (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => max 0 (1 - |t|)) MeasureTheory.volume a b :=
  (continuous_const.max (continuous_const.sub continuous_abs)).intervalIntegrable a b

/-- **On the falling side the cumulative integral is the integral of the tent.** -/
theorem tentCdf_eq_integral_of_nonneg (nonneg : 0 ≤ x) (below : x ≤ 1) :
    tentCdf x = ∫ t in (-1 : ℝ)..x, max 0 (1 - |t|) := by
  have rising := tentCdf_eq_integral_of_nonpos (x := 0) (by norm_num) le_rfl
  have falling : ∫ t in (0 : ℝ)..x, max 0 (1 - |t|) = ∫ t in (0 : ℝ)..x, (1 - t) := by
    apply intervalIntegral.integral_congr
    intro t t_between
    rw [Set.uIcc_of_le nonneg] at t_between
    have t_below : t ≤ 1 := t_between.2.trans below
    simp only [abs_of_nonneg t_between.1]
    exact max_eq_right (by linarith)
  have value : ∫ t in (0 : ℝ)..x, (1 - t) = x - x ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun t => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have half : tentCdf 0 = 1 / 2 := by
    norm_num [tentCdf]
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_tent (-1) 0)
    (intervalIntegrable_tent 0 x), ← rising, falling, value, half]
  rcases below.eq_or_lt with at_edge | inside
  · rw [at_edge, tentCdf_of_ge le_rfl]
    norm_num
  · have not_below : ¬ x ≤ -1 := by linarith
    have not_negative : ¬ x < 0 := by linarith
    unfold tentCdf
    simp only [not_below, not_negative, inside, ↓reduceIte]
    ring

end MicroSimulator

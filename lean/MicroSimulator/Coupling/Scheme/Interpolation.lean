module

public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/
public import Mathlib.Algebra.BigOperators.Fin /- Fin.sum_univ_two -/
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset /- sums of products of bounds -/
public import Mathlib.Algebra.Order.Star.Real /- the order of ℝ -/
public import Mathlib.Tactic.Linarith /- nlinarith -/

/-!
# Sampling the grid at a point

A cell that drifts with the flow needs the fluid's velocity at its center, which lies between
the sites where the grid holds it. The drift kernel interpolates: along each axis it finds the
site below the point and the *weight* `w ∈ [0, 1]` of the site above, and the value at the point
is the sum over the eight surrounding sites of the product of the three axis weights times the
site's value.

Along one axis this is `(1 - w) v₀ + w v₁`. It lies between the two values, and it is exact for
a field that varies linearly. In three dimensions the eight weights are not negative and sum to
one, so the sampled value is an average of the eight: it never exceeds the greatest of them nor
falls below the least. A cell is therefore never carried faster than the fastest fluid near it.

The value at a site is the mean of the velocities of its two opposite faces. A point beyond the
first or last site center takes that site's value, so the sample is exact for a linear field
only between site centers.

Where the grid has obstacles the kernel keeps fewer sites: it drops the solid ones, takes the
fluid site of greatest weight, keeps the sites joined to it through faces by sites of positive
weight, and divides by the sum of the weights kept. The weights that remain are again not
negative and sum to one, so the same bounds hold. Where no fluid site has weight it returns
zero.

The engine computes this in `drift_axis` and `drift_velocity`, in
`cpp/cpu/kernels/flow_drift.hpp`, `cpp/cuda/kernels/flow_drift.cuh`, and
`cpp/metal/kernels/flow_drift.metal`.
-/

@[expose] public section

namespace MicroSimulator

variable {w v₀ v₁ m c x₀ h M : ℝ}

/-- **Interpolation along one axis**, `(1 - w) v₀ + w v₁`. -/
def lerp (w v₀ v₁ : ℝ) : ℝ :=
  (1 - w) * v₀ + w * v₁

/-- **The interpolated value lies between the two.** -/
theorem lerp_mem (w_nonneg : 0 ≤ w) (w_le_one : w ≤ 1) :
    min v₀ v₁ ≤ lerp w v₀ v₁ ∧ lerp w v₀ v₁ ≤ max v₀ v₁ := by
  have lower₀ := min_le_left v₀ v₁
  have lower₁ := min_le_right v₀ v₁
  have upper₀ := le_max_left v₀ v₁
  have upper₁ := le_max_right v₀ v₁
  have room : 0 ≤ 1 - w := by linarith
  unfold lerp
  constructor <;> nlinarith

/-- **Interpolation is exact for a linear field.** -/
theorem lerp_linear : lerp w (m * x₀ + c) (m * (x₀ + h) + c) = m * (x₀ + w * h) + c := by
  unfold lerp
  ring

/-- **The weight of one of the two sites of an axis**: `1 - w` for the lower and `w` for the
upper. -/
def cornerWeight (w : ℝ) (upper : Fin 2) : ℝ :=
  if upper = 0 then 1 - w else w

/-- A corner weight is not negative. -/
theorem cornerWeight_nonneg (w_nonneg : 0 ≤ w) (w_le_one : w ≤ 1) (upper : Fin 2) :
    0 ≤ cornerWeight w upper := by
  unfold cornerWeight
  split_ifs <;> linarith

/-- The two weights of an axis sum to one. -/
theorem sum_cornerWeight (w : ℝ) : ∑ upper, cornerWeight w upper = 1 := by
  simp [Fin.sum_univ_two, cornerWeight]

/-- **The eight weights sum to one.** -/
theorem sum_trilinear (wx wy wz : ℝ) :
    ∑ i, ∑ j, ∑ k, cornerWeight wx i * cornerWeight wy j * cornerWeight wz k = 1 := by
  simp only [← Finset.mul_sum, sum_cornerWeight, mul_one]

/-- **An average never exceeds the greatest of what it averages.** For weights that are not
negative and sum to one, `Σ w_i v_i ≤ M` when every `v_i ≤ M`. -/
theorem sum_weights_mul_le {ι : Type*} [Fintype ι] {weight value : ι → ℝ}
    (weight_nonneg : ∀ i, 0 ≤ weight i) (sum_one : ∑ i, weight i = 1)
    (bounded : ∀ i, value i ≤ M) : ∑ i, weight i * value i ≤ M := by
  have termwise : ∑ i, weight i * value i ≤ ∑ i, weight i * M :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounded i) (weight_nonneg i)
  rwa [← Finset.sum_mul, sum_one, one_mul] at termwise

/-- **An average never falls below the least of what it averages.** -/
theorem le_sum_weights_mul {ι : Type*} [Fintype ι] {weight value : ι → ℝ}
    (weight_nonneg : ∀ i, 0 ≤ weight i) (sum_one : ∑ i, weight i = 1)
    (bounded : ∀ i, M ≤ value i) : M ≤ ∑ i, weight i * value i := by
  have termwise : ∑ i, weight i * M ≤ ∑ i, weight i * value i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounded i) (weight_nonneg i)
  rwa [← Finset.sum_mul, sum_one, one_mul] at termwise

/-- **Dropping sites and dividing by what is left gives weights that sum to one.** -/
theorem sum_renormalized {ι : Type*} [Fintype ι] {weight : ι → ℝ}
    (remaining : ∑ i, weight i ≠ 0) : ∑ i, weight i / ∑ j, weight j = 1 := by
  rw [← Finset.sum_div, div_self remaining]

end MicroSimulator

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integrals of cosines -/
public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven /- cosKernel, evenKernel -/

/-!
# Diffusion between two walls

A solute that diffuses between two walls a distance `ℓ` apart, and crosses neither, spreads from a
point by the *heat kernel*. Two descriptions of it are needed at once. As a sum of the modes of the
interval,

  `K_s(x, y) = (1/ℓ) Σₙ exp(-s (nπ/ℓ)²) cos(nπx/ℓ) cos(nπy/ℓ)`, over all integers `n`,

it solves the equation of diffusion mode by mode, where `s` is the diffusivity times the time. As a
sum of Gaussians, one for each reflection of the point in the walls, it is positive. That the two
are the same is Poisson's summation formula, which Mathlib states for the functions `cosKernel` and
`evenKernel`.

`heatKernel_nonneg` proves that the kernel is not negative, and `integral_heatKernel_mul_cos` that
each mode decays at its own rate. The mode of `n = 0` does not decay, so the kernel conserves what
it spreads, `integral_heatKernel`.
-/

@[expose] public section

open MeasureTheory HurwitzZeta

namespace MicroSimulator

/-! ### The sum of cosines -/

/-- The kernel of cosines is a sum of cosines. -/
theorem hasSum_cos_cosKernel (a : ℝ) {t : ℝ} (t_pos : 0 < t) :
    HasSum (fun n : ℤ => Real.cos (2 * Real.pi * a * n) * Real.exp (-Real.pi * n ^ 2 * t))
      (cosKernel a t) := by
  have sum := Complex.hasSum_re (hasSum_int_cosKernel a t_pos)
  rw [Complex.ofReal_re] at sum
  refine sum.congr_fun fun n => ?_
  rw [Complex.re_mul_ofReal]
  congr 1
  rw [show (2 * Real.pi * Complex.I * a * n : ℂ) = ((2 * Real.pi * a * n : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- The kernel of cosines is not negative, since it is also a sum of Gaussians. -/
theorem cosKernel_nonneg (a : ℝ) {t : ℝ} (t_pos : 0 < t) : 0 ≤ cosKernel a t := by
  have gaussians : 0 ≤ evenKernel a (1 / t) :=
    (hasSum_int_evenKernel a (one_div_pos.mpr t_pos)).nonneg fun n => (Real.exp_pos _).le
  rw [evenKernel_functional_equation, one_div_one_div] at gaussians
  exact nonneg_of_mul_nonneg_right gaussians (by positivity)

/-! ### The kernel -/

/-- **The heat kernel between two walls** at `0` and `ℓ`, where `s` is the diffusivity times the
time. -/
noncomputable def heatKernel (ℓ s x y : ℝ) : ℝ :=
  (cosKernel ((x - y) / (2 * ℓ) : ℝ) (Real.pi * s / ℓ ^ 2) +
    cosKernel ((x + y) / (2 * ℓ) : ℝ) (Real.pi * s / ℓ ^ 2)) / (2 * ℓ)

variable {ℓ s : ℝ}

/-- **The heat kernel is not negative.** -/
theorem heatKernel_nonneg (ℓ_pos : 0 < ℓ) (s_pos : 0 < s) (x y : ℝ) : 0 ≤ heatKernel ℓ s x y := by
  have t_pos : 0 < Real.pi * s / ℓ ^ 2 := by positivity
  exact div_nonneg (add_nonneg (cosKernel_nonneg _ t_pos) (cosKernel_nonneg _ t_pos))
    (by positivity)

/-- As much spreads from `y` to `x` as from `x` to `y`. -/
theorem heatKernel_comm (ℓ s x y : ℝ) : heatKernel ℓ s x y = heatKernel ℓ s y x := by
  unfold heatKernel
  rw [add_comm y x, show (y - x) / (2 * ℓ) = -((x - y) / (2 * ℓ)) by ring, AddCircle.coe_neg,
    cosKernel_neg]

/-- **How fast the mode `n` decays**, `exp(-s (nπ/ℓ)²)`. -/
noncomputable def modeDecay (ℓ s : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-(s * (n * Real.pi / ℓ) ^ 2))

/-- The heat kernel is the sum of its modes. -/
theorem hasSum_heatKernel (ℓ_pos : 0 < ℓ) (s_pos : 0 < s) (x y : ℝ) :
    HasSum (fun n : ℤ => modeDecay ℓ s n * Real.cos (n * Real.pi * x / ℓ) *
      Real.cos (n * Real.pi * y / ℓ) / ℓ) (heatKernel ℓ s x y) := by
  have t_pos : 0 < Real.pi * s / ℓ ^ 2 := by positivity
  refine (((hasSum_cos_cosKernel ((x - y) / (2 * ℓ)) t_pos).add
    (hasSum_cos_cosKernel ((x + y) / (2 * ℓ)) t_pos)).div_const (2 * ℓ)).congr_fun fun n => ?_
  have minus : 2 * Real.pi * ((x - y) / (2 * ℓ)) * n =
      n * Real.pi * x / ℓ - n * Real.pi * y / ℓ := by
    field_simp
  have plus : 2 * Real.pi * ((x + y) / (2 * ℓ)) * n =
      n * Real.pi * x / ℓ + n * Real.pi * y / ℓ := by
    field_simp
  have decay : Real.exp (-Real.pi * n ^ 2 * (Real.pi * s / ℓ ^ 2)) = modeDecay ℓ s n := by
    unfold modeDecay
    congr 1
    ring
  rw [minus, plus, decay, Real.cos_sub, Real.cos_add]
  field_simp
  ring

/-- The rates of decay can be summed. -/
theorem summable_modeDecay (ℓ_pos : 0 < ℓ) (s_pos : 0 < s) :
    Summable fun n : ℤ => modeDecay ℓ s n := by
  have t_pos : 0 < Real.pi * s / ℓ ^ 2 := by positivity
  refine (hasSum_cos_cosKernel 0 t_pos).summable.congr fun n => ?_
  unfold modeDecay
  rw [mul_zero, zero_mul, Real.cos_zero, one_mul]
  congr 1
  ring

/-! ### What it does to a mode -/

/-- A cosine of whole half-waves has no integral, unless it is one. -/
private theorem integral_cos_int (ℓ_pos : 0 < ℓ) (n : ℤ) :
    ∫ y in 0..ℓ, Real.cos (n * Real.pi * y / ℓ) = if n = 0 then ℓ else 0 := by
  split_ifs with zero
  · simp [zero]
  have rate : (n * Real.pi / ℓ : ℝ) ≠ 0 := by
    have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr zero
    positivity
  have form (y : ℝ) : n * Real.pi * y / ℓ = n * Real.pi / ℓ * y := by ring
  simp only [form]
  rw [intervalIntegral.integral_comp_mul_left Real.cos rate, integral_cos, mul_zero,
    Real.sin_zero, div_mul_cancel₀ _ ℓ_pos.ne', Real.sin_int_mul_pi, sub_zero, smul_zero]

/-- **The modes are orthogonal.** -/
theorem integral_cos_mul_cos (ℓ_pos : 0 < ℓ) (n m : ℤ) :
    ∫ y in 0..ℓ, Real.cos (n * Real.pi * y / ℓ) * Real.cos (m * Real.pi * y / ℓ) =
      ((if n = m then ℓ else 0) + if n = -m then ℓ else 0) / 2 := by
  have product (y : ℝ) : Real.cos (n * Real.pi * y / ℓ) * Real.cos (m * Real.pi * y / ℓ) =
      (Real.cos (((n - m : ℤ) : ℝ) * Real.pi * y / ℓ) +
        Real.cos (((n + m : ℤ) : ℝ) * Real.pi * y / ℓ)) / 2 := by
    rw [show ((n - m : ℤ) : ℝ) * Real.pi * y / ℓ = n * Real.pi * y / ℓ - m * Real.pi * y / ℓ by
      push_cast; ring, show ((n + m : ℤ) : ℝ) * Real.pi * y / ℓ =
        n * Real.pi * y / ℓ + m * Real.pi * y / ℓ by push_cast; ring, Real.cos_sub, Real.cos_add]
    ring
  simp only [product]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_int ℓ_pos,
    integral_cos_int ℓ_pos]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **Each mode decays at its own rate**,
`∫ K_s(x, y) cos(mπy/ℓ) dy = exp(-s (mπ/ℓ)²) cos(mπx/ℓ)`. -/
theorem integral_heatKernel_mul_cos (ℓ_pos : 0 < ℓ) (s_pos : 0 < s) (x : ℝ) (m : ℤ) :
    ∫ y in 0..ℓ, heatKernel ℓ s x y * Real.cos (m * Real.pi * y / ℓ) =
      modeDecay ℓ s m * Real.cos (m * Real.pi * x / ℓ) := by
  let coefficient (n : ℤ) : ℝ := modeDecay ℓ s n * Real.cos (n * Real.pi * x / ℓ) / ℓ
  let mode (n : ℤ) : C(ℝ, ℝ) := ⟨fun y => coefficient n *
    (Real.cos (n * Real.pi * y / ℓ) * Real.cos (m * Real.pi * y / ℓ)), by fun_prop⟩
  have small (n : ℤ) : ‖(mode n).restrict (⟨Set.uIcc 0 ℓ, isCompact_uIcc⟩ :
      TopologicalSpace.Compacts ℝ)‖ ≤ modeDecay ℓ s n / ℓ := by
    have decay_pos : 0 < modeDecay ℓ s n := Real.exp_pos _
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
    change |modeDecay ℓ s n * Real.cos (n * Real.pi * x / ℓ) / ℓ *
      (Real.cos (n * Real.pi * y / ℓ) * Real.cos (m * Real.pi * y / ℓ))| ≤ _
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos decay_pos, abs_of_pos ℓ_pos]
    have cosines := mul_le_mul (Real.abs_cos_le_one (n * Real.pi * y / ℓ))
      (Real.abs_cos_le_one (m * Real.pi * y / ℓ)) (abs_nonneg _) zero_le_one
    rw [mul_one] at cosines
    refine (mul_le_mul_of_nonneg_left cosines (by positivity)).trans ?_
    rw [mul_one]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right decay_pos.le (Real.abs_cos_le_one _)) ℓ_pos.le
  have sum := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := ℓ)
    (f := mode)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) small
      ((summable_modeDecay ℓ_pos s_pos).div_const ℓ))
  have whole (y : ℝ) : ∑' n, mode n y =
      heatKernel ℓ s x y * Real.cos (m * Real.pi * y / ℓ) := by
    refine (((hasSum_heatKernel ℓ_pos s_pos x y).mul_right _).congr_fun fun n => ?_).tsum_eq
    change modeDecay ℓ s n * Real.cos (n * Real.pi * x / ℓ) / ℓ *
      (Real.cos (n * Real.pi * y / ℓ) * Real.cos (m * Real.pi * y / ℓ)) = _
    ring
  simp only [whole] at sum
  refine sum.unique ?_
  have each (n : ℤ) : ∫ y in 0..ℓ, mode n y =
      (if n = m then modeDecay ℓ s m * Real.cos (m * Real.pi * x / ℓ) / 2 else 0) +
        if n = -m then modeDecay ℓ s m * Real.cos (m * Real.pi * x / ℓ) / 2 else 0 := by
    change ∫ y in 0..ℓ, coefficient n *
      (Real.cos (n * Real.pi * y / ℓ) * Real.cos (m * Real.pi * y / ℓ)) = _
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos ℓ_pos, add_div, mul_add]
    congr 1
    · split_ifs with same
      · simp only [coefficient, same]
        field_simp
      · simp
    · split_ifs with opposite
      · have cosine : Real.cos (((-m : ℤ) : ℝ) * Real.pi * x / ℓ) =
            Real.cos (m * Real.pi * x / ℓ) := by
          rw [← Real.cos_neg]
          congr 1
          push_cast
          ring
        have decay : modeDecay ℓ s (-m) = modeDecay ℓ s m := by
          unfold modeDecay
          congr 1
          push_cast
          ring
        simp only [coefficient, opposite, cosine, decay]
        field_simp
      · simp
  simp only [each]
  have halves := (hasSum_ite_eq m (modeDecay ℓ s m * Real.cos (m * Real.pi * x / ℓ) / 2)).add
    (hasSum_ite_eq (-m) (modeDecay ℓ s m * Real.cos (m * Real.pi * x / ℓ) / 2))
  rwa [add_halves] at halves

/-- **The heat kernel conserves what it spreads.** -/
theorem integral_heatKernel (ℓ_pos : 0 < ℓ) (s_pos : 0 < s) (x : ℝ) :
    ∫ y in 0..ℓ, heatKernel ℓ s x y = 1 := by
  simpa [modeDecay] using integral_heatKernel_mul_cos ℓ_pos s_pos x 0

end MicroSimulator

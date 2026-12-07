import MicroSimulator.Scheme.Solve.ProjectedDescent

/-!
# Use of the projected step

Each statement about the projected step, at the type the roadmap gave it.
-/

open MicroSimulator Matrix

variable {ι : Type*} [Fintype ι] {lower upper : ι → ℝ} {F : (ι → ℝ) → ι → ℝ} {a m L : ℝ}

example (x y : ι → ℝ) (i : ι) :
    (boxProjection lower upper x i - boxProjection lower upper y i) ^ 2 ≤ (x i - y i) ^ 2 :=
  sq_boxProjection_sub_le x y i

example (x y : ι → ℝ) :
    (boxProjection lower upper x - boxProjection lower upper y) ⬝ᵥ
        (boxProjection lower upper x - boxProjection lower upper y) ≤
      (x - y) ⬝ᵥ (x - y) :=
  boxProjection_nonexpansive x y

example (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (g g' : ι → ℝ) :
    (boxStep lower upper F a g - boxStep lower upper F a g') ⬝ᵥ
        (boxStep lower upper F a g - boxStep lower upper F a g') ≤
      (1 - 2 * a * m + a ^ 2 * L ^ 2) * ((g - g') ⬝ᵥ (g - g')) :=
  boxStep_contracts a_nonneg monotone lipschitz g g'

example (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (factor_nonneg : 0 ≤ 1 - 2 * a * m + a ^ 2 * L ^ 2) {rest : ι → ℝ}
    (fixed : boxStep lower upper F a rest = rest) (g : ι → ℝ) (n : ℕ) :
    ((boxStep lower upper F a)^[n] g - rest) ⬝ᵥ ((boxStep lower upper F a)^[n] g - rest) ≤
      (1 - 2 * a * m + a ^ 2 * L ^ 2) ^ n * ((g - rest) ⬝ᵥ (g - rest)) :=
  iterate_boxStep_le a_nonneg monotone lipschitz factor_nonneg fixed g n

example (a_pos : 0 < a) (short : a * L ^ 2 < 2 * m) : 1 - 2 * a * m + a ^ 2 * L ^ 2 < 1 :=
  boxStep_factor_lt_one a_pos short

example (a_nonneg : 0 ≤ a)
    (monotone : ∀ x y, m * ((x - y) ⬝ᵥ (x - y)) ≤ (x - y) ⬝ᵥ (F x - F y))
    (lipschitz : ∀ x y, (F x - F y) ⬝ᵥ (F x - F y) ≤ L ^ 2 * ((x - y) ⬝ᵥ (x - y)))
    (factor_lt_one : 1 - 2 * a * m + a ^ 2 * L ^ 2 < 1) {rest rest' : ι → ℝ}
    (fixed : boxStep lower upper F a rest = rest)
    (fixed' : boxStep lower upper F a rest' = rest') : rest = rest' :=
  boxStep_fixed_unique a_nonneg monotone lipschitz factor_lt_one fixed fixed'

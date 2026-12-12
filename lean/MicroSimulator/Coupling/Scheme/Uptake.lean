module

public import MicroSimulator.Growth.Model.Monod /- monod -/
public import Mathlib.Algebra.BigOperators.Ring.Finset /- Finset.sum_mul -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- π -/

/-!
# Uptake that sets growth

In the engine's nutrient study the nutrient a cell removes determines the biomass it gains, and
the removal is solved implicitly with transport so that it cannot overdraw a voxel.

Cell `i` reads and feeds the grid through a kernel `K_ij` over the voxels `j`, of volumes `V_j`,
normalized so that `Σ_j K_ij V_j = 1`. The nutrient it samples is `c̄_i = Σ_j K_ij c_j V_j`. At
the start of a step it takes the *uptake coefficient*

  `a_i = μ_g π r_i² l_i / (Y (K_M + c̄_i))`,

for the maximum growth rate `μ_g`, the Monod constant `K_M`, and the yield `Y`, and holds it
through the step. Transport then advances with the *field loss* `λ_j = Σ_i a_i K_ij`, and each
cell is credited with what the implicit solve removed on its behalf,

  `U_i = Δt a_i Σ_j K_ij c'_j V_j`,   `ΔB_i = Y U_i`,

where `c'` is the concentration after the step.

Two facts make this an exact balance. The coefficient is the Monod rate in disguise:
`Y a_i c̄_i` is the rate at which the cell's volume `π r² l` grows at the Monod rate of `c̄_i`.
And the cells are credited with exactly what the grid lost: summed over the cells, the uptake is
`Δt Σ_j λ_j c'_j V_j`, the amount the loss removed from the voxels over the step, because the
same kernel reads and feeds.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-- **The uptake coefficient**, `a = μ_g π r² l / (Y (K_M + c̄))`, of a cell of radius `r` and
centerline `l` that samples the concentration `c̄`. -/
noncomputable def uptakeCoefficient (μg r l Y K c : ℝ) : ℝ :=
  μg * π * r ^ 2 * l / (Y * (K + c))

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- **The field loss**, `λ_j = Σ_i a_i K_ij`: the loss rate the cells put on each voxel. -/
def fieldLoss (a : κ → ℝ) (K : κ → ι → ℝ) (j : ι) : ℝ :=
  ∑ i, a i * K i j

/-- **The uptake** credited to each cell over a step,
`U_i = Δt a_i Σ_j K_ij c'_j V_j`. -/
def uptake (Δt : ℝ) (a : κ → ℝ) (K : κ → ι → ℝ) (V c' : ι → ℝ) (i : κ) : ℝ :=
  Δt * a i * ∑ j, K i j * c' j * V j

variable {μg r l Y K c Δt : ℝ} {a : κ → ℝ} {kernel : κ → ι → ℝ} {V c' : ι → ℝ}

/-- **The coefficient is the Monod rate in disguise.** `Y a c̄` is the rate at which the volume
`π r² l` grows at the Monod rate of `c̄`. -/
theorem uptakeCoefficient_mul (Y_ne_zero : Y ≠ 0) (denominator_ne_zero : K + c ≠ 0) :
    Y * uptakeCoefficient μg r l Y K c * c = π * r ^ 2 * l * monod μg K c := by
  unfold uptakeCoefficient monod
  field_simp

/-- The coefficient is not negative. -/
theorem uptakeCoefficient_nonneg (μg_nonneg : 0 ≤ μg) (l_nonneg : 0 ≤ l) (Y_pos : 0 < Y)
    (K_pos : 0 < K) (c_nonneg : 0 ≤ c) : 0 ≤ uptakeCoefficient μg r l Y K c := by
  unfold uptakeCoefficient
  positivity

/-- **The cells are credited with what the grid lost.** Summed over the cells, the uptake of a
step is the amount the field loss removed from the voxels, `Δt Σ_j λ_j c'_j V_j`. -/
theorem sum_uptake :
    ∑ i, uptake Δt a kernel V c' i = Δt * ∑ j, fieldLoss a kernel j * c' j * V j := by
  simp only [uptake, fieldLoss, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **The biomass gained is the yield times what the grid lost.** -/
theorem sum_biomass_gain :
    ∑ i, Y * uptake Δt a kernel V c' i = Y * (Δt * ∑ j, fieldLoss a kernel j * c' j * V j) := by
  rw [← Finset.mul_sum, sum_uptake]

end MicroSimulator

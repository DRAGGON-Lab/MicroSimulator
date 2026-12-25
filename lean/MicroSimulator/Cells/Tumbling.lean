module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UnitInterval /- unitInterval -/
public import MicroSimulator.Foundations.Calculus /- ℝ³ -/

/-!
# Runs and tumbles

A cell that swims goes straight for a while and then *tumbles*: it turns to a direction drawn from
all directions alike and swims on. It tumbles at the rate `α`, so a run goes on for a time `t` with
the probability `exp (-α t)`.

## Steps of time

Over a step `Δt` a cell tumbles with the probability `1 - exp (-α Δt)`. Two steps in a row leave a
run whole as often as the one step that covers them, so how often cells tumble does not depend on
how time is divided.

## Directions

A direction that points every way alike has a height `h` along `z` that is even between `-1` and
`1`, as Archimedes found of the areas of bands on a sphere, and an angle `θ` around `z` that is even
as well,

  `(√(1 - h²) cos θ, √(1 - h²) sin θ, h)`.

In a plane the angle alone decides, `(cos θ, sin θ, 0)`.

## Spreading

A tumble forgets the direction, so the velocity keeps the share `exp (-α t)` of itself on average,
and the mean square of the distance a cell of speed `w` goes in a time `t` is

  `2 ∫₀ᵗ (t - s) w² exp (-α s) ds = 2 w² (α t - 1 + exp (-α t)) / α²`.

Over a time much shorter than a run this is `(w t)²`. Over many runs it grows as `6 D t`, as it does
for a particle that diffuses, with the diffusivity `D = w² / (3 α)` (Berg 1993).

## Chemotaxis

A cell cannot tell directions apart, and compares the concentration `c` it meets with one that it
remembers. The memory `m` follows the concentration, `dm/dt = (c - m) / τ`. The cell tumbles less
often where what it meets is above what it remembers, at the rate `α (1 - b (c - m))`.

Let the concentration rise at `G` per unit of length along `x`. Let `X` be the mean of the cosine
between the cells' directions and `x`, and `Y` the mean of that cosine times `c - m`. To first order
in `b`,

  `dX/dt = -α X + α b Y` and `dY/dt = w G / 3 - Y / τ - α Y`,

where `1 / 3` is the mean square of the cosine over all directions. They come to rest at one `X`,
and the cells drift up the gradient at

  `w X = b w² G / (3 (α + 1 / τ))`.
-/

@[expose] public section

open Filter Topology

namespace MicroSimulator

/-- **The probability that a cell tumbles** in a step `Δt`, at the rate `α`. -/
noncomputable def tumbleChance (α Δt : ℝ) : ℝ := 1 - Real.exp (-(α * Δt))

/-- **A run survives two steps as it does the one that covers them.** -/
theorem one_sub_tumbleChance_add (α Δt Δt' : ℝ) :
    1 - tumbleChance α (Δt + Δt') = (1 - tumbleChance α Δt) * (1 - tumbleChance α Δt') := by
  simp only [tumbleChance, sub_sub_cancel, ← Real.exp_add]
  congr 1
  ring

/-- **The chance is a probability** where neither the rate nor the step is negative. -/
theorem tumbleChance_mem_Icc {α Δt : ℝ} (α_nonneg : 0 ≤ α) (Δt_nonneg : 0 ≤ Δt) :
    tumbleChance α Δt ∈ Set.Icc 0 1 := by
  have survives : Real.exp (-(α * Δt)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg α_nonneg Δt_nonneg))
  exact ⟨sub_nonneg.mpr survives, sub_le_self _ (Real.exp_pos _).le⟩

/-- **The direction after a tumble**, for the numbers `u`: every way alike, or every way in the
plane of `x` and `y`. -/
noncomputable def tumbleDirection (inPlane : Bool) (u : ℕ → unitInterval) : ℝ³ :=
  let θ : ℝ := 2 * Real.pi * u 0
  let h : ℝ := if inPlane then 0 else 2 * u 1 - 1
  WithLp.toLp 2 ![√(1 - h ^ 2) * Real.cos θ, √(1 - h ^ 2) * Real.sin θ, h]

/-- **A direction has length one.** -/
theorem norm_tumbleDirection (inPlane : Bool) (u : ℕ → unitInterval) :
    ‖tumbleDirection inPlane u‖ = 1 := by
  have inside : (0 : ℝ) ≤ 1 - (if inPlane then 0 else 2 * (u 1 : ℝ) - 1) ^ 2 := by
    have nonneg := (u 1).2.1
    have le_one := (u 1).2.2
    split_ifs
    · norm_num
    · nlinarith
  have square : ‖tumbleDirection inPlane u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [tumbleDirection, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, mul_pow, Real.sq_sqrt inside]
    linear_combination (1 - (if inPlane then 0 else 2 * (u 1 : ℝ) - 1) ^ 2) *
      Real.cos_sq_add_sin_sq (2 * Real.pi * u 0)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp square

/-- **The mean square distance** a cell of speed `w` goes in a time `t`, tumbling at the
rate `α`. -/
noncomputable def runSpread (w α t : ℝ) : ℝ :=
  2 * w ^ 2 * (α * t - 1 + Real.exp (-(α * t))) / α ^ 2

/-- **The diffusivity of runs and tumbles**, `w² / (3 α)`. -/
noncomputable def runDiffusivity (w α : ℝ) : ℝ := w ^ 2 / (3 * α)

variable {w α : ℝ}

/-- How fast the share of the velocity that is left falls. -/
theorem hasDerivAt_runLeft (α t : ℝ) :
    HasDerivAt (fun t => Real.exp (-(α * t))) (Real.exp (-(α * t)) * -α) t := by
  have linear : HasDerivAt (fun t : ℝ => α * t) α t := by
    simpa using (hasDerivAt_id t).const_mul α
  exact linear.neg.exp

/-- A cell starts where it is. -/
theorem runSpread_zero : runSpread w α 0 = 0 := by simp [runSpread]

/-- **The spread gains twice the sum of what is left of the velocity.** -/
theorem hasDerivAt_runSpread (α_pos : 0 < α) (t : ℝ) :
    HasDerivAt (runSpread w α) (2 * w ^ 2 * (1 - Real.exp (-(α * t))) / α) t := by
  have linear : HasDerivAt (fun t : ℝ => α * t) α t := by
    simpa using (hasDerivAt_id t).const_mul α
  have whole := (((linear.sub_const 1).add (hasDerivAt_runLeft α t)).const_mul
    (2 * w ^ 2)).div_const (α ^ 2)
  refine whole.congr_deriv ?_
  field_simp
  ring

/-- **The velocity keeps `exp (-α t)` of itself**, which is half the second derivative of the
spread over `w²`. -/
theorem hasDerivAt_runSpread_rate (α_pos : 0 < α) (t : ℝ) :
    HasDerivAt (fun t => 2 * w ^ 2 * (1 - Real.exp (-(α * t))) / α)
      (2 * (w ^ 2 * Real.exp (-(α * t)))) t := by
  have whole := (((hasDerivAt_runLeft α t).const_sub 1).const_mul (2 * w ^ 2)).div_const α
  refine whole.congr_deriv ?_
  field_simp

/-- **Over many runs a cell diffuses**: its spread is `6 D t`, with `D = w² / (3 α)`. -/
theorem tendsto_runSpread_div (α_pos : 0 < α) :
    Tendsto (fun t => runSpread w α t / (6 * t)) atTop (𝓝 (runDiffusivity w α)) := by
  have decays : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop α_pos)
  have rest : Tendsto (fun t : ℝ => (Real.exp (-(α * t)) - 1) / t) atTop (𝓝 0) :=
    (decays.sub_const 1).div_atTop tendsto_id
  have whole := (rest.const_add α).const_mul (w ^ 2 / (3 * α ^ 2))
  have value : w ^ 2 / (3 * α ^ 2) * (α + 0) = runDiffusivity w α := by
    rw [runDiffusivity]
    field_simp
    ring
  rw [value] at whole
  refine whole.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t t_pos
  rw [runSpread]
  field_simp
  ring

/-- **The drift of chemotaxis**, `b w² G / (3 (α + 1 / τ))`. -/
noncomputable def chemotacticDrift (w α b τ G : ℝ) : ℝ := b * w ^ 2 * G / (3 * (α + 1 / τ))

/-- **The drift is where the two means come to rest**, and nowhere else. -/
theorem drift_of_rest {b τ G X Y : ℝ} (α_pos : 0 < α) (τ_pos : 0 < τ)
    (heading : -(α * X) + α * b * Y = 0) (sensed : w * G / 3 - Y / τ - α * Y = 0) :
    w * X = chemotacticDrift w α b τ G := by
  have keeps : 0 < α + 1 / τ := by positivity
  have Y_eq : Y = w * G / (3 * (α + 1 / τ)) := by
    rw [eq_div_iff (by positivity)]
    have spread : Y * (α + 1 / τ) = w * G / 3 := by linear_combination -sensed
    linear_combination 3 * spread
  have X_eq : X = b * Y := by
    have scaled : α * X = α * (b * Y) := by linear_combination -heading
    exact mul_left_cancel₀ α_pos.ne' scaled
  rw [X_eq, Y_eq, chemotacticDrift]
  ring

end MicroSimulator

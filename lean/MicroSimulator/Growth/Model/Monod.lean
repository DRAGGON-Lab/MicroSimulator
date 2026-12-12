module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as an ordered field -/

/-!
# The Monod rate

A cell's nominal growth rate rises with the nutrient it samples and saturates (Monod 1949). For a
maximum rate `gMax`, a half-saturation concentration `K`, and a concentration `c`,

  `g(c) = gMax · c / (K + c)`.

The rate is zero without nutrient, increases with `c`, never reaches `gMax`, and is half of
`gMax` at `c = K`, which is what gives `K` its name.

This is the rate a cell would grow at if nothing pressed on it. `LoadResponse` describes how the
load on a cell lowers it.
-/

@[expose] public section

namespace MicroSimulator

/-- **The Monod rate** (Monod 1949), `g(c) = gMax · c / (K + c)`. -/
noncomputable def monod (gMax K c : ℝ) : ℝ :=
  gMax * c / (K + c)

variable {gMax K c : ℝ}

/-- The rate is not negative. -/
theorem monod_nonneg (gMax_pos : 0 < gMax) (K_pos : 0 < K) (c_nonneg : 0 ≤ c) :
    0 ≤ monod gMax K c := by
  unfold monod
  positivity

/-- **The rate never reaches its maximum.** -/
theorem monod_lt (gMax_pos : 0 < gMax) (K_pos : 0 < K) (c_nonneg : 0 ≤ c) :
    monod gMax K c < gMax := by
  have denominator_pos : 0 < K + c := by linarith
  unfold monod
  rw [div_lt_iff₀ denominator_pos]
  nlinarith

/-- **The rate is half its maximum at `c = K`.** -/
theorem monod_half (K_pos : 0 < K) : monod gMax K K = gMax / 2 := by
  unfold monod
  field_simp
  ring

/-- **The rate increases with the concentration.** -/
theorem monod_strictMonoOn (gMax_pos : 0 < gMax) (K_pos : 0 < K) :
    StrictMonoOn (monod gMax K) (Set.Ici 0) := by
  intro c c_nonneg c' c'_nonneg c_lt_c'
  have denominator_pos : 0 < K + c := by linarith [Set.mem_Ici.mp c_nonneg]
  have denominator'_pos : 0 < K + c' := by linarith [Set.mem_Ici.mp c'_nonneg]
  change gMax * c / (K + c) < gMax * c' / (K + c')
  rw [div_lt_div_iff₀ denominator_pos denominator'_pos]
  nlinarith [mul_pos gMax_pos K_pos]

end MicroSimulator

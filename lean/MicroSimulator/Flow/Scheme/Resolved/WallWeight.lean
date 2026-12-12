module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_id, integral_pow -/

/-!
# What a face beside a wall carries

The resolved flow solver can place a wall anywhere between two sites of the grid. A face beside
such a wall still holds one velocity `v`, at its center, but it does not carry `v` through a
whole face: the fluid slows toward the wall and stops there. Continuity therefore multiplies the
velocity of each face by a *weight*, the volume the face carries per unit of `v` and of a whole
face.

Lengths here are in grid spacings, measured across the face from the wall.

*One wall.* With a wall at distance `θ` from the face's center, the velocity is taken to fall
linearly from `v` at the center to zero at the wall, `u(y) = v y / θ` at distance `y` from the
wall. The face carries what that profile carries from the wall to halfway toward the next face,
`y = θ + ½`, so its weight is

  `(θ + ½)² / (2θ)`.

It is one for a wall half a spacing away, where the wall stands on the faces between sites, and
it is larger for every other distance.

*Two walls.* With walls at distances `a` and `b` on either side, the velocity is the parabola
through zero at both walls and `v` at the center, `u(y) = v y (s - y) / (a b)` with `s = a + b`,
and the face carries the whole gap:

  `s³ / (6 a b)`.

For a gap one spacing wide with the face in the middle this is `2/3`, the ratio of the mean of a
parabola to its peak.

The engine computes the weights in `flux_weight`, in `cpp/core/flow_resolved_system.hpp`.
-/

@[expose] public section

namespace MicroSimulator

/-- **The weight of a face beside one wall** at distance `θ`, `(θ + ½)² / (2θ)`. -/
noncomputable def wallWeight (θ : ℝ) : ℝ :=
  (θ + 1 / 2) ^ 2 / (2 * θ)

/-- **The weight of a face between two walls** at distances `a` and `b`,
`(a + b)³ / (6 a b)`. -/
noncomputable def gapWeight (a b : ℝ) : ℝ :=
  (a + b) ^ 3 / (6 * a * b)

variable {θ a b v : ℝ}

/-- **The weight is what a linear profile carries.** The profile `u(y) = v y / θ`, integrated
from the wall to halfway toward the next face, carries `wallWeight θ · v`. -/
theorem integral_linear_profile (θ_pos : 0 < θ) :
    ∫ y in (0 : ℝ)..(θ + 1 / 2), v / θ * y = wallWeight θ * v := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  unfold wallWeight
  field_simp
  ring

/-- **A wall half a spacing away changes nothing.** -/
theorem wallWeight_half : wallWeight (1 / 2) = 1 := by
  norm_num [wallWeight]

/-- **The weight is least for a wall half a spacing away**, `1 ≤ (θ + ½)² / (2θ)`. -/
theorem one_le_wallWeight (θ_pos : 0 < θ) : 1 ≤ wallWeight θ := by
  unfold wallWeight
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (θ - 1 / 2)]

/-- **The weight is what a parabola carries.** The profile `u(y) = v y (s - y) / (a b)` with
`s = a + b`, integrated across the gap, carries `gapWeight a b · v`. -/
theorem integral_parabolic_profile (a_pos : 0 < a) (b_pos : 0 < b) :
    ∫ y in (0 : ℝ)..(a + b), v / (a * b) * ((a + b) * y - y ^ 2) = gapWeight a b * v := by
  have linear : IntervalIntegrable (fun y : ℝ => (a + b) * y) MeasureTheory.volume 0 (a + b) :=
    (by fun_prop : Continuous fun y : ℝ => (a + b) * y).intervalIntegrable _ _
  have square : IntervalIntegrable (fun y : ℝ => y ^ 2) MeasureTheory.volume 0 (a + b) :=
    (by fun_prop : Continuous fun y : ℝ => y ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub linear square,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  unfold gapWeight
  field_simp
  ring

/-- **The peak of a parabola is one and a half times its mean.** A gap one spacing wide with the
face in its middle carries two thirds of the face's velocity. -/
theorem gapWeight_half : gapWeight (1 / 2) (1 / 2) = 2 / 3 := by
  norm_num [gapWeight]

end MicroSimulator

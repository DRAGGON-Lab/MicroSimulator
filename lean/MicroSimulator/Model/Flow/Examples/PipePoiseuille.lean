module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_id, integral_pow -/

/-!
# Flow in a round pipe

Fluid of viscosity `μ` flows along a round pipe of radius `R`, driven by a pressure that falls by
`G` per unit length. The velocity depends only on the distance `r` from the axis, and the Stokes
equations reduce to

  `μ (u''(r) + u'(r) / r) = -G`,   `u(R) = 0`.

The solution is *Hagen-Poiseuille flow*,

  `u(r) = G (R² - r²) / (4μ)`,

and the pipe carries the volume

  `∫₀ᴿ u(r) · 2π r dr = π G R⁴ / (8μ)`

per unit time. The *conductance* `π R⁴ / (8μ)`, the flow per unit of pressure gradient, is the
exact answer that the engine's benchmark of a round pipe, whose wall falls between the sites of
the grid, converges to.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-- **Hagen-Poiseuille flow**, `u(r) = G (R² - r²) / (4μ)`: the velocity at distance `r` from the
axis of a pipe of radius `R`. -/
noncomputable def pipePoiseuille (G μ R r : ℝ) : ℝ :=
  G * (R ^ 2 - r ^ 2) / (4 * μ)

variable {G μ R r : ℝ}

/-- The fluid does not slip at the wall of the pipe. -/
theorem pipePoiseuille_radius : pipePoiseuille G μ R R = 0 := by
  simp [pipePoiseuille]

/-- The slope of the profile, `u'(r) = -G r / (2μ)`. -/
theorem hasDerivAt_pipePoiseuille :
    HasDerivAt (pipePoiseuille G μ R) (-G * r / (2 * μ)) r := by
  have square : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have difference : HasDerivAt (fun r : ℝ => R ^ 2 - r ^ 2) (0 - 2 * r) r :=
    (hasDerivAt_const r (R ^ 2)).sub square
  have profile : HasDerivAt (fun r : ℝ => G * (R ^ 2 - r ^ 2) / (4 * μ))
      (G * (0 - 2 * r) / (4 * μ)) r :=
    (difference.const_mul G).div_const (4 * μ)
  exact profile.congr_deriv (by ring)

/-- The curvature of the profile, `u''(r) = -G / (2μ)`. -/
theorem hasDerivAt_deriv_pipePoiseuille :
    HasDerivAt (fun r => -G * r / (2 * μ)) (-G / (2 * μ)) r := by
  have slope : HasDerivAt (fun r : ℝ => -G * r / (2 * μ)) (-G * 1 / (2 * μ)) r :=
    ((hasDerivAt_id' r).const_mul (-G)).div_const (2 * μ)
  exact slope.congr_deriv (by ring)

/-- **The balance of momentum**, `μ (u'' + u' / r) = -G`, away from the axis. -/
theorem momentum_pipePoiseuille (μ_ne_zero : μ ≠ 0) (r_ne_zero : r ≠ 0) :
    μ * (-G / (2 * μ) + -G * r / (2 * μ) / r) = -G := by
  field_simp
  ring

/-- **The pipe carries `π G R⁴ / (8μ)`**, the fourth power of its radius. -/
theorem integral_pipePoiseuille :
    ∫ r in (0 : ℝ)..R, pipePoiseuille G μ R r * (2 * π * r) = π * G * R ^ 4 / (8 * μ) := by
  have linear : IntervalIntegrable (fun r : ℝ => R ^ 2 * r) MeasureTheory.volume 0 R :=
    (by fun_prop : Continuous fun r : ℝ => R ^ 2 * r).intervalIntegrable _ _
  have cube : IntervalIntegrable (fun r : ℝ => r ^ 3) MeasureTheory.volume 0 R :=
    (by fun_prop : Continuous fun r : ℝ => r ^ 3).intervalIntegrable _ _
  have expanded : (fun r => pipePoiseuille G μ R r * (2 * π * r)) =
      fun r => π * G / (2 * μ) * (R ^ 2 * r - r ^ 3) := by
    funext r
    unfold pipePoiseuille
    ring
  rw [expanded, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub linear cube,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  ring

end MicroSimulator

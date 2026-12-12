module

public import MicroSimulator.Flow.Model.Shallow /- shallowMobility -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_id, integral_pow -/

/-!
# Flow between two plates

Fluid of viscosity `μ` flows along a gap of height `H` between two plates, driven by a pressure
that falls by `G` per unit length. Along such a channel the velocity has one component, which
depends only on the height `y` above the lower plate, and the Stokes equations reduce to

  `μ u''(y) = -G`,   `u(0) = u(H) = 0`.

The solution is the parabola of *plane Poiseuille flow*,

  `u(y) = (G / 2μ) y (H - y)`.

Three quantities of the profile are the exact answers that the engine's flow benchmarks are held
to.

* The flux through the depth is `∫₀ᴴ u = G H³ / (12μ)`, the cube of the gap.
* The mean velocity is `ū = G H² / (12μ)`, and the peak, at mid-height, is one and a half times
  the mean.
* Each plate exerts the shear stress `μ u'(0) = G H / 2 = 6 μ ū / H` on the fluid.

The first of these is where `Shallow` comes from. The mobility of a gap, `m = H² / (12μ)`, is
defined so that the flux through the depth is `H m G`: the shallow flow is the flux of this
profile, with the gap height and the pressure gradient allowed to vary slowly over the plane.
-/

@[expose] public section

namespace MicroSimulator

open Numerics

/-- **Plane Poiseuille flow**, `u(y) = (G / 2μ) y (H - y)`: the velocity at height `y` in a gap
of height `H`, in fluid of viscosity `μ`, under a pressure that falls by `G` per unit length. -/
noncomputable def planePoiseuille (G μ H y : ℝ) : ℝ :=
  G / (2 * μ) * (y * (H - y))

variable {G μ H y : ℝ}

/-- The fluid does not slip at the lower plate. -/
theorem planePoiseuille_zero : planePoiseuille G μ H 0 = 0 := by
  simp [planePoiseuille]

/-- The fluid does not slip at the upper plate. -/
theorem planePoiseuille_height : planePoiseuille G μ H H = 0 := by
  simp [planePoiseuille]

/-- The slope of the profile, `u'(y) = (G / 2μ) (H - 2y)`. -/
theorem hasDerivAt_planePoiseuille :
    HasDerivAt (planePoiseuille G μ H) (G / (2 * μ) * (H - 2 * y)) y := by
  have product : HasDerivAt (fun y : ℝ => y * (H - y)) (1 * (H - y) + y * (0 - 1)) y :=
    (hasDerivAt_id' y).mul ((hasDerivAt_const y H).sub (hasDerivAt_id' y))
  exact (product.const_mul (G / (2 * μ))).congr_deriv (by ring)

/-- **The balance of momentum**, `μ u'' = -G`: the curvature of the profile balances the pressure
gradient. -/
theorem hasDerivAt_deriv_planePoiseuille (μ_ne_zero : μ ≠ 0) :
    HasDerivAt (fun y => G / (2 * μ) * (H - 2 * y)) (-G / μ) y := by
  have slope : HasDerivAt (fun y : ℝ => H - 2 * y) (0 - 2 * 1) y :=
    (hasDerivAt_const y H).sub ((hasDerivAt_id' y).const_mul 2)
  refine (slope.const_mul (G / (2 * μ))).congr_deriv ?_
  field_simp
  ring

/-- **The flux goes as the cube of the gap**, `∫₀ᴴ u = G H³ / (12μ)`. -/
theorem integral_planePoiseuille :
    ∫ y in (0 : ℝ)..H, planePoiseuille G μ H y = G * H ^ 3 / (12 * μ) := by
  have linear : IntervalIntegrable (fun y : ℝ => H * y) MeasureTheory.volume 0 H :=
    (by fun_prop : Continuous fun y : ℝ => H * y).intervalIntegrable _ _
  have square : IntervalIntegrable (fun y : ℝ => y ^ 2) MeasureTheory.volume 0 H :=
    (by fun_prop : Continuous fun y : ℝ => y ^ 2).intervalIntegrable _ _
  have expanded : (fun y => planePoiseuille G μ H y) =
      fun y => G / (2 * μ) * (H * y - y ^ 2) := by
    funext y
    unfold planePoiseuille
    ring
  rw [expanded, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub linear square,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  ring

/-- **Shallow flow is the flux of this profile.** The flux through the depth is `H m G` for the
mobility `m = H² / (12μ)` of `Shallow`. -/
theorem integral_planePoiseuille_eq_shallow :
    ∫ y in (0 : ℝ)..H, planePoiseuille G μ H y = H * shallowMobility μ H 0 * G := by
  rw [integral_planePoiseuille, conductance_cubic]
  ring

/-- **The peak is one and a half times the mean.** At mid-height the velocity is
`3/2 · G H² / (12μ)`. -/
theorem planePoiseuille_mid : planePoiseuille G μ H (H / 2) = 3 / 2 * (G * H ^ 2 / (12 * μ)) := by
  unfold planePoiseuille
  ring

/-- **The wall shear stress** on the fluid, `μ u'(0) = 6 μ ū / H`, for the mean velocity
`ū = G H² / (12μ)`. -/
theorem wallShear_planePoiseuille (μ_ne_zero : μ ≠ 0) :
    μ * (G / (2 * μ) * (H - 2 * 0)) = 6 * μ * (G * H ^ 2 / (12 * μ)) / H := by
  field_simp
  ring

end MicroSimulator

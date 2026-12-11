module

public import Numerics.Calculus /- div_comp_smul, div_gradient -/
public import MicroSimulator.Flow.Model.Examples.PlanePoiseuille /- planePoiseuille, its flux -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_id, integral_pow -/

/-!
# Shallow flow from the Stokes equations

`Shallow` states the equation of flow in a thin gap, `div (H³ ∇p / 12μ) = 0`. This module derives
it from the Stokes equations, in a channel whose height `H(x)` varies along it.

Where the gap is thin and its height changes slowly, the pressure does not vary across the gap,
and at each station `x` the velocity along the channel is the parabola that the local pressure
gradient `P(x) = p'(x)` drives between the plates,

  `u(x, z) = -(P(x) / 2μ) z (H(x) - z)`.

This is the *lubrication profile*: plane Poiseuille flow with a height and a pressure gradient
that depend on `x`. Its flux through the depth is `q(x) = -P(x) H(x)³ / (12μ)`.

The profile does not satisfy continuity on its own, because it changes along the channel. The
fluid must also move across the gap, with the velocity `w` that continuity gives,
`∂w/∂z = -∂u/∂x`, starting from a floor that nothing crosses, `w(x, 0) = 0`. At the roof that
velocity is

  `w(x, H(x)) = -∫₀ᴴ ∂u/∂x dz = (P' H³ + 3 P H² H') / (12μ) = -q'(x)`.

The fluid does not slip at the roof, so nothing crosses the roof exactly when this vanishes:

  `(H³ P)' = 0`,

which is the equation of `Shallow` in one dimension. The shallow equation is therefore the
condition that the roof is closed, for a fluid that obeys the Stokes equations across a thin gap.
The shallow solver's reconstruction of a velocity field makes the same step on the grid: it
rebuilds the vertical fluxes from the closed floor, and the roof is closed where the column
balances.
-/

@[expose] public section

namespace MicroSimulator

open Numerics

/-- **The lubrication profile**, `u(x, z) = -(P(x) / 2μ) z (H(x) - z)`: plane Poiseuille flow
under the local pressure gradient `P(x)` in a gap of local height `H(x)`. -/
noncomputable def lubricationProfile (μ : ℝ) (P H : ℝ → ℝ) (x z : ℝ) : ℝ :=
  planePoiseuille (-P x) μ (H x) z

/-- **The slope of the profile along the channel**,
`∂u/∂x = -(1 / 2μ) (P' z (H - z) + P z H')`. -/
noncomputable def lubricationSlope (μ : ℝ) (P H P' H' : ℝ → ℝ) (x z : ℝ) : ℝ :=
  -(1 / (2 * μ)) * (P' x * (z * (H x - z)) + P x * (z * H' x))

variable {μ x z : ℝ} {P H P' H' : ℝ → ℝ}

/-- **The flux through the depth**, `q = -P H³ / (12μ)`. -/
theorem integral_lubricationProfile :
    ∫ z in (0 : ℝ)..(H x), lubricationProfile μ P H x z = -P x * H x ^ 3 / (12 * μ) := by
  unfold lubricationProfile
  rw [integral_planePoiseuille]

/-- The profile changes along the channel at the rate `lubricationSlope`. -/
theorem hasDerivAt_lubricationProfile (differentiable_P : HasDerivAt P (P' x) x)
    (differentiable_H : HasDerivAt H (H' x) x) :
    HasDerivAt (fun x => lubricationProfile μ P H x z) (lubricationSlope μ P H P' H' x z) x := by
  have gap : HasDerivAt (fun x => z * (H x - z)) (z * (H' x - 0)) x :=
    (differentiable_H.sub (hasDerivAt_const x z)).const_mul z
  have driven : HasDerivAt (fun x => -P x / (2 * μ)) (-P' x / (2 * μ)) x :=
    differentiable_P.neg.div_const (2 * μ)
  have product := driven.mul gap
  unfold lubricationProfile planePoiseuille lubricationSlope
  exact product.congr_deriv (by ring)

/-- **The velocity through the roof** that continuity gives from a closed floor,
`-∫₀ᴴ ∂u/∂x dz = (P' H³ + 3 P H² H') / (12μ)`. -/
theorem neg_integral_lubricationSlope :
    -∫ z in (0 : ℝ)..(H x), lubricationSlope μ P H P' H' x z =
      (P' x * H x ^ 3 + 3 * P x * H x ^ 2 * H' x) / (12 * μ) := by
  have linear : IntervalIntegrable (fun z : ℝ => (P' x * H x + P x * H' x) * z)
      MeasureTheory.volume 0 (H x) :=
    (by fun_prop : Continuous fun z : ℝ => (P' x * H x + P x * H' x) * z).intervalIntegrable _ _
  have square : IntervalIntegrable (fun z : ℝ => P' x * z ^ 2) MeasureTheory.volume 0 (H x) :=
    (by fun_prop : Continuous fun z : ℝ => P' x * z ^ 2).intervalIntegrable _ _
  have expanded : (fun z => lubricationSlope μ P H P' H' x z) =
      fun z => -(1 / (2 * μ)) * ((P' x * H x + P x * H' x) * z - P' x * z ^ 2) := by
    funext z
    unfold lubricationSlope
    ring
  rw [expanded, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub linear square,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  ring

/-- **The flux changes along the channel** at the rate `-(P' H³ + 3 P H² H') / (12μ)`. -/
theorem hasDerivAt_lubricationFlux (differentiable_P : HasDerivAt P (P' x) x)
    (differentiable_H : HasDerivAt H (H' x) x) :
    HasDerivAt (fun x => -P x * H x ^ 3 / (12 * μ))
      (-(P' x * H x ^ 3 + 3 * P x * H x ^ 2 * H' x) / (12 * μ)) x := by
  have cube : HasDerivAt (fun x => H x ^ 3) ((3 : ℕ) * H x ^ (3 - 1) * H' x) x :=
    (hasDerivAt_pow 3 (H x)).comp x differentiable_H
  have product := ((differentiable_P.const_mul (-1)).mul cube).div_const (12 * μ)
  convert product using 1
  · funext y
    simp only [Pi.mul_apply]
    ring
  · push_cast
    ring

/-- **What crosses the roof is what the flux loses.** The velocity through the roof is the
negative of the rate at which the flux through the depth changes along the channel. -/
theorem roof_velocity_eq_neg_flux_slope :
    -∫ z in (0 : ℝ)..(H x), lubricationSlope μ P H P' H' x z =
      -(-(P' x * H x ^ 3 + 3 * P x * H x ^ 2 * H' x) / (12 * μ)) := by
  rw [neg_integral_lubricationSlope]
  ring

/-- **The shallow equation is the condition that the roof is closed.** Nothing crosses the roof
exactly when `(H³ P)' = 0`. -/
theorem roof_closed_iff_reynolds (μ_ne_zero : μ ≠ 0) :
    -∫ z in (0 : ℝ)..(H x), lubricationSlope μ P H P' H' x z = 0 ↔
      P' x * H x ^ 3 + 3 * P x * H x ^ 2 * H' x = 0 := by
  rw [neg_integral_lubricationSlope, div_eq_zero_iff]
  constructor
  · rintro (numerator | denominator)
    · exact numerator
    · exact absurd denominator (by positivity)
  · exact Or.inl

/-! ## Over the plane

The same derivation holds where the height `H` and the pressure `p` vary over the plane and not
only along one direction. The lubrication profile at height `z` is the vector field

  `u(x, z) = -(z (H(x) - z) / 2μ) ∇p(x)`,

with flux `q = -(H³ / 12μ) ∇p` through the depth, and the velocity that continuity gives through
the roof is `-div q`. Nothing crosses the roof exactly when `div (H³ ∇p) = 0`, which is the
equation of `Shallow`.
-/

open Laplacian
open scoped Gradient RealInnerProductSpace

/-- **The lubrication profile over the plane** at height `z`,
`u = -(z (H - z) / 2μ) ∇p`. -/
noncomputable def planarLubricationProfile (μ : ℝ) (p H : ℝ² → ℝ) (z : ℝ) (x : ℝ²) : ℝ² :=
  (-(z * (H x - z)) / (2 * μ)) • ∇ p x

/-- **The flux through the depth over the plane**, `q = -(H³ / 12μ) ∇p`. -/
noncomputable def planarLubricationFlux (μ : ℝ) (p H : ℝ² → ℝ) (x : ℝ²) : ℝ² :=
  (-(H x ^ 3) / (12 * μ)) • ∇ p x

variable {p H : ℝ² → ℝ} {y : ℝ²}

/-- The divergence of the profile at one height,
`-(z / 2μ) ⟪∇H, ∇p⟫ - (z (H - z) / 2μ) Δp`. -/
theorem div_planarLubricationProfile (differentiable_H : DifferentiableAt ℝ H y)
    (smooth_p : ContDiffAt ℝ 2 p y) (z : ℝ) :
    div (planarLubricationProfile μ p H z) y =
      -z / (2 * μ) * ⟪∇ H y, ∇ p y⟫ + -(z * (H y - z)) / (2 * μ) * Δ p y := by
  have shape : HasDerivAt (fun η : ℝ => -(z * (η - z)) / (2 * μ)) (-z / (2 * μ)) (H y) := by
    have inner : HasDerivAt (fun η : ℝ => z * (η - z)) (z * (1 - 0)) (H y) :=
      ((hasDerivAt_id' (H y)).sub (hasDerivAt_const (H y) z)).const_mul z
    exact (inner.neg.div_const (2 * μ)).congr_deriv (by ring)
  have rule := div_comp_smul (g := fun η : ℝ => -(z * (η - z)) / (2 * μ))
    (g' := fun _ => -z / (2 * μ)) (F := ∇ p) shape differentiable_H
    (differentiableAt_gradient smooth_p)
  rw [div_gradient smooth_p] at rule
  exact rule

/-- The divergence of the flux,
`-(3 H² / 12μ) ⟪∇H, ∇p⟫ - (H³ / 12μ) Δp`. -/
theorem div_planarLubricationFlux (differentiable_H : DifferentiableAt ℝ H y)
    (smooth_p : ContDiffAt ℝ 2 p y) :
    div (planarLubricationFlux μ p H) y =
      -(3 * H y ^ 2) / (12 * μ) * ⟪∇ H y, ∇ p y⟫ + -(H y ^ 3) / (12 * μ) * Δ p y := by
  have shape : HasDerivAt (fun η : ℝ => -(η ^ 3) / (12 * μ)) (-(3 * H y ^ 2) / (12 * μ)) (H y) := by
    have cube : HasDerivAt (fun η : ℝ => η ^ 3) (3 * H y ^ 2) (H y) := by
      simpa using hasDerivAt_pow 3 (H y)
    exact cube.neg.div_const (12 * μ)
  have rule := div_comp_smul (g := fun η : ℝ => -(η ^ 3) / (12 * μ))
    (g' := fun η => -(3 * η ^ 2) / (12 * μ)) (F := ∇ p) shape differentiable_H
    (differentiableAt_gradient smooth_p)
  rw [div_gradient smooth_p] at rule
  exact rule

/-- **What crosses the roof is what the flux loses, over the plane.** The velocity through the
roof that continuity gives from a closed floor is `-div q`. -/
theorem planar_roof_velocity (differentiable_H : DifferentiableAt ℝ H y)
    (smooth_p : ContDiffAt ℝ 2 p y) :
    -∫ z in (0 : ℝ)..(H y), div (planarLubricationProfile μ p H z) y =
      -div (planarLubricationFlux μ p H) y := by
  have linear : IntervalIntegrable
      (fun z : ℝ => (⟪∇ H y, ∇ p y⟫ + H y * Δ p y) * z) MeasureTheory.volume 0 (H y) :=
    (by fun_prop : Continuous fun z : ℝ => (⟪∇ H y, ∇ p y⟫ + H y * Δ p y) * z).intervalIntegrable
      _ _
  have square : IntervalIntegrable (fun z : ℝ => Δ p y * z ^ 2) MeasureTheory.volume 0 (H y) :=
    (by fun_prop : Continuous fun z : ℝ => Δ p y * z ^ 2).intervalIntegrable _ _
  have expanded : (fun z => div (planarLubricationProfile μ p H z) y) =
      fun z => -(1 / (2 * μ)) * ((⟪∇ H y, ∇ p y⟫ + H y * Δ p y) * z - Δ p y * z ^ 2) := by
    funext z
    rw [div_planarLubricationProfile differentiable_H smooth_p]
    ring
  rw [expanded, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub linear square,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow, div_planarLubricationFlux differentiable_H smooth_p]
  ring

/-- **The shallow equation is the condition that the roof is closed, over the plane.** Nothing
crosses the roof exactly when `div (H³ ∇p) = 0`. -/
theorem planar_roof_closed_iff (μ_ne_zero : μ ≠ 0) (differentiable_H : DifferentiableAt ℝ H y)
    (smooth_p : ContDiffAt ℝ 2 p y) :
    -∫ z in (0 : ℝ)..(H y), div (planarLubricationProfile μ p H z) y = 0 ↔
      div (fun x => H x ^ 3 • ∇ p x) y = 0 := by
  have shape : HasDerivAt (fun η : ℝ => η ^ 3) (3 * H y ^ 2) (H y) := by
    simpa using hasDerivAt_pow 3 (H y)
  have conductance := div_comp_smul (g := fun η : ℝ => η ^ 3) (g' := fun η => 3 * η ^ 2)
    (F := ∇ p) shape differentiable_H (differentiableAt_gradient smooth_p)
  rw [div_gradient smooth_p] at conductance
  rw [planar_roof_velocity differentiable_H smooth_p,
    div_planarLubricationFlux differentiable_H smooth_p, conductance]
  constructor
  · intro closed
    have scaled : (3 * H y ^ 2 * ⟪∇ H y, ∇ p y⟫ + H y ^ 3 * Δ p y) / (12 * μ) = 0 := by
      have rearranged : (3 * H y ^ 2 * ⟪∇ H y, ∇ p y⟫ + H y ^ 3 * Δ p y) / (12 * μ) =
          -(-(3 * H y ^ 2) / (12 * μ) * ⟪∇ H y, ∇ p y⟫ + -(H y ^ 3) / (12 * μ) * Δ p y) := by
        ring
      rw [rearranged, closed]
    rcases div_eq_zero_iff.mp scaled with numerator | denominator
    · exact numerator
    · exact absurd denominator (by positivity)
  · intro reynolds
    have rearranged : -(-(3 * H y ^ 2) / (12 * μ) * ⟪∇ H y, ∇ p y⟫ +
        -(H y ^ 3) / (12 * μ) * Δ p y) =
        (3 * H y ^ 2 * ⟪∇ H y, ∇ p y⟫ + H y ^ 3 * Δ p y) / (12 * μ) := by
      ring
    rw [rearranged, reynolds, zero_div]

end MicroSimulator

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_eq_sub_of_hasDerivAt -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp /- cosh, sinh -/

/-!
# Flow between two plates through a bed of cells

Fluid flows along a gap of height `H` between two plates, driven by a pressure that falls by `G`
per unit length, through cells that resist it with a uniform drag density `d = k²`. The
Stokes-Brinkman equations reduce to

  `μ (u''(y) - k² u(y)) = -G`,   `u(0) = u(H) = 0`,

and the solution is

  `u(y) = (G / (μ k²)) (1 - cosh(k (y - H/2)) / cosh(k H / 2))`.

Far from the plates, where the hyperbolic cosine is small beside its value at the plates, the
velocity is the plug `G / (μ k²)` of Darcy's law: the drag alone balances the pressure. Within a
distance of about `1/k` of each plate the velocity falls to zero. The profile is nowhere negative
and nowhere above the plug.

The flux through the depth is

  `∫₀ᴴ u = (G / (μ k²)) (H - 2 sinh(k H / 2) / (k cosh(k H / 2)))`.

The mobility `m₀ / (1 + H² d / 12)` of `Shallow` is a different closure for the same gap: it adds
the resistance of the plates and the resistance of the bed as resistances in series, where this
profile solves the two together.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-- **The Brinkman profile** between two plates,
`u(y) = (G / (μ k²)) (1 - cosh(k (y - H/2)) / cosh(k H / 2))`, for a drag density `k²`. -/
noncomputable def brinkmanChannel (G μ k H y : ℝ) : ℝ :=
  G / (μ * k ^ 2) * (1 - cosh (k * (y - H / 2)) / cosh (k * H / 2))

variable {G μ k H y : ℝ}

/-- The fluid does not slip at the lower plate. -/
theorem brinkmanChannel_zero : brinkmanChannel G μ k H 0 = 0 := by
  have at_plate : k * (0 - H / 2) = -(k * H / 2) := by ring
  have cosh_ne := (cosh_pos (k * H / 2)).ne'
  unfold brinkmanChannel
  rw [at_plate, cosh_neg, div_self cosh_ne, sub_self, mul_zero]

/-- The fluid does not slip at the upper plate. -/
theorem brinkmanChannel_height : brinkmanChannel G μ k H H = 0 := by
  have at_plate : k * (H - H / 2) = k * H / 2 := by ring
  have cosh_ne := (cosh_pos (k * H / 2)).ne'
  unfold brinkmanChannel
  rw [at_plate, div_self cosh_ne, sub_self, mul_zero]

/-- The slope of the profile,
`u'(y) = -(G / (μ k²)) k sinh(k (y - H/2)) / cosh(k H / 2)`. -/
theorem hasDerivAt_brinkmanChannel :
    HasDerivAt (brinkmanChannel G μ k H)
      (-(G / (μ * k ^ 2)) * (k * sinh (k * (y - H / 2)) / cosh (k * H / 2))) y := by
  have inner : HasDerivAt (fun y : ℝ => k * (y - H / 2)) (k * (1 - 0)) y :=
    ((hasDerivAt_id' y).sub (hasDerivAt_const y (H / 2))).const_mul k
  have ratio : HasDerivAt (fun y : ℝ => cosh (k * (y - H / 2)) / cosh (k * H / 2))
      (sinh (k * (y - H / 2)) * (k * (1 - 0)) / cosh (k * H / 2)) y :=
    inner.cosh.div_const _
  have profile := ((hasDerivAt_const y (1 : ℝ)).sub ratio).const_mul (G / (μ * k ^ 2))
  exact profile.congr_deriv (by ring)

/-- The curvature of the profile,
`u''(y) = -(G / μ) cosh(k (y - H/2)) / cosh(k H / 2)`. -/
theorem hasDerivAt_deriv_brinkmanChannel (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    HasDerivAt
      (fun y => -(G / (μ * k ^ 2)) * (k * sinh (k * (y - H / 2)) / cosh (k * H / 2)))
      (-(G / μ) * (cosh (k * (y - H / 2)) / cosh (k * H / 2))) y := by
  have inner : HasDerivAt (fun y : ℝ => k * (y - H / 2)) (k * (1 - 0)) y :=
    ((hasDerivAt_id' y).sub (hasDerivAt_const y (H / 2))).const_mul k
  have ratio : HasDerivAt (fun y : ℝ => k * sinh (k * (y - H / 2)) / cosh (k * H / 2))
      (k * (cosh (k * (y - H / 2)) * (k * (1 - 0))) / cosh (k * H / 2)) y :=
    (inner.sinh.const_mul k).div_const _
  refine (ratio.const_mul (-(G / (μ * k ^ 2)))).congr_deriv ?_
  field_simp
  ring

/-- **The balance of momentum**, `μ (u'' - k² u) = -G`: curvature and drag together balance the
pressure gradient. -/
theorem momentum_brinkmanChannel (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    μ * (-(G / μ) * (cosh (k * (y - H / 2)) / cosh (k * H / 2))
      - k ^ 2 * brinkmanChannel G μ k H y) = -G := by
  unfold brinkmanChannel
  field_simp
  ring

/-- **The profile is nowhere negative** between the plates. -/
theorem brinkmanChannel_nonneg (G_nonneg : 0 ≤ G) (μ_pos : 0 < μ) (k_ne_zero : k ≠ 0)
    (y_nonneg : 0 ≤ y) (y_le : y ≤ H) : 0 ≤ brinkmanChannel G μ k H y := by
  have cosh_pos' := cosh_pos (k * H / 2)
  have nearer : |k * (y - H / 2)| ≤ |k * H / 2| := by
    have halves : k * H / 2 = k * (H / 2) := by ring
    rw [halves, abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
    rw [abs_le, abs_of_nonneg (by linarith : 0 ≤ H / 2)]
    constructor <;> linarith
  have ratio_le : cosh (k * (y - H / 2)) / cosh (k * H / 2) ≤ 1 :=
    (div_le_one cosh_pos').mpr (cosh_le_cosh.mpr nearer)
  have plug_nonneg : 0 ≤ G / (μ * k ^ 2) := by positivity
  unfold brinkmanChannel
  exact mul_nonneg plug_nonneg (by linarith)

/-- **The profile is nowhere above the plug** of Darcy's law, `G / (μ k²)`. -/
theorem brinkmanChannel_le_plug (G_nonneg : 0 ≤ G) (μ_pos : 0 < μ) (k_ne_zero : k ≠ 0) :
    brinkmanChannel G μ k H y ≤ G / (μ * k ^ 2) := by
  have ratio_nonneg : 0 ≤ cosh (k * (y - H / 2)) / cosh (k * H / 2) :=
    div_nonneg (cosh_pos _).le (cosh_pos _).le
  have plug_nonneg : 0 ≤ G / (μ * k ^ 2) := by positivity
  unfold brinkmanChannel
  nlinarith

/-- **The flux through the depth**,
`∫₀ᴴ u = (G / (μ k²)) (H - 2 sinh(k H / 2) / (k cosh(k H / 2)))`. -/
theorem integral_brinkmanChannel (k_ne_zero : k ≠ 0) :
    ∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y =
      G / (μ * k ^ 2) * (H - 2 * sinh (k * H / 2) / (k * cosh (k * H / 2))) := by
  have cosh_ne := (cosh_pos (k * H / 2)).ne'
  have primitive : ∀ y ∈ Set.uIcc (0 : ℝ) H,
      HasDerivAt
        (fun y => G / (μ * k ^ 2) * (y - sinh (k * (y - H / 2)) / (k * cosh (k * H / 2))))
        (brinkmanChannel G μ k H y) y := by
    intro y _
    have inner : HasDerivAt (fun y : ℝ => k * (y - H / 2)) (k * (1 - 0)) y :=
      ((hasDerivAt_id' y).sub (hasDerivAt_const y (H / 2))).const_mul k
    have ratio : HasDerivAt (fun y : ℝ => sinh (k * (y - H / 2)) / (k * cosh (k * H / 2)))
        (cosh (k * (y - H / 2)) * (k * (1 - 0)) / (k * cosh (k * H / 2))) y :=
      inner.sinh.div_const _
    refine (((hasDerivAt_id' y).sub ratio).const_mul (G / (μ * k ^ 2))).congr_deriv ?_
    unfold brinkmanChannel
    field_simp
    ring
  have continuous_profile : Continuous (brinkmanChannel G μ k H) := by
    unfold brinkmanChannel
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt primitive
    (continuous_profile.intervalIntegrable _ _)]
  have at_upper : k * (H - H / 2) = k * H / 2 := by ring
  have at_lower : k * (0 - H / 2) = -(k * H / 2) := by ring
  rw [at_upper, at_lower, sinh_neg]
  field_simp
  ring

end MicroSimulator

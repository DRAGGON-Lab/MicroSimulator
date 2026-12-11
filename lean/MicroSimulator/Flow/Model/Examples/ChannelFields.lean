module

public import MicroSimulator.Flow.Model.Examples.BrinkmanChannel /- brinkmanChannel -/
public import MicroSimulator.Flow.Model.Examples.PlanePoiseuille /- planePoiseuille -/
public import MicroSimulator.Flow.Model.StokesBrinkman /- IsStokesBrinkman -/
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs /- iteratedDeriv -/

/-!
# The channel profiles as flows in space

`PlanePoiseuille` and `BrinkmanChannel` give profiles `g(z)` that solve the equation the
Stokes-Brinkman equations reduce to along a straight channel. This module shows that they solve
the equations themselves, as fields on `ℝ³`.

Take the channel along the first axis and the gap along the third. A *channel field* is the
velocity

  `u(x) = g(x₂) e₀`,

which points along the channel and depends only on the height, and the *channel pressure* falls
by `G` per unit length along the channel, `p(x) = -G x₀`. For such a field

  `Δu = g''(x₂) e₀`,   `div u = 0`,   `∇p = -G e₀`,

so the Stokes-Brinkman equations with a uniform drag density `d` hold exactly when
`μ (g'' - d g) = -G`, which is the equation of the profile. The fluid does not slip on the plates
`x₂ = 0` and `x₂ = H` because the profile vanishes there.

The Laplacian here is Mathlib's, the sum of the second derivatives along an orthonormal basis.
For a function of one coordinate only the derivative along that coordinate survives, which is
`laplacian_comp_coordinate`.
-/

@[expose] public section

open Laplacian
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

open Numerics

/-- **A coordinate** of `ℝ³`, as a continuous linear map. -/
noncomputable def coordinate (j : Fin 3) : ℝ³ →L[ℝ] ℝ :=
  EuclideanSpace.proj j

/-- **A channel field**, `u(x) = g(x₂) e₀`: a velocity along the first axis that depends only on
the third coordinate. -/
noncomputable def channelField (g : ℝ → ℝ) (x : ℝ³) : ℝ³ :=
  g (x 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- **The channel pressure**, `p(x) = -G x₀`, which falls by `G` per unit length. -/
def channelPressure (G : ℝ) (x : ℝ³) : ℝ :=
  -G * x 0

variable {g g' : ℝ → ℝ} {G μ k H : ℝ} {x : ℝ³}

/-- **The Laplacian of a function of one coordinate** is its second derivative. -/
theorem laplacian_comp_coordinate (smooth : ContDiff ℝ 2 g) (j : Fin 3) (x : ℝ³) :
    Δ (g ∘ coordinate j) x = iteratedDeriv 2 g (x j) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [(coordinate j).iteratedFDeriv_comp_right smooth x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp [Fin.prod_univ_two, coordinate, EuclideanSpace.basisFun_apply]

/-- The map that places a speed along the channel, `a ↦ a e₀`. -/
noncomputable def alongChannel : ℝ →L[ℝ] ℝ³ :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

/-- A channel field is its profile at the height, placed along the channel. -/
theorem channelField_eq : channelField g = alongChannel ∘ (g ∘ coordinate 2) := by
  funext x
  simp [channelField, alongChannel, coordinate]

/-- **The Laplacian of a channel field**, `Δu = g''(x₂) e₀`. -/
theorem laplacian_channelField (smooth : ContDiff ℝ 2 g) (x : ℝ³) :
    Δ (channelField g) x = iteratedDeriv 2 g (x 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have smooth_at : ContDiffAt ℝ 2 (g ∘ coordinate 2) x :=
    (smooth.comp (coordinate 2).contDiff).contDiffAt
  rw [channelField_eq, smooth_at.laplacian_CLM_comp_left, Function.comp_apply,
    laplacian_comp_coordinate smooth]
  simp [alongChannel]

/-- **A channel field has no divergence.** -/
theorem div_channelField (differentiable : HasDerivAt g (g' (x 2)) (x 2)) :
    div (channelField g) x = 0 := by
  have height : HasFDerivAt (g ∘ coordinate 2) (g' (x 2) • coordinate 2) x := by
    have inner : HasFDerivAt (coordinate 2) (coordinate 2) x := (coordinate 2).hasFDerivAt
    have outer : HasDerivAt g (g' (x 2)) (coordinate 2 x) := by
      simpa [coordinate] using differentiable
    exact outer.comp_hasFDerivAt x inner
  have field : HasFDerivAt (channelField g) (alongChannel ∘L (g' (x 2) • coordinate 2)) x := by
    rw [channelField_eq]
    exact alongChannel.hasFDerivAt.comp x height
  unfold div
  rw [field.fderiv]
  simp [alongChannel, coordinate, Fin.sum_univ_three]

/-- **The gradient of the channel pressure**, `∇p = -G e₀`. -/
theorem gradient_channelPressure (x : ℝ³) :
    ∇ (channelPressure G) x = -G • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have linear : HasFDerivAt (channelPressure G) ((-G) • coordinate 0) x := by
    have scaled := ((coordinate 0).hasFDerivAt (x := x)).const_smul (-G)
    exact scaled
  convert linear using 1
  ext v
  simp [coordinate, EuclideanSpace.inner_single_left]

/-- **A channel field solves the Stokes-Brinkman equations** with uniform drag density `d`,
wherever its profile solves `μ (g'' - d g) = -G`. -/
theorem channelField_isStokesBrinkman {d : ℝ} {Ω : Set ℝ³} (smooth : ContDiff ℝ 2 g)
    (differentiable : ∀ z, HasDerivAt g (g' z) z)
    (profile : ∀ x ∈ Ω, μ * (iteratedDeriv 2 g (x 2) - d * g (x 2)) = -G) :
    IsStokesBrinkman Ω μ (fun _ => d) 0 (channelField g) (channelPressure G) where
  momentum x x_in_Ω := by
    rw [laplacian_channelField smooth, gradient_channelPressure]
    have balance := profile x x_in_Ω
    simp only [channelField, Pi.zero_apply, add_zero]
    rw [← smul_assoc, ← sub_smul, ← smul_assoc, ← sub_smul, smul_eq_mul, smul_eq_mul, balance,
      sub_self, zero_smul]
  incompressible x _ := div_channelField (differentiable (x 2))

/-- The second derivative of the plane Poiseuille profile, `g'' = -G / μ`. -/
theorem iteratedDeriv_planePoiseuille (μ_ne_zero : μ ≠ 0) (z : ℝ) :
    iteratedDeriv 2 (planePoiseuille G μ H) z = -G / μ := by
  have first : deriv (planePoiseuille G μ H) = fun y => G / (2 * μ) * (H - 2 * y) :=
    funext fun y => hasDerivAt_planePoiseuille.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, first]
  exact (hasDerivAt_deriv_planePoiseuille μ_ne_zero).deriv

/-- **Plane Poiseuille flow solves the Stokes equations** in all of space, and so between the
plates. -/
theorem planePoiseuille_isStokes (μ_ne_zero : μ ≠ 0) (Ω : Set ℝ³) :
    IsStokesBrinkman Ω μ (fun _ => 0) 0 (channelField (planePoiseuille G μ H))
      (channelPressure G) := by
  have smooth : ContDiff ℝ 2 (planePoiseuille G μ H) := by
    unfold planePoiseuille
    fun_prop
  refine channelField_isStokesBrinkman smooth (fun z => hasDerivAt_planePoiseuille) ?_
  intro x _
  rw [iteratedDeriv_planePoiseuille μ_ne_zero]
  field_simp
  ring

/-- Plane Poiseuille flow does not slip on the lower plate. -/
theorem channelField_planePoiseuille_lower (at_plate : x 2 = 0) :
    channelField (planePoiseuille G μ H) x = 0 := by
  rw [channelField, at_plate, planePoiseuille_zero, zero_smul]

/-- Plane Poiseuille flow does not slip on the upper plate. -/
theorem channelField_planePoiseuille_upper (at_plate : x 2 = H) :
    channelField (planePoiseuille G μ H) x = 0 := by
  rw [channelField, at_plate, planePoiseuille_height, zero_smul]

/-- The second derivative of the Brinkman profile. -/
theorem iteratedDeriv_brinkmanChannel (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) (z : ℝ) :
    iteratedDeriv 2 (brinkmanChannel G μ k H) z =
      -(G / μ) * (Real.cosh (k * (z - H / 2)) / Real.cosh (k * H / 2)) := by
  have first : deriv (brinkmanChannel G μ k H) = fun y =>
      -(G / (μ * k ^ 2)) * (k * Real.sinh (k * (y - H / 2)) / Real.cosh (k * H / 2)) :=
    funext fun y => hasDerivAt_brinkmanChannel.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, first]
  exact (hasDerivAt_deriv_brinkmanChannel μ_ne_zero k_ne_zero).deriv

/-- **The Brinkman profile solves the Stokes-Brinkman equations** with the uniform drag density
`k²`. -/
theorem brinkmanChannel_isStokesBrinkman (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) (Ω : Set ℝ³) :
    IsStokesBrinkman Ω μ (fun _ => k ^ 2) 0 (channelField (brinkmanChannel G μ k H))
      (channelPressure G) := by
  have smooth : ContDiff ℝ 2 (brinkmanChannel G μ k H) := by
    unfold brinkmanChannel
    fun_prop
  refine channelField_isStokesBrinkman smooth (fun z => hasDerivAt_brinkmanChannel) ?_
  intro x _
  rw [iteratedDeriv_brinkmanChannel μ_ne_zero k_ne_zero]
  exact momentum_brinkmanChannel μ_ne_zero k_ne_zero

end MicroSimulator

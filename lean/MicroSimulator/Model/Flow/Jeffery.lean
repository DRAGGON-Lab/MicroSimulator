module

public import MicroSimulator.Notation /- ℝ³ -/
public import Mathlib.Analysis.InnerProductSpace.Adjoint /- G† -/

/-!
# Jeffery's equation

A rod in a flow turns with the fluid around it. Jeffery (1922) found the rate at which the axis
`p` of a spheroid turns in a flow whose velocity gradient is `G = ∇u`. Split the gradient into
its symmetric part, the *strain rate*, and its antisymmetric part, the *rotation rate*,

  `E = ½(G + Gᵀ)`,   `Ω = ½(G - Gᵀ)`.

Then

  `dp/dt = Ω p + λ (E p - ⟪p, E p⟫ p)`,   `λ = (a² - 1) / (a² + 1)`,

where `a` is the aspect ratio of the spheroid. A rod turns as the spheroid of its own aspect
ratio, `Rod.a`.

The first term turns the axis rigidly with the fluid. The second is the part of the strain
`E p` that is perpendicular to `p`, so it turns the axis toward the direction the fluid
stretches along. A sphere has `λ = 0` and turns rigidly; a long rod has `λ` near one and tumbles
in shear.

The rate is perpendicular to a unit axis, so the equation keeps `‖p‖ = 1`. A numerical step
that normalizes the axis after each substep therefore corrects the error of the step and
nothing else.

In Lean the gradient is a continuous linear map `G : ℝ³ →L[ℝ] ℝ³`, and its transpose is the
adjoint `G†`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint)

namespace MicroSimulator

variable (a : ℝ) (G : ℝ³ →L[ℝ] ℝ³) (p : ℝ³)

/-- **The strain rate**, `E = ½(G + Gᵀ)`, the symmetric part of the velocity gradient. -/
noncomputable def strainRate : ℝ³ →L[ℝ] ℝ³ :=
  (1 / 2 : ℝ) • (G + adjoint G)

/-- **The rotation rate**, `Ω = ½(G - Gᵀ)`, the antisymmetric part of the velocity gradient. -/
noncomputable def rotationRate : ℝ³ →L[ℝ] ℝ³ :=
  (1 / 2 : ℝ) • (G - adjoint G)

/-- **The shape factor** of a spheroid of aspect ratio `a`, `λ = (a² - 1) / (a² + 1)`. -/
noncomputable def shapeFactor : ℝ :=
  (a ^ 2 - 1) / (a ^ 2 + 1)

/-- **Jeffery's equation** (Jeffery 1922). The rate `dp/dt = Ω p + λ (E p - ⟪p, E p⟫ p)` at which
the axis `p` of a spheroid of aspect ratio `a` turns in a flow of velocity gradient `G`. -/
noncomputable def jefferyRate : ℝ³ :=
  rotationRate G p + shapeFactor a • (strainRate G p - ⟪p, strainRate G p⟫ • p)

variable {a G p}

/-- The rotation rate turns a vector perpendicular to itself, `⟪p, Ω p⟫ = 0`. -/
theorem inner_rotationRate_self : ⟪p, rotationRate G p⟫ = 0 := by
  have transpose : ⟪p, adjoint G p⟫ = ⟪p, G p⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  simp only [rotationRate, smul_apply, sub_apply,
    inner_smul_right, inner_sub_right, transpose]
  ring

/-- **Jeffery's rate is perpendicular to a unit axis**, so the equation keeps the axis a unit
vector. -/
theorem inner_jefferyRate_self (unit_p : ‖p‖ = 1) : ⟪p, jefferyRate a G p⟫ = 0 := by
  have inner_self : ⟪p, p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, unit_p, one_pow]
  simp only [jefferyRate, inner_add_right, inner_smul_right, inner_sub_right,
    inner_rotationRate_self, inner_self]
  ring

/-- **A sphere turns rigidly with the fluid.** -/
theorem jefferyRate_sphere : jefferyRate 1 G p = rotationRate G p := by
  simp [jefferyRate, shapeFactor]

end MicroSimulator

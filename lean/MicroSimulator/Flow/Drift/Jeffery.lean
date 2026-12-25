module

public import MicroSimulator.Foundations.Calculus /- ℝ³ -/
public import MicroSimulator.Foundations.Steady /- IsSteady -/
public import Mathlib.Analysis.InnerProductSpace.Adjoint /- G† -/
public import Mathlib.Analysis.InnerProductSpace.Calculus /- HasDerivAt.inner -/
public import Mathlib.Analysis.ODE.Gronwall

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

The rate is perpendicular to a unit axis, and more is true: for any vector `q`,

  `⟪q, dq/dt⟫ = λ ⟪q, E q⟫ (1 - ‖q‖²)`.

So along a solution the defect `1 - ‖p‖²` obeys a linear equation, `v' = -2λ ⟪p, E p⟫ v`, and a
defect that starts at zero stays at zero: a solution that starts as a unit vector is a unit
vector at every later time. The gradient may change in time, as it does along the path of a
cell that the flow carries; it need only change continuously. A numerical step that normalizes the
axis after each substep therefore corrects the error of the step and nothing else.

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

/-- **The rate along any vector**, `⟪q, dq/dt⟫ = λ ⟪q, E q⟫ (1 - ‖q‖²)`. -/
theorem inner_jefferyRate (q : ℝ³) :
    ⟪q, jefferyRate a G q⟫ = shapeFactor a * ⟪q, strainRate G q⟫ * (1 - ⟪q, q⟫) := by
  simp only [jefferyRate, inner_add_right, inner_smul_right, inner_sub_right,
    inner_rotationRate_self]
  ring

/-- In fluid whose velocity has no gradient nothing turns. -/
@[simp] theorem jefferyRate_zero (a : ℝ) (p : ℝ³) : jefferyRate a 0 p = 0 := by
  simp [jefferyRate, rotationRate, strainRate]

/-- The rate of strain is no larger than the gradient. -/
theorem norm_strainRate_le (G : ℝ³ →L[ℝ] ℝ³) : ‖strainRate G‖ ≤ ‖G‖ := by
  have adjoint_eq : ‖adjoint G‖ = ‖G‖ := LinearIsometryEquiv.norm_map _ _
  unfold strainRate
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le G (adjoint G)]

/-- The shape factor lies between minus one and one. -/
theorem abs_shapeFactor_le (a : ℝ) : |shapeFactor a| ≤ 1 := by
  unfold shapeFactor
  rw [abs_div, abs_of_pos (by positivity : 0 < a ^ 2 + 1)]
  refine div_le_one_of_le₀ (abs_le.mpr ⟨?_, ?_⟩) (by positivity) <;> nlinarith [sq_nonneg a]

/-- **Jeffery's rate has no jump** where the shape, the gradient, and the axis have none. -/
theorem _root_.MicroSimulator.IsSteady.jefferyRate {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {a : X → ℝ} {G : X → ℝ³ →L[ℝ] ℝ³} {p : X → ℝ³} (steady_a : IsSteady S a)
    (steady_G : IsSteady S G) (steady_p : IsSteady S p) :
    IsSteady S fun s => jefferyRate (a s) (G s) (p s) := by
  have adjoint_G : IsSteady S fun s => adjoint (G s) :=
    .of_le (steady_G.bounded.imp fun _ le s s_mem =>
      (LinearIsometryEquiv.norm_map (adjoint (𝕜 := ℝ) (E := ℝ³) (F := ℝ³)) (G s)).trans_le
        (le s s_mem)) steady_G zero_le_one fun s _ s' _ => by
      rw [← map_sub, one_mul]
      exact (LinearIsometryEquiv.norm_map (adjoint (𝕜 := ℝ) (E := ℝ³) (F := ℝ³)) _).le
  have apply {A : X → ℝ³ →L[ℝ] ℝ³} (steady_A : IsSteady S A) : IsSteady S fun s => A s (p s) :=
    .bilinear (fun (A : ℝ³ →L[ℝ] ℝ³) v => A v) (fun _ _ _ => rfl) (fun _ _ _ => map_sub _ _ _)
      (fun A v => A.le_opNorm v) steady_A steady_p
  have rotates := apply ((IsSteady.const (1 / 2 : ℝ)).smul (steady_G.sub adjoint_G))
  have strains := apply ((IsSteady.const (1 / 2 : ℝ)).smul (steady_G.add adjoint_G))
  have square := steady_a.mul steady_a
  have shape := (square.sub (.const 1)).mul ((square.add (.const 1)).inv one_pos fun s _ =>
    le_add_of_nonneg_left (mul_self_nonneg (a s)))
  unfold MicroSimulator.jefferyRate rotationRate strainRate shapeFactor
  simp only [sq, div_eq_mul_inv _ (_ + (1 : ℝ))]
  exact rotates.add (shape.smul (strains.sub ((steady_p.inner strains).smul steady_p)))

/-- The rate of strain depends continuously on the velocity gradient. -/
theorem continuous_strainRate {G : ℝ → ℝ³ →L[ℝ] ℝ³} (continuous_G : Continuous G) :
    Continuous fun t => strainRate (G t) := by
  unfold strainRate
  exact (continuous_G.add ((adjoint (𝕜 := ℝ) (E := ℝ³) (F := ℝ³)).continuous.comp
    continuous_G)).const_smul (1 / 2 : ℝ)

/-- **Jeffery's equation keeps the axis a unit vector.** A solution that starts as a unit vector
is one at every later time, in a flow whose velocity gradient along the cell's path changes
continuously in time. -/
theorem norm_eq_one_of_jeffery {G : ℝ → ℝ³ →L[ℝ] ℝ³} {p : ℝ → ℝ³} {start stop : ℝ}
    (continuous_G : Continuous G)
    (solves : ∀ t, HasDerivAt p (jefferyRate a (G t) (p t)) t) (unit_start : ‖p start‖ = 1) :
    ∀ t ∈ Set.Icc start stop, ‖p t‖ = 1 := by
  set v : ℝ → ℝ := fun t => 1 - ⟪p t, p t⟫ with v_def
  set κ : ℝ → ℝ := fun t => 2 * shapeFactor a * ⟪p t, strainRate (G t) (p t)⟫ with κ_def
  have continuous_p : Continuous p :=
    continuous_iff_continuousAt.mpr fun t => (solves t).continuousAt
  -- the defect obeys a linear equation
  have derivative : ∀ t, HasDerivAt v (-(κ t) * v t) t := by
    intro t
    have squared := (solves t).inner ℝ (solves t)
    have complement := (hasDerivAt_const t (1 : ℝ)).sub squared
    convert complement using 1
    simp only [κ_def, v_def, real_inner_comm (p t) (jefferyRate a (G t) (p t)), inner_jefferyRate]
    ring
  have continuous_κ : Continuous κ := by
    have strained : Continuous fun t => strainRate (G t) (p t) :=
      (continuous_strainRate continuous_G).clm_apply continuous_p
    simp only [κ_def]
    exact (continuous_const.mul (continuous_p.inner strained))
  obtain ⟨K, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_κ.continuousOn (s := Set.Icc start stop))
  have continuous_v : Continuous v := by
    simp only [v_def]
    fun_prop
  have defect_start : v start = 0 := by
    simp only [v_def, real_inner_self_eq_norm_sq, unit_start]
    norm_num
  -- a defect that starts at zero stays at zero
  have vanishes := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := v) (f' := fun t => -(κ t) * v t) (K := K) continuous_v.continuousOn
    (fun t _ => (derivative t).hasDerivWithinAt) defect_start
    (fun t t_in => by
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (bound t ⟨t_in.1, t_in.2.le⟩) (norm_nonneg _))
  intro t t_in
  have unit_square : ‖p t‖ ^ 2 = 1 := by
    have zero := vanishes t t_in
    simp only [v_def, real_inner_self_eq_norm_sq] at zero
    linarith
  have nonneg := norm_nonneg (p t)
  nlinarith

end MicroSimulator

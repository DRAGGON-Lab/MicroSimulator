module

public import MicroSimulator.Flow.Kernels.Drift.Rates.Spec /- Flow.Kernels.rates -/
public import MicroSimulator.Flow.Scheme.Drift /- driftOrientation, driftNormalized, midpointStep -/

/-!
# The drift rates of the specification are the drift of `Drift`

`Flow.Kernels.rates` specifies the drift rates over any arithmetic, as the kernels evaluate them,
component by component. `Drift` states the pieces of the drift over `ℝ`, on `ℝ³`, and proves what
each is relied on for: the turning rate is Jeffery's (Jeffery 1922), the shape factor lies in
`[0, 1)`, a midpoint substep is exact to second order, a normalized vector is a unit vector, and
the angular velocity `p × ṗ` turns a unit axis at a rate across it.

This module joins the two. A vector of the specification is a point of `ℝ³` by its components,
`Vec.toE`. The gradient the kernel forms from its three columns is any continuous linear map
whose value at the `k`th unit vector is the `k`th column, `IsGradient`. Over `ℝ`, with
`Real.sqrt` for the root:

* the shape factor is `driftShapeFactor` of the rod's length and radius;
* the normalization is `driftNormalized`;
* the turning rate is `driftOrientation` of the gradient, and so, with the shape factor of an
  aspect ratio, Jeffery's rate `jefferyRate`;
* the midpoint is half a step along the velocity at the start, so a whole step at the velocity the
  kernel returns is the midpoint substep `midpointStep` of the sampled velocity;
* the angular velocity is the cross product of the axis with the turning rate at the midpoint, the
  rate of Jeffery at the midpoint's axis, which is the start's axis normalized after half a step
  at Jeffery's rate.

So the theorems of `Drift` and `Jeffery` hold of the specification the kernels are tested
against. The sampling of the velocity, by `Interpolation`, is taken as it is: the theorems here
hold for whatever the samples are.
-/

@[expose] public section

open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint)
open Matrix

namespace MicroSimulator

open Numerics

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **A vector of the specification as a point of `ℝ³`.** -/
noncomputable def _root_.MicroSimulator.Flow.Kernels.Vec.toE (v : Vec ℝ) : ℝ³ :=
  WithLp.toLp 2 ![v.x, v.y, v.z]

/-- **A point of `ℝ³` as a vector of the specification.** -/
noncomputable def ofE (x : ℝ³) : Vec ℝ := ⟨x 0, x 1, x 2⟩

/-- A point is read back from its vector. -/
theorem toE_ofE (x : ℝ³) : (ofE x).toE = x := by
  ext i
  fin_cases i <;> rfl

/-- The components of a point are the vector's. -/
theorem toE_apply (v : Vec ℝ) (i : Fin 3) : v.toE i = v.get i := by
  fin_cases i <;> rfl

/-- **The gradient of three columns**: a linear map whose value at the `k`th unit vector is the
`k`th column. -/
def IsGradient (G : ℝ³ →L[ℝ] ℝ³) (g : Vec (Vec ℝ)) : Prop :=
  ∀ k, G (EuclideanSpace.single k 1) = (g.get k).toE

/-- **The shape factor of the specification** is that of `Drift`. -/
theorem shapeFactor_eq (L r : ℝ) : Flow.Kernels.shapeFactor L r = driftShapeFactor L r := by
  simp only [Flow.Kernels.shapeFactor, driftShapeFactor, one_add_one_eq_two, sq]

/-- The dot product of a vector with itself is the square of its length. -/
theorem dot_self_eq (v : Vec ℝ) : dot v v = ‖v.toE‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [dot, Vec.toE, sq]

/-- **The normalization of the specification** is `driftNormalized`. -/
theorem normalized_eq (v : Vec ℝ) : (normalized Real.sqrt v).toE = driftNormalized v.toE := by
  have length : Real.sqrt (dot v v) = ‖v.toE‖ := by
    rw [dot_self_eq, Real.sqrt_sq (norm_nonneg _)]
  unfold normalized driftNormalized
  simp only [length]
  split_ifs
  · ext i
    fin_cases i <;> simp [vscale, Vec.toE, mul_comm]
  · ext i
    fin_cases i <;> rfl

/-- A point is the sum of its components along the unit vectors. -/
private theorem toE_eq_sum (a : Vec ℝ) :
    a.toE = a.x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      a.y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      a.z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Vec.toE]

variable {G : ℝ³ →L[ℝ] ℝ³} {g : Vec (Vec ℝ)}

/-- The gradient times an axis is `along`, the columns weighted by the axis's components. -/
private theorem apply_toE (gradient : IsGradient G g) (a : Vec ℝ) :
    G a.toE = a.x • g.x.toE + a.y • g.y.toE + a.z • g.z.toE := by
  rw [toE_eq_sum, map_add, map_add, map_smul, map_smul, map_smul, gradient 0, gradient 1,
    gradient 2]
  rfl

/-- The transpose of the gradient times an axis is `across`, the dot products of the columns with
the axis. -/
private theorem adjoint_apply_toE (gradient : IsGradient G g) (a : Vec ℝ) (i : Fin 3) :
    adjoint G a.toE i = dot (g.get i) a := by
  have component : adjoint G a.toE i = ⟪EuclideanSpace.single i (1 : ℝ), adjoint G a.toE⟫ := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [component, ContinuousLinearMap.adjoint_inner_right, gradient i]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    toE_apply]
  simp only [dot, Vec.get]
  fin_cases i <;> simp <;> ring

/-- **The turning rate of the specification** is `driftOrientation` of the gradient. -/
theorem turning_eq (gradient : IsGradient G g) (a : Vec ℝ) (shape : ℝ) :
    (turning g a shape).toE = driftOrientation shape G a.toE := by
  have across : adjoint G a.toE = (⟨dot g.x a, dot g.y a, dot g.z a⟩ : Vec ℝ).toE := by
    ext i
    rw [adjoint_apply_toE gradient a i]
    fin_cases i <;> rfl
  rw [driftOrientation, apply_toE gradient a, across]
  ext i
  fin_cases i <;>
  · simp [turning, vadd, vsub, vscale, dot, Vec.toE, Engine.half, PiLp.inner_apply,
      Fin.sum_univ_three]
    ring

/-- **With the shape factor of an aspect ratio, the turning rate is Jeffery's.** -/
theorem turning_eq_jefferyRate (gradient : IsGradient G g) (a : Vec ℝ) (aspect : ℝ) :
    (turning g a (MicroSimulator.shapeFactor aspect)).toE = jefferyRate aspect G a.toE := by
  rw [turning_eq gradient, ← driftOrientation_eq_jefferyRate]

/-- **The cross product of the specification** is Mathlib's. -/
theorem cross_get (a b : Vec ℝ) : (cross a b).get = a.get ⨯₃ b.get := by
  ext i
  fin_cases i <;> simp [cross, Vec.get, cross_apply]

variable (floor : ℝ → ℕ) (data : DriftData ℝ) (solid : Engine.SiteField data.shape Bool)
  (faces : Engine.FaceField data.shape ℝ)

/-- **The sampled velocity** as a field on `ℝ³`. -/
noncomputable def velocityField : ℝ³ → ℝ³ :=
  fun x => (sample floor data solid faces (ofE x)).toE

/-- **The midpoint is half a step** along the velocity at the start. -/
theorem midpoint_toE (position : Vec ℝ) (begin : Derivative ℝ) :
    (Flow.Kernels.midpoint data position begin).toE =
      position.toE + (data.dt / 2) • begin.velocity.toE := by
  ext i
  fin_cases i <;> simp [Flow.Kernels.midpoint, vadd, vscale, Vec.toE, Engine.half] <;> ring

/-- **The rates of a free cell whose midpoint axis has a direction.** -/
theorem rates_of_free (position direction : Vec ℝ) (L r : ℝ)
    (direction_at_midpoint : ¬ dot (midDirection data Real.sqrt direction
      (start floor data solid faces position direction L r))
      (midDirection data Real.sqrt direction
      (start floor data solid faces position direction L r)) = 0) :
    rates floor data solid faces Real.sqrt false position direction L r =
      let begin := start floor data solid faces position direction L r
      let middle := derivative floor data solid faces (Flow.Kernels.midpoint data position begin)
        (midDirection data Real.sqrt direction begin) (Flow.Kernels.shapeFactor L r) true
      ⟨middle.velocity, cross direction middle.orientation, driftOk⟩ := by
  simp only [rates, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, direction_at_midpoint]

/-- **A step at the velocity the kernel returns is a midpoint substep.** For a free cell whose
axis at the midpoint has a direction, the center moved by the step at the returned velocity is
the midpoint substep of `Drift` in the sampled velocity. -/
theorem step_eq_midpointStep (position direction : Vec ℝ) (L r : ℝ)
    (direction_at_midpoint : ¬ dot (midDirection data Real.sqrt direction
      (start floor data solid faces position direction L r))
      (midDirection data Real.sqrt direction
      (start floor data solid faces position direction L r)) = 0) :
    position.toE + data.dt •
        (rates floor data solid faces Real.sqrt false position direction L r).velocity.toE =
      midpointStep (velocityField floor data solid faces) data.dt position.toE := by
  rw [rates_of_free floor data solid faces position direction L r direction_at_midpoint]
  have point : ofE (position.toE + (data.dt / 2) •
      (sample floor data solid faces (ofE position.toE)).toE) =
      Flow.Kernels.midpoint data position
        (start floor data solid faces position direction L r) := by
    have shift := midpoint_toE data position (start floor data solid faces position direction L r)
    have back : ofE position.toE = position := rfl
    rw [back]
    exact (congrArg ofE shift).symm
  simp only [midpointStep, velocityField, point]
  rfl

/-- **The angular velocity is the axis crossed with Jeffery's rate at the midpoint.** Where the
gradient at the start has the columns `g₀` and that at the midpoint `g₁`, the angular velocity of
a free cell is `p × J₁(p_mid)`, with `p_mid` the normalized `p + (dt/2) J₀(p)`, `J` Jeffery's rate
of the rod's aspect ratio. -/
theorem angular_eq_cross_jefferyRate (position direction : Vec ℝ) (L r : ℝ)
    {G₀ G₁ : ℝ³ →L[ℝ] ℝ³}
    (start_gradient : IsGradient G₀ ⟨gradientColumn floor data solid faces position 0,
      gradientColumn floor data solid faces position 1,
      gradientColumn floor data solid faces position 2⟩)
    (middle_gradient : IsGradient G₁
      (let begin := start floor data solid faces position direction L r
      ⟨gradientColumn floor data solid faces (Flow.Kernels.midpoint data position begin) 0,
        gradientColumn floor data solid faces (Flow.Kernels.midpoint data position begin) 1,
        gradientColumn floor data solid faces (Flow.Kernels.midpoint data position begin) 2⟩))
    (direction_at_midpoint : ¬ dot (midDirection data Real.sqrt direction
      (start floor data solid faces position direction L r))
      (midDirection data Real.sqrt direction
      (start floor data solid faces position direction L r)) = 0) :
    (rates floor data solid faces Real.sqrt false position direction L r).angular.get =
      direction.get ⨯₃ (jefferyRate ((L + 2 * r) / (2 * r)) G₁
        (driftNormalized (direction.toE + (data.dt / 2) •
          jefferyRate ((L + 2 * r) / (2 * r)) G₀ direction.toE))).ofLp := by
  rw [rates_of_free floor data solid faces position direction L r direction_at_midpoint]
  have shape : Flow.Kernels.shapeFactor L r =
      MicroSimulator.shapeFactor ((L + 2 * r) / (2 * r)) := by
    rw [shapeFactor_eq, driftShapeFactor_eq]
  have begin_rate : (start floor data solid faces position direction L r).orientation.toE =
      jefferyRate ((L + 2 * r) / (2 * r)) G₀ direction.toE := by
    rw [← turning_eq_jefferyRate start_gradient, ← shape]
    rfl
  have axis : (midDirection data Real.sqrt direction
      (start floor data solid faces position direction L r)).toE =
      driftNormalized (direction.toE + (data.dt / 2) •
        jefferyRate ((L + 2 * r) / (2 * r)) G₀ direction.toE) := by
    rw [midDirection, normalized_eq, ← begin_rate]
    congr 1
    ext i
    fin_cases i <;> simp [vadd, vscale, Vec.toE, Engine.half] <;> ring
  simp only [cross_get]
  congr 1
  rw [← axis, ← turning_eq_jefferyRate middle_gradient, ← shape]
  ext i
  rw [toE_apply]
  rfl

end Flow.Kernels

end MicroSimulator

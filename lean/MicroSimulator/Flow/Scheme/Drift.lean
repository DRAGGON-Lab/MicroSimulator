module

public import MicroSimulator.Flow.Model.Jeffery /- jefferyRate, shapeFactor -/
public import Mathlib.LinearAlgebra.CrossProduct /- a ⨯₃ b -/

/-!
# The drift of a free cell

A cell that nothing holds is carried by the flow. Its center `x` moves with the fluid's velocity
`u`, and its axis `p` turns by Jeffery's equation (Jeffery 1922), stated in `Jeffery`,

  `dx/dt = u(x)`,   `dp/dt = Ω p + λ (E p - ⟪p, E p⟫ p)`.

The kernel advances both by midpoint substeps and normalizes the axis after each. This module
states the pieces of that kernel and proves what each is relied on for.

*The turning rate.* The kernel holds the velocity gradient `G` as its three columns, the
derivatives of the velocity along the three axes. From them it forms

  `along = G p`,   `across = Gᵀ p`,

then the strain `½(along + across) = E p` and the spin `½(along - across) = Ω p`, and returns

  `spin + λ (strain - ⟪p, strain⟫ p)`.

That is `driftOrientation`, and it is Jeffery's rate. The gradient is a central difference of
interpolated velocities; here it is taken as given, a continuous linear map `G`, whose transpose
is the adjoint. `Interpolation` covers the sampling.

*The shape factor.* A rod of centerline `L` and radius `r` turns as the spheroid of aspect ratio
`a = (L + 2r) / 2r`, its whole length over its width, so the kernel gives it

  `λ = (a² - 1) / (a² + 1)`.

The aspect ratio of a rod is at least one, so `λ` lies in `[0, 1)`: it is zero for a sphere, which
turns rigidly with the fluid, and it never reaches one.

*The midpoint substep.* A substep of length `h` samples the velocity at the point half a substep
along the velocity at the start, and moves by the whole substep at that velocity,

  `x ↦ x + h u(x + (h / 2) u(x))`.

In a uniform flow this is the exact motion. In a flow that varies linearly, `u(y) = A y + c`, it
is

  `x + h (A x + c) + (h² / 2) A (A x + c)`,

the exact motion to second order in `h`. A substep moves the point by exactly `|h|` times the
speed at the midpoint. The kernel halves a substep until that product is within its limit, a
quarter of the smallest grid spacing with a tolerance of one part in a thousand, so the distance a
cell moves in a substep is bounded by the quantity the kernel tests.

*The normalized axis.* After each substep the kernel divides the axis by its length, and returns
zero for a vector with no direction, which it then reports as an error. A vector that has a
direction normalizes to a unit vector. By `norm_eq_one_of_jeffery` the exact axis stays a unit
vector, so the normalization corrects the error of the substep and nothing else.

*The angular velocity.* Where the contact solve needs the free motion of a cell as a rigid
motion, the kernel reports the angular velocity `p ⨯ d` for an axis `p` turning at the rate `d`.
For a unit axis and a rate perpendicular to it, the rotation at that angular velocity turns the
axis at exactly `d`,

  `(p ⨯ d) ⨯ p = d`.

Jeffery's rate is perpendicular to the unit axis it is evaluated at, by `inner_jefferyRate_self`.
The kernel crosses the axis at the start of the step with the rate at the midpoint axis, which
is perpendicular to the midpoint axis and not to the start one, so what it reports turns the
start axis at the part of `d` across it, `d - ⟪p, d⟫ p`. The cross product is Mathlib's, on
`Fin 3 → ℝ`, as in `ContactNormal`.

Over `ℝ` the kernel's guards against lengths that are not finite have no counterpart, and
`driftNormalized` keeps only the test that the length is positive.

The engine computes these in `drift_normalized`, `drift_derivative`, `drift_shape_factor`,
`flow_drift_rates_cell`, and `flow_drift_advance_cell`, in `cpp/cpu/kernels/flow_drift.hpp`,
`cpp/cuda/kernels/flow_drift.cuh`, and `cpp/metal/kernels/flow_drift.metal`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint)
open Matrix

namespace MicroSimulator

open Numerics

/-- **The rate at which the drift kernel turns an axis**, from `along = G p` and
`across = Gᵀ p`: the spin plus the shape factor times the strain across the axis. -/
noncomputable def driftOrientation (shape : ℝ) (G : ℝ³ →L[ℝ] ℝ³) (p : ℝ³) : ℝ³ :=
  (1 / 2 : ℝ) • (G p - adjoint G p)
    + shape • ((1 / 2 : ℝ) • (G p + adjoint G p) - ⟪p, (1 / 2 : ℝ) • (G p + adjoint G p)⟫ • p)

/-- **The shape factor the drift kernel gives a rod** of centerline `L` and radius `r`. -/
noncomputable def driftShapeFactor (L r : ℝ) : ℝ :=
  (((L + 2 * r) / (2 * r)) ^ 2 - 1) / (((L + 2 * r) / (2 * r)) ^ 2 + 1)

/-- **One midpoint substep** of a point carried by the velocity field `u`. -/
noncomputable def midpointStep {E : Type*} [AddCommGroup E] [Module ℝ E] (u : E → E) (h : ℝ)
    (x : E) : E :=
  x + h • u (x + (h / 2) • u x)

/-- **The unit vector along `v`**, or zero where `v` has no direction. -/
noncomputable def driftNormalized (v : ℝ³) : ℝ³ :=
  if 0 < ‖v‖ then (‖v‖)⁻¹ • v else 0

/-- The kernel's turning rate is Jeffery's. -/
theorem driftOrientation_eq_jefferyRate (a : ℝ) (G : ℝ³ →L[ℝ] ℝ³) (p : ℝ³) :
    driftOrientation (shapeFactor a) G p = jefferyRate a G p := by
  have strain : strainRate G p = (1 / 2 : ℝ) • (G p + adjoint G p) := rfl
  have spin : rotationRate G p = (1 / 2 : ℝ) • (G p - adjoint G p) := rfl
  rw [driftOrientation, jefferyRate, strain, spin]

/-- The kernel's shape factor is that of the spheroid of the rod's aspect ratio. -/
theorem driftShapeFactor_eq (L r : ℝ) :
    driftShapeFactor L r = shapeFactor ((L + 2 * r) / (2 * r)) :=
  rfl

/-- The shape factor of a rod lies in `[0, 1)`. -/
theorem driftShapeFactor_mem {L r : ℝ} (L_nonneg : 0 ≤ L) (r_pos : 0 < r) :
    0 ≤ driftShapeFactor L r ∧ driftShapeFactor L r < 1 := by
  have aspect_ge_one : 1 ≤ (L + 2 * r) / (2 * r) := by
    rw [one_le_div (by positivity)]
    linarith
  have square_ge_one : 1 ≤ ((L + 2 * r) / (2 * r)) ^ 2 := one_le_pow₀ aspect_ge_one
  unfold driftShapeFactor
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

/-- A sphere has no shape factor. -/
theorem driftShapeFactor_sphere {r : ℝ} (r_pos : 0 < r) : driftShapeFactor 0 r = 0 := by
  have aspect_one : (0 + 2 * r) / (2 * r) = 1 := by
    rw [zero_add]
    exact div_self (by positivity)
  rw [driftShapeFactor, aspect_one]
  norm_num

/-- In a uniform flow a midpoint substep is exact. -/
theorem midpointStep_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) (h : ℝ) (x : E) :
    midpointStep (fun _ => c) h x = x + h • c :=
  rfl

/-- In a flow that varies linearly a midpoint substep is the exact motion to second order. -/
theorem midpointStep_affine {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E →ₗ[ℝ] E) (c : E)
    (h : ℝ) (x : E) :
    midpointStep (fun y => A y + c) h x = x + h • (A x + c) + (h ^ 2 / 2) • A (A x + c) := by
  simp only [midpointStep, map_add, map_smul]
  module

/-- A substep moves a point by its length times the speed at the midpoint. -/
theorem norm_midpointStep_sub (u : ℝ³ → ℝ³) (h : ℝ) (x : ℝ³) :
    ‖midpointStep u h x - x‖ = |h| * ‖u (x + (h / 2) • u x)‖ := by
  rw [midpointStep, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

/-- A normalized vector that has a direction is a unit vector. -/
theorem norm_driftNormalized {v : ℝ³} (v_ne_zero : v ≠ 0) : ‖driftNormalized v‖ = 1 := by
  have length_pos : 0 < ‖v‖ := norm_pos_iff.mpr v_ne_zero
  rw [driftNormalized, ite_eq_left length_pos, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ length_pos.ne'

/-- A vector with no direction normalizes to zero. -/
theorem driftNormalized_zero : driftNormalized 0 = 0 := by
  simp [driftNormalized]

/-- A unit axis `p` turning at a rate `d` across it rotates at the angular velocity `p ⨯ d`:
that rotation turns the axis at `d`. -/
theorem cross_cross_self_of_perp {p d : Fin 3 → ℝ} (unit_p : p ⬝ᵥ p = 1) (perp : p ⬝ᵥ d = 0) :
    (p ⨯₃ d) ⨯₃ p = d := by
  simp only [dotProduct, Fin.sum_univ_three] at unit_p perp
  ext i
  fin_cases i
  · simp only [cross_apply, Fin.isValue, Fin.zero_eta, cons_val_one, cons_val_zero, cons_val]
    linear_combination d 0 * unit_p - p 0 * perp
  · simp only [cross_apply, Fin.isValue, Fin.mk_one, cons_val_one, cons_val_zero, cons_val]
    linear_combination d 1 * unit_p - p 1 * perp
  · simp only [cross_apply, Fin.isValue, Fin.reduceFinMk, cons_val_one, cons_val_zero, cons_val]
    linear_combination d 2 * unit_p - p 2 * perp

end MicroSimulator

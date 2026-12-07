# The drift step

**Kind:** proof. **Size:** medium.

## Claim

A cell that nothing holds is carried by the flow: its center moves with the fluid's velocity and its axis turns by Jeffery's equation. The drift kernel advances both by midpoint substeps, each short enough that the cell moves less than a stated distance and turns less than a stated angle, and normalizes the axis after each.

This package states the pieces of that kernel and proves what each is relied on for: the turning rate it computes is Jeffery's; its shape factor is that of the spheroid of the rod's aspect ratio, and lies in `[0, 1)`; a midpoint substep is exact in a uniform flow and correct to second order in a flow that varies linearly; a substep moves a point by its length times the midpoint speed, which is what the kernel's step limit bounds; the normalized axis is a unit vector; and the angular velocity `p ⨯ d` the kernel reports is the rotation that turns a unit axis `p` at the rate `d`.

## Engine source

`drift_normalized`, `drift_derivative`, `drift_shape_factor`, `flow_drift_rates_cell`, and `flow_drift_advance_cell`, in

* `cpp/cpu/kernels/flow_drift.hpp`
* `cpp/cuda/kernels/flow_drift.cuh`
* `cpp/metal/kernels/flow_drift.metal`

In `drift_derivative`, `gradient[k]` is the derivative of the velocity along axis `k`, so `along` is `G p` and `across` is `Gᵀ p` for the velocity gradient `G`. The velocity gradient itself is a central difference of interpolated velocities; this package takes `G` as given. `Interpolation` covers the sampling.

## Statement

The module `MicroSimulator/Scheme/Drift.lean`. Every `sorry` is to be replaced by a proof, the title docstring is to be written out as STYLE.md asks, and nothing else in a signature changes.

```lean
module

public import MicroSimulator.Model.Flow.Jeffery /- jefferyRate, shapeFactor -/
public import Mathlib.LinearAlgebra.CrossProduct /- a ⨯₃ b -/

/-! # The drift of a free cell -/

@[expose] public section

open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint)
open Matrix

namespace MicroSimulator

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
  sorry

/-- The kernel's shape factor is that of the spheroid of the rod's aspect ratio. -/
theorem driftShapeFactor_eq (L r : ℝ) :
    driftShapeFactor L r = shapeFactor ((L + 2 * r) / (2 * r)) := by
  sorry

/-- The shape factor of a rod lies in `[0, 1)`. -/
theorem driftShapeFactor_mem {L r : ℝ} (L_nonneg : 0 ≤ L) (r_pos : 0 < r) :
    0 ≤ driftShapeFactor L r ∧ driftShapeFactor L r < 1 := by
  sorry

/-- A sphere has no shape factor. -/
theorem driftShapeFactor_sphere {r : ℝ} (r_pos : 0 < r) : driftShapeFactor 0 r = 0 := by
  sorry

/-- In a uniform flow a midpoint substep is exact. -/
theorem midpointStep_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) (h : ℝ) (x : E) :
    midpointStep (fun _ => c) h x = x + h • c := by
  sorry

/-- In a flow that varies linearly a midpoint substep is the exact motion to second order. -/
theorem midpointStep_affine {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E →ₗ[ℝ] E) (c : E)
    (h : ℝ) (x : E) :
    midpointStep (fun y => A y + c) h x = x + h • (A x + c) + (h ^ 2 / 2) • A (A x + c) := by
  sorry

/-- A substep moves a point by its length times the speed at the midpoint. -/
theorem norm_midpointStep_sub (u : ℝ³ → ℝ³) (h : ℝ) (x : ℝ³) :
    ‖midpointStep u h x - x‖ = |h| * ‖u (x + (h / 2) • u x)‖ := by
  sorry

/-- A normalized vector that has a direction is a unit vector. -/
theorem norm_driftNormalized {v : ℝ³} (v_ne_zero : v ≠ 0) : ‖driftNormalized v‖ = 1 := by
  sorry

/-- A vector with no direction normalizes to zero. -/
theorem driftNormalized_zero : driftNormalized 0 = 0 := by
  sorry

/-- A unit axis `p` turning at a rate `d` across it rotates at the angular velocity `p ⨯ d`:
that rotation turns the axis at `d`. -/
theorem cross_cross_self_of_perp {p d : Fin 3 → ℝ} (unit_p : p ⬝ᵥ p = 1) (perp : p ⬝ᵥ d = 0) :
    (p ⨯₃ d) ⨯₃ p = d := by
  sorry

end MicroSimulator
```

## Acceptance

The file `MicroSimulatorTest/Drift.lean`, verbatim:

```lean
import MicroSimulator.Scheme.Drift

/-!
# Use of the drift step

Each statement about the drift kernel, at the type the roadmap gave it.
-/

open MicroSimulator Matrix
open scoped RealInnerProductSpace

example (a : ℝ) (G : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    driftOrientation (shapeFactor a) G p = jefferyRate a G p :=
  driftOrientation_eq_jefferyRate a G p

example (L r : ℝ) : driftShapeFactor L r = shapeFactor ((L + 2 * r) / (2 * r)) :=
  driftShapeFactor_eq L r

example {L r : ℝ} (L_nonneg : 0 ≤ L) (r_pos : 0 < r) :
    0 ≤ driftShapeFactor L r ∧ driftShapeFactor L r < 1 :=
  driftShapeFactor_mem L_nonneg r_pos

example {r : ℝ} (r_pos : 0 < r) : driftShapeFactor 0 r = 0 :=
  driftShapeFactor_sphere r_pos

example {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) (h : ℝ) (x : E) :
    midpointStep (fun _ => c) h x = x + h • c :=
  midpointStep_const c h x

example {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E →ₗ[ℝ] E) (c : E) (h : ℝ) (x : E) :
    midpointStep (fun y => A y + c) h x = x + h • (A x + c) + (h ^ 2 / 2) • A (A x + c) :=
  midpointStep_affine A c h x

example (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖midpointStep u h x - x‖ = |h| * ‖u (x + (h / 2) • u x)‖ :=
  norm_midpointStep_sub u h x

example {v : EuclideanSpace ℝ (Fin 3)} (v_ne_zero : v ≠ 0) : ‖driftNormalized v‖ = 1 :=
  norm_driftNormalized v_ne_zero

example : driftNormalized 0 = 0 :=
  driftNormalized_zero

example {p d : Fin 3 → ℝ} (unit_p : p ⬝ᵥ p = 1) (perp : p ⬝ᵥ d = 0) : (p ⨯₃ d) ⨯₃ p = d :=
  cross_cross_self_of_perp unit_p perp
```

## Builds on

* `Model/Flow/Jeffery`: `strainRate`, `rotationRate`, `shapeFactor`, `jefferyRate`, and `inner_jefferyRate_self`, which is why the turning rate of a unit axis is perpendicular to it.
* `Scheme/Contact/ContactNormal` uses the same cross product, `⨯₃`, with `cross_apply`.

## Approach

* `driftOrientation_eq_jefferyRate`: unfold both sides; `strainRate G p` and `rotationRate G p` are `(1/2) • (G p ± G† p)` by the application of a sum and a scalar multiple of continuous linear maps.
* The shape factor: `driftShapeFactor_eq` is by definition. For the bounds, the aspect ratio `(L + 2r) / (2r)` is at least one.
* `midpointStep_affine`: `A` is linear, so `A (x + (h/2) • (A x + c))` expands; `module` should close it.
* `norm_midpointStep_sub`: `norm_smul`.
* `cross_cross_self_of_perp`: by coordinates, with `cross_apply` and `Fin.sum_univ_three`; the three components follow from the two hypotheses by `linear_combination`.

## Owns

* `MicroSimulator/Scheme/Drift.lean`
* `MicroSimulatorTest/Drift.lean`

## Risk

Low. The one place a definition could be wrong is `driftOrientation` against `drift_derivative`: check the order of the indices of `gradient` in the kernel on all three backends before proving, and report it if `along` and `across` are exchanged.

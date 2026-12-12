import MicroSimulator.Flow.Scheme.Drift

/-!
# Use of the drift step

Each statement about the drift kernel, at the type the roadmap gave it.
-/

open MicroSimulator Numerics Matrix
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

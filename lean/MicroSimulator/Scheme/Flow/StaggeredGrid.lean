module

public import Mathlib.Algebra.Order.Star.Real /- the order of ℝ, for positive matrices -/
public import Mathlib.LinearAlgebra.Matrix.PosDef /- Matrix.PosDef -/
public import Mathlib.Order.Filter.Extr /- IsMinOn -/

/-!
# The flow system on a staggered grid

The resolved flow solver holds one velocity on each face of the grid and one pressure at each
site. Its unknowns are a face field `u` and a site field `p`, and it solves the block system

  `A u + G p = f`,   `D u = 0`.

Here `A` is the *momentum operator*: the viscous stencil of each face, the drag of the cells and
of any porous region, the walls, and, in a step with inertia, the fluid's inertia over the step.
`D` is the *divergence*, which sums what the faces of a site carry out of it, and
`G = -Dᵀ` is the *gradient*. The forcing `f` holds the pressures of the ports and the force of
the cells.

Two facts about the operators carry everything in this module. The momentum operator is
symmetric and positive definite. And the gradient is the negative transpose of the divergence,

  `p · D u = -(G p) · u`,

so the pressure does no work on a field that has no divergence.

## What the system determines

*The velocity is unique.* If two flows have the same forcing, their difference `e` has no
divergence and satisfies `A e + G q = 0`, so `e · A e = -(G q) · e = 0`, and `e = 0`.

*The pressure is unique up to what the gradient annihilates.* With the velocities equal, the two
gradients are equal. A pocket of fluid that no open face reaches has a pressure free to within a
constant, and nothing else is free.

*The flow minimizes the dissipation.* Among fields with no divergence, the flow is the one
minimizer of

  `½ u · A u - f · u`,

because for such a field `v` the difference from the flow's value is `½ (v - u) · A (v - u)`.
So what a solve converges to does not depend on the iteration that reaches it.

## Ports

The system is linear, so flows of one grid add, and the flow for any port pressures is a
combination of the flows for each port held alone at unit pressure. For forcings `b_j` with flows
`u_j`, the *conductance* `b_j · u_k`, the flux through port `j` when port `k` is held at unit
pressure, equals `u_j · A u_k`. The conductances are therefore symmetric, and their quadratic
form is not negative: holding port `k` drives through port `j` what holding port `j` drives
through port `k`. This is what makes the small dense system that turns stated speeds into port
pressures a symmetric one.

## Inertia

A fluid step of length `Δt` adds `σ = ρ / (μ Δt)`, times the weight its time difference gives
the new velocity, to every face of the momentum operator. The operator stays symmetric and
positive definite for every `σ ≥ 0`, so a step with inertia is the same kind of solve at any
step length, and `σ = 0` is the Stokes solve.

The engine assembles the system in `cpp/core/flow_resolved_system.hpp`, and its tests check the
adjointness of `D` and `G` and the symmetry and positivity of `A`.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-- **The flow system of a staggered grid.** Faces indexed by `φ` hold velocities and sites
indexed by `ι` hold pressures. -/
structure StaggeredGrid (φ ι : Type*) [Fintype φ] [Fintype ι] where
  /-- `A`, the momentum operator: viscosity, drag, walls, and inertia on the faces -/
  A : Matrix φ φ ℝ
  /-- `D`, the divergence: what the faces of each site carry out of it -/
  D : Matrix ι φ ℝ
  /-- the momentum operator is symmetric and positive definite -/
  posDef_A : A.PosDef

namespace StaggeredGrid

variable {φ ι : Type*} [Fintype φ] [Fintype ι] (grid : StaggeredGrid φ ι)

/-- **The gradient**, `G = -Dᵀ`. -/
def G : Matrix φ ι ℝ :=
  -grid.Dᵀ

/-- **Flows.** A face field `u` and a site field `p` with `A u + G p = f` and `D u = 0`. -/
structure IsFlow (f u : φ → ℝ) (p : ι → ℝ) : Prop where
  /-- the balance of momentum on every face -/
  momentum : grid.A *ᵥ u + grid.G *ᵥ p = f
  /-- no site gains or loses volume -/
  incompressible : grid.D *ᵥ u = 0

/-- **The dissipation functional**, `½ u · A u - f · u`. -/
noncomputable def dissipation (f u : φ → ℝ) : ℝ :=
  1 / 2 * (u ⬝ᵥ grid.A *ᵥ u) - f ⬝ᵥ u

variable {grid} {f f' u u' v : φ → ℝ} {p p' : ι → ℝ}

/-- **The gradient is the negative transpose of the divergence**, `p · D u = -(G p) · u`. -/
theorem dotProduct_G (p : ι → ℝ) (u : φ → ℝ) :
    p ⬝ᵥ grid.D *ᵥ u = -(grid.G *ᵥ p ⬝ᵥ u) := by
  rw [G, neg_mulVec, mulVec_transpose, neg_dotProduct, neg_neg, dotProduct_mulVec]

/-- **The pressure does no work on a field with no divergence.** -/
theorem G_dotProduct_eq_zero (p : ι → ℝ) (no_divergence : grid.D *ᵥ v = 0) :
    grid.G *ᵥ p ⬝ᵥ v = 0 := by
  have work := dotProduct_G (grid := grid) p v
  rw [no_divergence, dotProduct_zero] at work
  linarith

/-- The momentum operator is symmetric. -/
theorem transpose_A : grid.Aᵀ = grid.A := by
  have hermitian := grid.posDef_A.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hermitian

/-- The momentum operator acts symmetrically, `x · A y = y · A x`. -/
theorem dotProduct_A_comm (x y : φ → ℝ) : x ⬝ᵥ grid.A *ᵥ y = y ⬝ᵥ grid.A *ᵥ x := by
  rw [dotProduct_mulVec, ← vecMul_transpose, grid.transpose_A, dotProduct_comm]

/-- The momentum operator is positive: `0 < x · A x` for `x ≠ 0`. -/
theorem dotProduct_A_pos {x : φ → ℝ} (x_ne_zero : x ≠ 0) : 0 < x ⬝ᵥ grid.A *ᵥ x := by
  have positive := grid.posDef_A.dotProduct_mulVec_pos x_ne_zero
  simpa only [star_trivial] using positive

/-- The momentum operator is not negative: `0 ≤ x · A x`. -/
theorem dotProduct_A_nonneg (x : φ → ℝ) : 0 ≤ x ⬝ᵥ grid.A *ᵥ x := by
  by_cases x_zero : x = 0
  · rw [x_zero, mulVec_zero, dotProduct_zero]
  · exact (grid.dotProduct_A_pos x_zero).le

/-- **The forcing works on a field with no divergence as the flow's momentum does**,
`f · v = (A u) · v`. -/
theorem IsFlow.dotProduct_forcing (flow : grid.IsFlow f u p) (no_divergence : grid.D *ᵥ v = 0) :
    f ⬝ᵥ v = grid.A *ᵥ u ⬝ᵥ v := by
  rw [← flow.momentum, add_dotProduct, G_dotProduct_eq_zero p no_divergence, add_zero]

/-- **Flows add.** -/
theorem IsFlow.add (flow : grid.IsFlow f u p) (flow' : grid.IsFlow f' u' p') :
    grid.IsFlow (f + f') (u + u') (p + p') where
  momentum := by
    rw [mulVec_add, mulVec_add, ← flow.momentum, ← flow'.momentum]
    abel
  incompressible := by
    rw [mulVec_add, flow.incompressible, flow'.incompressible, add_zero]

/-- **Flows scale.** -/
theorem IsFlow.smul (flow : grid.IsFlow f u p) (a : ℝ) : grid.IsFlow (a • f) (a • u) (a • p) where
  momentum := by
    rw [mulVec_smul, mulVec_smul, ← smul_add, flow.momentum]
  incompressible := by
    rw [mulVec_smul, flow.incompressible, smul_zero]

/-- **The forcing determines the velocity.** Two flows of one forcing have the same velocity. -/
theorem IsFlow.u_unique (flow : grid.IsFlow f u p) (flow' : grid.IsFlow f u' p') : u = u' := by
  have difference := flow.add (flow'.smul (-1))
  have no_forcing : f + (-1 : ℝ) • f = 0 := by module
  rw [no_forcing] at difference
  have no_work := difference.dotProduct_forcing difference.incompressible
  rw [zero_dotProduct, dotProduct_comm] at no_work
  have vanishes : u + (-1 : ℝ) • u' = 0 := by
    by_contra nonzero
    have positive := grid.dotProduct_A_pos nonzero
    linarith
  have equal : u - u' = 0 := by
    rw [← vanishes]
    module
  exact sub_eq_zero.mp equal

/-- **The forcing determines the pressure up to what the gradient annihilates.** Two flows of one
forcing have the same pressure gradient. -/
theorem IsFlow.G_p_unique (flow : grid.IsFlow f u p) (flow' : grid.IsFlow f u' p') :
    grid.G *ᵥ p = grid.G *ᵥ p' := by
  have same_velocity := flow.u_unique flow'
  have momentum := flow.momentum
  have momentum' := flow'.momentum
  rw [← same_velocity] at momentum'
  have equal : grid.A *ᵥ u + grid.G *ᵥ p = grid.A *ᵥ u + grid.G *ᵥ p' := by
    rw [momentum, momentum']
  exact add_left_cancel equal

/-- **The dissipation of a field with no divergence** exceeds the flow's by
`½ (v - u) · A (v - u)`. -/
theorem IsFlow.dissipation_sub (flow : grid.IsFlow f u p) (no_divergence : grid.D *ᵥ v = 0) :
    grid.dissipation f v - grid.dissipation f u = 1 / 2 * ((v - u) ⬝ᵥ grid.A *ᵥ (v - u)) := by
  have work_v := flow.dotProduct_forcing no_divergence
  have work_u := flow.dotProduct_forcing flow.incompressible
  have symmetric := grid.dotProduct_A_comm u v
  rw [dotProduct_comm] at work_v work_u
  unfold dissipation
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [dotProduct_comm f v, dotProduct_comm f u, work_v, work_u]
  have flipped_v : grid.A *ᵥ u ⬝ᵥ v = v ⬝ᵥ grid.A *ᵥ u := dotProduct_comm _ _
  have flipped_u : grid.A *ᵥ u ⬝ᵥ u = u ⬝ᵥ grid.A *ᵥ u := dotProduct_comm _ _
  linarith

/-- **The flow minimizes the dissipation** among fields with no divergence. -/
theorem IsFlow.isMinOn_dissipation (flow : grid.IsFlow f u p) :
    IsMinOn (grid.dissipation f) {v | grid.D *ᵥ v = 0} u := by
  rw [isMinOn_iff]
  intro v no_divergence
  have difference := flow.dissipation_sub no_divergence
  have nonneg := grid.dotProduct_A_nonneg (v - u)
  linarith

/-- **Only the flow minimizes the dissipation.** A field with no divergence that dissipates no
more than the flow is the flow's velocity. -/
theorem IsFlow.eq_of_dissipation_le (flow : grid.IsFlow f u p) (no_divergence : grid.D *ᵥ v = 0)
    (no_more : grid.dissipation f v ≤ grid.dissipation f u) : v = u := by
  have difference := flow.dissipation_sub no_divergence
  have vanishes : v - u = 0 := by
    by_contra nonzero
    have positive := grid.dotProduct_A_pos nonzero
    linarith
  exact sub_eq_zero.mp vanishes

section Ports

variable {κ : Type*} {b : κ → φ → ℝ} {us : κ → φ → ℝ} {ps : κ → ι → ℝ}

/-- **A conductance is the momentum operator between two flows**, `b_j · u_k = u_j · A u_k`. -/
theorem conductance_eq (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (j k : κ) :
    b j ⬝ᵥ us k = us j ⬝ᵥ grid.A *ᵥ us k := by
  rw [(flows j).dotProduct_forcing (flows k).incompressible, dotProduct_comm,
    grid.dotProduct_A_comm]

/-- **Ports are reciprocal.** Holding port `k` drives through port `j` what holding port `j`
drives through port `k`. -/
theorem conductance_symm (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (j k : κ) :
    b j ⬝ᵥ us k = b k ⬝ᵥ us j := by
  rw [conductance_eq flows j k, conductance_eq flows k j, grid.dotProduct_A_comm]

/-- **The conductances are positive semidefinite**, `0 ≤ Σ_j Σ_k x_j (b_j · u_k) x_k`. -/
theorem conductance_nonneg [Fintype κ] (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (x : κ → ℝ) :
    0 ≤ ∑ j, ∑ k, x j * (b j ⬝ᵥ us k) * x k := by
  set w : φ → ℝ := ∑ j, x j • us j with w_def
  have as_form : ∑ j, ∑ k, x j * (b j ⬝ᵥ us k) * x k = w ⬝ᵥ grid.A *ᵥ w := by
    have inner : ∀ j, ∑ k, x j * (b j ⬝ᵥ us k) * x k = x j * (us j ⬝ᵥ grid.A *ᵥ w) := by
      intro j
      rw [grid.dotProduct_A_comm (us j) w, w_def, sum_dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_dotProduct, smul_eq_mul, conductance_eq flows j k, grid.dotProduct_A_comm]
      ring
    rw [Finset.sum_congr rfl fun j _ => inner j]
    nth_rewrite 2 [w_def]
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_dotProduct, smul_eq_mul]
  rw [as_form]
  exact grid.dotProduct_A_nonneg w

end Ports

/-- **Inertia keeps the momentum operator positive definite.** Adding `σ ≥ 0` to every face
leaves a system of the same kind. -/
def withInertia [DecidableEq φ] (σ : ℝ) (σ_nonneg : 0 ≤ σ) : StaggeredGrid φ ι where
  A := grid.A + σ • (1 : Matrix φ φ ℝ)
  D := grid.D
  posDef_A := grid.posDef_A.add_posSemidef (PosSemidef.one.smul σ_nonneg)

/-- **A fluid of no density takes the Stokes solve.** -/
theorem withInertia_zero [DecidableEq φ] : (grid.withInertia 0 le_rfl).A = grid.A := by
  simp [withInertia]

end StaggeredGrid

end MicroSimulator

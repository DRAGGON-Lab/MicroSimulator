module

public import Numerics.Solve.Descent /- energy, residual, exactStep -/

/-!
# Preconditioned conjugate gradients

`Descent` shows that a step of the exact length along any direction never raises the energy
`E(x) = ½ x · A x - b · x` of a symmetric positive system, and that the exact length along `p`
from `x` is `(p · r) / (p · A p)` with `r = b - A x`. The conjugate-gradient kernels do not
compute that quotient. They are *preconditioned*: a map `M⁻¹` stands in for the inverse of the
operator, and with `z = M⁻¹ r` the preconditioned residual and `ρ = r · z`, a step is

  `α = ρ / (p · A p)`,  `x ← x + α p`,  `r ← r - α A p`,  `z ← M⁻¹ r`,  `β = ρ' / ρ`,
  `p ← z + β p`,  `ρ ← ρ'`,

where `ρ'` is the product of the new residual with the new preconditioned residual. The
residual is updated and never recomputed from `x`, and `ρ` is carried from one step to the next
and never recomputed against `p`. The iteration starts from `r = b - A x`, `z = M⁻¹ r`, `p = z`,
and `ρ = r · z`.

This module states the iteration as the kernels run it, `pcgStart` and `pcgStep` over a
`PcgState`, and proves that the length it computes is the exact one.

* *What a state carries is what it says.* A state is *consistent* when `r` is the residual of
  `x`, `ρ` is `r · z`, and the direction meets the residual in `ρ`,

    `p · r = ρ`.

  The start is consistent, because there `p = z`.

* *A step keeps the state consistent.* The new residual is `b - A (x + α p) = r - α A p`. It is
  perpendicular to the direction taken,

    `p · r' = p · r - α (p · A p) = ρ - ρ = 0`,

  which needs only that the curvature `p · A p` is not zero. The new direction then meets the
  new residual in

    `(z' + β p) · r' = z' · r' = ρ'`.

  Nothing is asked of the preconditioner: it may be a diagonal, a multigrid cycle, or a map
  that is not linear, and `A` need not be symmetric for this.

* *Each step is the exact step of `Descent`.* In a consistent state `ρ / (p · A p)` is
  `exactStep A b x p`, so for a symmetric `A` and a positive curvature a step never raises the
  energy, and neither does any number of steps.

The kernels stop a solve whose curvature is not positive or not finite; over the reals that is
the hypothesis `0 < p · A p`. They also stop once the residual is small enough, and then take
no further step; a state here is one from which a step is taken. How fast the iteration
converges, and the conjugacy of its directions, which needs a symmetric linear preconditioner,
are not proved here.

The engine takes this step in `preconditioned_conjugate_gradient`, in
`cpp/core/conjugate_gradient.hpp`, over the vector operations that `conjugate_gradient`, in
`cpp/cpu/cpu_flow.cpp`, supplies. On the devices a step is the kernels `flow_pcg_step_length`,
`flow_pcg_step`, `flow_pcg_step_weight`, and `flow_pcg_turn`, in this order with the
preconditioner between the second and the third, in `cpp/metal/kernels/flow.metal` and
`cpp/cuda/kernels/flow.cu`; `flow_pcg_initialize` and `flow_pcg_begin` there start it. Every
solve starts from `x = 0`, where the residual is `b`.
-/

@[expose] public section

open Matrix

namespace Numerics

variable {n : Type*} [Fintype n]

/-- **What the iteration carries from one step to the next**: the iterate `x`, its residual
`r`, the preconditioned residual `z`, the direction `p`, and `ρ = r · z`. -/
structure PcgState (n : Type*) where
  /-- the iterate -/
  x : n → ℝ
  /-- the residual of the iterate -/
  r : n → ℝ
  /-- the preconditioned residual -/
  z : n → ℝ
  /-- the direction of the next step -/
  p : n → ℝ
  /-- the product of the residual with the preconditioned residual -/
  ρ : ℝ

/-- **The state the iteration starts from** at `x`, with the preconditioner `precondition`. -/
def pcgStart (A : Matrix n n ℝ) (b : n → ℝ) (precondition : (n → ℝ) → n → ℝ) (x : n → ℝ) :
    PcgState n where
  x := x
  r := b - A *ᵥ x
  z := precondition (b - A *ᵥ x)
  p := precondition (b - A *ᵥ x)
  ρ := (b - A *ᵥ x) ⬝ᵥ precondition (b - A *ᵥ x)

/-- **One step of the iteration.** The length is `α = ρ / (p · A p)`; the iterate moves by
`α p` and the residual by `-α A p`; the new direction is the new preconditioned residual plus
`β = ρ' / ρ` times the old direction. -/
noncomputable def pcgStep (A : Matrix n n ℝ) (precondition : (n → ℝ) → n → ℝ) (s : PcgState n) :
    PcgState n where
  x := s.x + (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • s.p
  r := s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p
  z := precondition (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p)
  p := precondition (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p)
    + (((s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p) ⬝ᵥ
        precondition (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p)) / s.ρ) • s.p
  ρ := (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p) ⬝ᵥ
    precondition (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p)

/-- **A state the iteration can be in.** What it carries is what it says: `r` is the residual
of `x`, `ρ` is `r · z`, and the direction meets the residual in `ρ`. -/
structure PcgState.IsConsistent (A : Matrix n n ℝ) (b : n → ℝ) (s : PcgState n) : Prop where
  /-- `r` is the residual of `x` -/
  residual_eq : s.r = b - A *ᵥ s.x
  /-- `ρ` is the product of the residual with the preconditioned residual -/
  ρ_eq : s.ρ = s.r ⬝ᵥ s.z
  /-- the direction meets the residual in `ρ` -/
  aligned : s.p ⬝ᵥ s.r = s.ρ

variable {A : Matrix n n ℝ} {b : n → ℝ} {precondition : (n → ℝ) → n → ℝ} {s : PcgState n}

/-- The iteration starts in a state it can be in. -/
theorem pcgStart_isConsistent (x : n → ℝ) :
    (pcgStart A b precondition x).IsConsistent A b where
  residual_eq := rfl
  ρ_eq := rfl
  aligned := dotProduct_comm _ _

/-- **After a step the residual is perpendicular to the direction taken.** -/
theorem dotProduct_r_pcgStep (curved : s.p ⬝ᵥ A *ᵥ s.p ≠ 0) (consistent : s.IsConsistent A b) :
    s.p ⬝ᵥ (pcgStep A precondition s).r = 0 := by
  change s.p ⬝ᵥ (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p) = 0
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, consistent.aligned,
    div_mul_cancel₀ _ curved, sub_self]

/-- **A step keeps the state one the iteration can be in**, whatever the preconditioner. -/
theorem pcgStep_isConsistent (curved : s.p ⬝ᵥ A *ᵥ s.p ≠ 0) (consistent : s.IsConsistent A b) :
    (pcgStep A precondition s).IsConsistent A b where
  residual_eq := by
    change s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p =
      b - A *ᵥ (s.x + (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • s.p)
    rw [mulVec_add, mulVec_smul, consistent.residual_eq, sub_add_eq_sub_sub]
  ρ_eq := rfl
  aligned := by
    have perpendicular : s.p ⬝ᵥ (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p) = 0 :=
      dotProduct_r_pcgStep (precondition := precondition) curved consistent
    change (precondition (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p)
      + (((s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p) ⬝ᵥ
          precondition (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p)) / s.ρ) • s.p) ⬝ᵥ
        (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p) =
      (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p) ⬝ᵥ
        precondition (s.r - (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • A *ᵥ s.p)
    rw [add_dotProduct, smul_dotProduct, perpendicular, smul_zero, add_zero, dotProduct_comm]

/-- **The step length the iteration computes is the exact one** along its direction. -/
theorem pcgStep_length_eq_exactStep (consistent : s.IsConsistent A b) :
    s.ρ / (s.p ⬝ᵥ A *ᵥ s.p) = exactStep A b s.x s.p := by
  rw [exactStep, residual, ← consistent.residual_eq, consistent.aligned]

/-- **A step never raises the energy**, whatever the preconditioner. -/
theorem energy_pcgStep_le (symmetric : Aᵀ = A) (curved : 0 < s.p ⬝ᵥ A *ᵥ s.p)
    (consistent : s.IsConsistent A b) :
    energy A b (pcgStep A precondition s).x ≤ energy A b s.x := by
  change energy A b (s.x + (s.ρ / (s.p ⬝ᵥ A *ᵥ s.p)) • s.p) ≤ energy A b s.x
  rw [pcgStep_length_eq_exactStep consistent]
  exact energy_exactStep_le symmetric curved

/-- **Every state along the iteration is one it can be in**, while the curvature along the
directions taken so far does not vanish. -/
theorem iterate_pcgStep_isConsistent (consistent : s.IsConsistent A b) (k : ℕ)
    (curved : ∀ j < k, ((pcgStep A precondition)^[j] s).p ⬝ᵥ
      A *ᵥ ((pcgStep A precondition)^[j] s).p ≠ 0) :
    ((pcgStep A precondition)^[k] s).IsConsistent A b := by
  induction k with
  | zero => exact consistent
  | succ k so_far =>
    rw [Function.iterate_succ_apply']
    exact pcgStep_isConsistent (curved k (Nat.lt_succ_self k))
      (so_far fun j j_lt => curved j (Nat.lt_succ_of_lt j_lt))

/-- **No energy rises along the iteration** while the curvature along the directions taken so far
is positive, which the engine checks before it takes a step. Nothing is asked of the directions
after them: the iteration of a system it has solved has no direction left to take. -/
theorem energy_iterate_pcgStep_le (symmetric : Aᵀ = A) (consistent : s.IsConsistent A b) (k : ℕ)
    (curved : ∀ j < k, 0 < ((pcgStep A precondition)^[j] s).p ⬝ᵥ
      A *ᵥ ((pcgStep A precondition)^[j] s).p) :
    energy A b ((pcgStep A precondition)^[k] s).x ≤ energy A b s.x := by
  induction k with
  | zero => exact le_rfl
  | succ k so_far =>
    have consistent_at_k := iterate_pcgStep_isConsistent consistent k
      fun j j_lt => (curved j (Nat.lt_succ_of_lt j_lt)).ne'
    rw [Function.iterate_succ_apply']
    exact (energy_pcgStep_le symmetric (curved k (Nat.lt_succ_self k)) consistent_at_k).trans
      (so_far fun j j_lt => curved j (Nat.lt_succ_of_lt j_lt))

end Numerics

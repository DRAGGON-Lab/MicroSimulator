# Preconditioned conjugate gradients

**Kind:** proof. **Size:** medium.

## Claim

`Scheme/Solve/Descent` proves that a step of the exact length along any direction never raises the energy of a symmetric positive system, and that its length is `(p · r) / (p · A p)`. The conjugate-gradient kernels do not compute that quotient. They are preconditioned: with `z` the preconditioned residual and `ρ = r · z`, a step is

  `α = ρ / (p · A p)`,  `x ← x + α p`,  `r ← r - α A p`,  `z ← M⁻¹ r`,  `β = ρ' / ρ`,  `p ← z + β p`,

and `ρ` is carried from one step to the next, never recomputed against `p`.

The two lengths are the same, by an induction over the steps that the library does not state: after a step the residual is perpendicular to the direction just taken, so the next direction `z + β p` meets the new residual in exactly `r · z`. This package states the iteration as the kernels run it and proves that invariant, so that each step is the exact step of `Descent` and the energy never rises, with any preconditioner at all: a diagonal, a multigrid cycle, or one that is not even linear.

## Engine source

* `preconditioned_conjugate_gradient`, in `cpp/core/conjugate_gradient.hpp`
* `flow_pcg_step_length`, `flow_pcg_step`, `flow_pcg_step_weight`, and `flow_pcg_turn`, in `cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`

Read all three and check that the state and the order of the updates are the module's. The kernels stop on a curvature that is not positive or not finite; over the reals that is the hypothesis `0 < p · A p`.

## Statement

The module `MicroSimulator/Scheme/Solve/PreconditionedGradients.lean`. Every `sorry` is to be replaced by a proof, the title docstring is to be written out as STYLE.md asks, and nothing else in a signature changes.

```lean
module

public import MicroSimulator.Scheme.Solve.Descent /- energy, residual, exactStep -/

/-! # Preconditioned conjugate gradients -/

@[expose] public section

open Matrix

namespace MicroSimulator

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
    (pcgStart A b precondition x).IsConsistent A b := by
  sorry

/-- **A step keeps the state one the iteration can be in**, whatever the preconditioner. -/
theorem pcgStep_isConsistent (curved : s.p ⬝ᵥ A *ᵥ s.p ≠ 0) (consistent : s.IsConsistent A b) :
    (pcgStep A precondition s).IsConsistent A b := by
  sorry

/-- **The step length the iteration computes is the exact one** along its direction. -/
theorem pcgStep_length_eq_exactStep (consistent : s.IsConsistent A b) :
    s.ρ / (s.p ⬝ᵥ A *ᵥ s.p) = exactStep A b s.x s.p := by
  sorry

/-- **After a step the residual is perpendicular to the direction taken.** -/
theorem dotProduct_r_pcgStep (curved : s.p ⬝ᵥ A *ᵥ s.p ≠ 0) (consistent : s.IsConsistent A b) :
    s.p ⬝ᵥ (pcgStep A precondition s).r = 0 := by
  sorry

/-- **A step never raises the energy**, whatever the preconditioner. -/
theorem energy_pcgStep_le (symmetric : Aᵀ = A) (curved : 0 < s.p ⬝ᵥ A *ᵥ s.p)
    (consistent : s.IsConsistent A b) :
    energy A b (pcgStep A precondition s).x ≤ energy A b s.x := by
  sorry

/-- **No energy rises along the iteration.** -/
theorem energy_iterate_pcgStep_le (symmetric : Aᵀ = A)
    (curved : ∀ k, 0 < ((pcgStep A precondition)^[k] s).p ⬝ᵥ
      A *ᵥ ((pcgStep A precondition)^[k] s).p)
    (consistent : s.IsConsistent A b) (k : ℕ) :
    energy A b ((pcgStep A precondition)^[k] s).x ≤ energy A b s.x := by
  sorry

end MicroSimulator
```

## Acceptance

The file `MicroSimulatorTest/PreconditionedGradients.lean`, verbatim:

```lean
import MicroSimulator.Scheme.Solve.PreconditionedGradients

/-!
# Use of preconditioned conjugate gradients

Each statement about the iteration, at the type the roadmap gave it.
-/

open MicroSimulator Matrix

variable {n : Type*} [Fintype n] {A : Matrix n n ℝ} {b : n → ℝ}
  {precondition : (n → ℝ) → n → ℝ} {s : PcgState n}

example (x : n → ℝ) : (pcgStart A b precondition x).IsConsistent A b :=
  pcgStart_isConsistent x

example (curved : s.p ⬝ᵥ A *ᵥ s.p ≠ 0) (consistent : s.IsConsistent A b) :
    (pcgStep A precondition s).IsConsistent A b :=
  pcgStep_isConsistent curved consistent

example (consistent : s.IsConsistent A b) :
    s.ρ / (s.p ⬝ᵥ A *ᵥ s.p) = exactStep A b s.x s.p :=
  pcgStep_length_eq_exactStep consistent

example (curved : s.p ⬝ᵥ A *ᵥ s.p ≠ 0) (consistent : s.IsConsistent A b) :
    s.p ⬝ᵥ (pcgStep A precondition s).r = 0 :=
  dotProduct_r_pcgStep curved consistent

example (symmetric : Aᵀ = A) (curved : 0 < s.p ⬝ᵥ A *ᵥ s.p)
    (consistent : s.IsConsistent A b) :
    energy A b (pcgStep A precondition s).x ≤ energy A b s.x :=
  energy_pcgStep_le symmetric curved consistent

example (symmetric : Aᵀ = A)
    (curved : ∀ k, 0 < ((pcgStep A precondition)^[k] s).p ⬝ᵥ
      A *ᵥ ((pcgStep A precondition)^[k] s).p)
    (consistent : s.IsConsistent A b) (k : ℕ) :
    energy A b ((pcgStep A precondition)^[k] s).x ≤ energy A b s.x :=
  energy_iterate_pcgStep_le symmetric curved consistent k
```

## Builds on

`Scheme/Solve/Descent`: `energy`, `residual`, `exactStep`, `energy_exactStep_le`, `dotProduct_residual_exactStep`, `dotProduct_mulVec_comm`.

## Approach

* `pcgStep_isConsistent`: the residual is `b - A (x + α p) = r - α A p`. For `aligned`, `p · r' = p · r - α (p · A p) = ρ - ρ = 0`, which needs the curvature not to vanish, and then `(z' + β p) · r' = z' · r' = ρ'`.
* `pcgStep_length_eq_exactStep`: `residual A b s.x` is `s.r` and `s.p · s.r` is `s.ρ`.
* `energy_pcgStep_le`: rewrite the length with the previous theorem and apply `energy_exactStep_le`.
* `energy_iterate_pcgStep_le`: induction, with consistency carried along by `pcgStep_isConsistent`; state the invariant and the energy bound together.

The definitions repeat the new residual where a `let` would name it, so that the fields unfold by `rfl`. A private abbreviation for it in the proofs is fine.

## Owns

* `MicroSimulator/Scheme/Solve/PreconditionedGradients.lean`
* `MicroSimulatorTest/PreconditionedGradients.lean`

## Risk

Low for the proofs. If a kernel's order of updates is not the module's, for example if it forms the direction before the residual is updated, report it: the invariant depends on the order.

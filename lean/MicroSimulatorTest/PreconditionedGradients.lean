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

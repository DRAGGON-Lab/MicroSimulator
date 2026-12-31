module

public import Mathlib.Analysis.Normed.Group.Bounded /- exists_bound_of_continuousOn -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as a normed group -/
public import Mathlib.Topology.UniformSpace.HeineCantor /- uniform continuity on a compact set -/

/-!
# Families of functions on a compact set

A continuous function on a compact set is bounded, and it changes little over a short distance,
wherever that is in the set. For finitely many functions, one bound and one distance serve all.
-/

@[expose] public section

namespace MicroSimulator

/-- Finitely many continuous functions on a compact set change little over a short distance. -/
theorem exists_forall_abs_sub_le {κ X : Type*} [Finite κ] [PseudoMetricSpace X] {A : Set X}
    (compact : IsCompact A) {f : κ → X → ℝ} (continuous : ∀ k, ContinuousOn (f k) A) {ω : ℝ}
    (ω_pos : 0 < ω) :
    ∃ d > 0, ∀ k, ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ d → |f k p - f k q| ≤ ω := by
  cases nonempty_fintype κ
  have together : ContinuousOn (fun p k => f k p) A := continuousOn_pi.mpr continuous
  obtain ⟨d, d_pos, near⟩ := Metric.uniformContinuousOn_iff_le.mp
    (compact.uniformContinuousOn_of_continuous together) ω ω_pos
  exact ⟨d, d_pos, fun k p p_mem q q_mem close =>
    (dist_le_pi_dist _ _ k).trans (near p p_mem q q_mem close)⟩

/-- Finitely many continuous functions on a compact set are bounded together. -/
theorem exists_forall_abs_le {κ X : Type*} [Finite κ] [PseudoMetricSpace X] {A : Set X}
    (compact : IsCompact A) {f : κ → X → ℝ} (continuous : ∀ k, ContinuousOn (f k) A) :
    ∃ B ≥ 0, ∀ k, ∀ p ∈ A, |f k p| ≤ B := by
  cases nonempty_fintype κ
  have together : ContinuousOn (fun p k => f k p) A := continuousOn_pi.mpr continuous
  obtain ⟨B, le⟩ := compact.exists_bound_of_continuousOn together
  exact ⟨max B 0, le_max_right _ _, fun k p p_mem =>
    (norm_le_pi_norm (fun k => f k p) k).trans ((le p p_mem).trans (le_max_left _ _))⟩

end MicroSimulator

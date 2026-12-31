module

public import MicroSimulator.Mechanics.Contact.Problem.Stopping /- IsStopped -/

/-!
# Every contact problem has an answer that passes the test

A solve stops at multipliers that pass a test, `Colony.IsStopped`. This module proves that there are
such multipliers for every colony whose rows are springs, `Colony.exists_isStopped`, however short
the test is. So a method that takes any of them can always go on.

They are those that solve the problem exactly when the loose groups have no limit. The allowed
multipliers are then still a closed convex set that holds zero, so a solution exists. In a group
that may pull as hard as it likes it leaves no gap, since a gap would do work toward some force.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator.Colony

variable {ι l κ : Type*}

open Classical in
/-- What the groups may carry if a loose one may carry `most` too. -/
private noncomputable def widened (colony : Colony ι l κ) (loose : l → Prop) (most : l → ℝ)
    (group : l) : ℝ :=
  if loose group then most group else colony.capacity group

/-- **The multipliers of a solve whose loose groups have no limit.** -/
def loosened (colony : Colony ι l κ) (loose : l → Prop) : Set (ι ⊕ l × Fin 3 → ℝ) :=
  {g | (∀ j, -colony.hold j ≤ g (.inl j)) ∧
    ∀ group, ¬ loose group → ‖groupForce g group‖ ≤ colony.capacity group}

variable (colony : Colony ι l κ) (loose : l → Prop)

/-- They hold those of every limit on the loose groups. -/
private theorem allowed_subset (most : l → ℝ) :
    allowedForces colony.hold (colony.widened loose most) ⊆ colony.loosened loose :=
  fun _ ⟨pulls, carry⟩ => ⟨pulls, fun group held => (carry group).trans_eq (ite_eq_right held)⟩

/-- And each of them has a limit. -/
private theorem mem_allowed {g : ι ⊕ l × Fin 3 → ℝ} (mem : g ∈ colony.loosened loose)
    {most : l → ℝ} (most_ge : ∀ group, ‖groupForce g group‖ ≤ most group) :
    g ∈ allowedForces colony.hold (colony.widened loose most) := by
  refine ⟨mem.1, fun group => ?_⟩
  unfold widened
  split_ifs with free
  exacts [most_ge group, mem.2 group free]

/-- They form a convex set. -/
theorem convex_loosened : Convex ℝ (colony.loosened loose) := by
  intro g g_mem g' g'_mem a b a_nonneg b_nonneg sum_one
  let most (group : l) := max ‖groupForce g group‖ ‖groupForce g' group‖
  exact colony.allowed_subset loose most (convex_allowedForces
    (colony.mem_allowed loose g_mem fun _ => le_max_left _ _)
    (colony.mem_allowed loose g'_mem fun _ => le_max_right _ _) a_nonneg b_nonneg sum_one)

/-- It is closed. -/
theorem isClosed_loosened : IsClosed (colony.loosened loose) := by
  have pulls : IsClosed {g : ι ⊕ l × Fin 3 → ℝ | ∀ j, -colony.hold j ≤ g (.inl j)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply _)
  have carry : IsClosed {g : ι ⊕ l × Fin 3 → ℝ |
      ∀ group, ¬ loose group → ‖groupForce g group‖ ≤ colony.capacity group} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun group => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    unfold groupForce
    fun_prop
  exact pulls.inter carry

variable [Fintype ι] [Fintype l] [Fintype κ]

/-- **Some multipliers pass the test of a solve**, of every length, where each row is a spring and
the load responses are continuous. -/
theorem exists_isStopped (springs : ∀ j, 0 < (colony.row j).compliance)
    (continuous : ∀ b, ContinuousOn (colony.f b) (Set.Ici 0)) {δ : ℝ} (δ_nonneg : 0 ≤ δ) :
    ∃ g, colony.IsStopped loose g δ := by
  let free : ContactProblem (ι ⊕ l × Fin 3) κ :=
    { colony.problem with
      allowed := colony.loosened loose
      convex_allowed := colony.convex_loosened loose
      isClosed_allowed := colony.isClosed_loosened loose
      nonempty_allowed := ⟨0, fun j => neg_nonpos.mpr (colony.hold_nonneg j), fun group _ => by
        have none : groupForce (0 : ι ⊕ l × Fin 3 → ℝ) group = 0 := rfl
        rw [none, norm_zero]
        exact colony.capacity_nonneg group⟩ }
  obtain ⟨g, solution, -⟩ := ContactProblem.existsUnique_isSolution (problem := free)
    continuous springs
  -- a limit that the loose groups do not reach changes nothing
  let most (group : l) := ‖groupForce g group‖ + 1
  let wide : ContactProblem (ι ⊕ l × Fin 3) κ :=
    { free with
      allowed := allowedForces colony.hold (colony.widened loose most)
      convex_allowed := convex_allowedForces
      isClosed_allowed := isClosed_allowedForces
      nonempty_allowed := ⟨g, colony.mem_allowed loose solution.within fun _ => by simp [most]⟩ }
  have solution' : wide.IsSolution g := ⟨colony.mem_allowed loose solution.within
    fun _ => by simp [most], fun g' mem => solution.gap_work_nonneg g'
      (colony.allowed_subset loose most mem)⟩
  obtain ⟨contacts, groups⟩ := (ContactProblem.isSolution_iff_limits rfl).mp solution'
  refine ⟨g, fun j => (contacts j).1, fun j => (neg_nonpos.mpr δ_nonneg).trans (contacts j).2.1,
    fun j pulls => ?_, fun group held => ⟨solution.within.2 group held, ?_⟩, fun group free => ?_⟩
  · have := (mul_eq_zero.mp (contacts j).2.2).resolve_left (by linarith)
    exact this.trans_le δ_nonneg
  · have some := Finset.sum_nonneg fun axis (_ : axis ∈ Finset.univ) =>
      (colony.row (.inr (group, axis))).compliance_nonneg
    have a_pos : 0 < (1 + ∑ axis, (colony.row (.inr (group, axis))).compliance)⁻¹ := by positivity
    refine ⟨_, a_pos, fun axis => ?_, ?_⟩
    · have one := Finset.single_le_sum (fun axis _ =>
        (colony.row (.inr (group, axis))).compliance_nonneg) (Finset.mem_univ axis)
      exact (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)
    · have here := groups group
      simp only [widened, ite_eq_right held] at here
      have rests := (limited_step_eq_self_iff a_pos (colony.capacity_nonneg group)).mpr here
      have rests : limited (colony.capacity group) (groupForce g group -
          (1 + ∑ axis, (colony.row (.inr (group, axis))).compliance)⁻¹ •
            groupForce (colony.problem.gap g) group) = groupForce g group := rests
      rw [rests, sub_self, norm_zero]
      positivity
  · -- a gap would do work toward the force that is moved against it
    obtain ⟨-, work⟩ := groups group
    simp only [widened, ite_eq_left free, most] at work
    change ∀ F : ℝ³, _ → 0 ≤ ⟪groupForce (colony.problem.gap g) group, _⟫ at work
    set G := groupForce (colony.problem.gap g) group
    have size : 0 < ‖G‖ + 1 := by positivity
    have along := work (groupForce g group - (‖G‖ + 1)⁻¹ • G) (by
      refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (inv_mul_le_iff₀ size).mpr (by linarith))
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      neg_nonneg] at along
    have none : ‖G‖ ^ 2 ≤ 0 := by
      by_contra! some
      exact absurd along (not_le.mpr (mul_pos (inv_pos.mpr size) some))
    have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm none (sq_nonneg _))
    exact this.trans_le δ_nonneg

end MicroSimulator.Colony

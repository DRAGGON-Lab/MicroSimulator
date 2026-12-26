module

public import MicroSimulator.Coupling.Colony.MovingColony /- Senses -/

/-!
# One bound on uptake for near colonies

A cell takes up at most a multiple of what it reads, because it takes nothing where it reads nothing
and its rules vary continuously. `exists_le_mul_read` says that one multiple serves for all colonies
near a given one. `MovingColony.IsCourse.exists_near` asks for that.

Near a point where nothing is read the multiple is a Lipschitz constant. Elsewhere what is read is
above a positive number, and any bound of the uptake will do. What the cells can sense below a bound
is compact, so finitely many such multiples are enough.
-/

@[expose] public section

open Set Filter Topology

namespace MicroSimulator

variable {X κ ι J : Type*} [PseudoMetricSpace X] [Fintype κ] [Fintype ι] [Fintype J]

/-- **A rate that is not positive where nothing is read is at most a multiple of what is read**,
with one multiple for all points near `x₀`. -/
theorem exists_le_mul_read {f : X × Senses κ ι J → ℝ} (lipschitz : LocallyLipschitz f) {i : ι}
    {k : κ} (gone : ∀ x s, s.1 i k = 0 → f (x, s) ≤ 0) (x₀ : X) (M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in 𝓝 x₀, ∀ s : Senses κ ι J, ‖s‖ ≤ M → 0 ≤ s.1 i k →
      f (x, s) ≤ L * s.1 i k := by
  classical
  suffices all : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in 𝓝 x₀, ∀ s ∈ Metric.closedBall (0 : Senses κ ι J) M,
      0 ≤ s.1 i k → f (x, s) ≤ L * s.1 i k by
    simpa only [mem_closedBall_zero_iff] using all
  have reading : Continuous fun s : Senses κ ι J => s.1 i k := by fun_prop
  refine (isCompact_closedBall (0 : Senses κ ι J) M).induction_on
    (p := fun A => ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in 𝓝 x₀, ∀ s ∈ A, 0 ≤ s.1 i k → f (x, s) ≤ L * s.1 i k)
    ⟨0, le_rfl, by simp⟩ ?_ ?_ fun s₀ _ => ?_
  · rintro A B part ⟨L, L_nonneg, le⟩
    exact ⟨L, L_nonneg, le.mono fun x le s s_mem => le s (part s_mem)⟩
  · rintro A B ⟨L, L_nonneg, le⟩ ⟨L', _, le'⟩
    refine ⟨max L L', le_max_of_le_left L_nonneg, ?_⟩
    filter_upwards [le, le'] with x le le' s s_mem read_nonneg
    rcases s_mem with s_mem | s_mem
    · exact (le s s_mem read_nonneg).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) read_nonneg)
    · exact (le' s s_mem read_nonneg).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) read_nonneg)
  · rcases lt_trichotomy (s₀.1 i k) 0 with below | zero | above
    · refine ⟨_, mem_nhdsWithin_of_mem_nhds (reading.continuousAt.eventually_lt
        continuousAt_const below), 0, le_rfl, .of_forall fun x s s_mem read_nonneg => ?_⟩
      exact absurd s_mem (not_lt.mpr read_nonneg)
    · obtain ⟨K, t, t_mem, near⟩ := lipschitz (x₀, s₀)
      obtain ⟨ρ, ρ_pos, inside⟩ := Metric.mem_nhds_iff.mp t_mem
      refine ⟨Metric.ball s₀ ρ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ ρ_pos), K, K.2,
        ?_⟩
      filter_upwards [Metric.ball_mem_nhds x₀ ρ_pos] with x x_near s s_near read_nonneg
      -- the same with nothing read
      let s' : Senses κ ι J := (fun j l => if j = i ∧ l = k then 0 else s.1 j l, s.2)
      have s'_near : dist s' s₀ ≤ dist s s₀ := by
        refine max_le ((dist_pi_le_iff dist_nonneg).mpr fun j =>
          (dist_pi_le_iff dist_nonneg).mpr fun l => ?_) (le_max_right _ _)
        by_cases same : j = i ∧ l = k
        · obtain ⟨rfl, rfl⟩ := same
          simp [s', zero]
        · simp only [s', same, ite_false]
          exact ((dist_le_pi_dist (s.1 j) (s₀.1 j) l).trans (dist_le_pi_dist s.1 s₀.1 j)).trans
            (le_max_left _ _)
      have moved : dist s s' ≤ s.1 i k := by
        refine max_le ((dist_pi_le_iff read_nonneg).mpr fun j =>
          (dist_pi_le_iff read_nonneg).mpr fun l => ?_) (by simpa [s'] using read_nonneg)
        by_cases same : j = i ∧ l = k
        · obtain ⟨rfl, rfl⟩ := same
          simp [s', abs_of_nonneg read_nonneg]
        · simpa [s', same] using read_nonneg
      have within {s : Senses κ ι J} (s_near : dist s s₀ < ρ) : (x, s) ∈ t :=
        inside (Metric.mem_ball.mpr (Prod.dist_eq.trans_lt (max_lt x_near s_near)))
      have apart := near.dist_le_mul (x, s) (within s_near) (x, s')
        (within (s'_near.trans_lt s_near))
      have same : dist (x, s) (x, s') = dist s s' := by simp [Prod.dist_eq]
      rw [same, Real.dist_eq] at apart
      have none : f (x, s') ≤ 0 := gone x s' (by simp [s'])
      calc f (x, s) ≤ f (x, s) - f (x, s') := le_sub_self_iff _ |>.mpr none
        _ ≤ K * dist s s' := (le_abs_self _).trans apart
        _ ≤ K * s.1 i k := mul_le_mul_of_nonneg_left moved K.coe_nonneg
    · have bounded : ∀ᶠ p in 𝓝 (x₀, s₀), f p < |f (x₀, s₀)| + 1 :=
        lipschitz.continuous.continuousAt.eventually_lt continuousAt_const
          ((le_abs_self _).trans_lt (lt_add_one _))
      rw [nhds_prod_eq] at bounded
      obtain ⟨P, P_near, Q, Q_near, both⟩ := eventually_prod_iff.mp bounded
      refine ⟨{s | Q s ∧ s₀.1 i k / 2 < s.1 i k}, mem_nhdsWithin_of_mem_nhds (Q_near.and
        (continuousAt_const.eventually_lt reading.continuousAt (half_lt_self above))),
        (|f (x₀, s₀)| + 1) / (s₀.1 i k / 2), by positivity, ?_⟩
      filter_upwards [P_near] with x x_near s s_mem _
      refine (both x_near s_mem.1).le.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left s_mem.2.le (by positivity)

end MicroSimulator

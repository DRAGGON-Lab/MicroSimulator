module

public import MicroSimulator.Convergence.Snug /- isFit_device -/
public import MicroSimulator.Convergence.Stirring /- exists_stirring, giveAt -/
public import MicroSimulator.Coupling.Colony.SettledFlow /- exists_inflow_near -/
public import MicroSimulator.WellPosedness.Equations.AnsweringPorts /- swimOf_eq -/

/-!
# The levels that a run gives its ports

The medium outside a port that holds a pressure depends on which way the fluid goes there, and a run
takes this from its solves. `Model.exists_levelBy_near` says how near its levels are to those that
go with the flow of the model.

The check of a document sees to it that the cells cannot change what stands outside the ports, or
that no signal tells how fast they swim, `Model.coversFeedback`. In the first case what enters
through a port makes no difference to its level, or it follows from what the other ports state. In
the second case, and in a flow that does not answer the cells, what they give the fluid does not
depend on what they hear, `Model.giveAt_eq`. The levels of the first few steps may then be far off,
since the first solve is fed what the cells did to another flow, and the error of this falls by a
fixed factor with every solve.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document MovingColony

variable {model : Model} {start : model.State} {T : ℝ}

/-- **What the cells give the fluid does not depend on what they hear**, if no signal tells how fast
they swim or if the flow does not answer them. -/
theorem giveAt_eq (deaf : ¬ model.answers ∨ model.swimsAlike) (c : Spot start)
    (z : Number start → ℝ) (φ : Spot start → ℝ³)
    (h h' : start.alive → Fin model.names.signals → ℝ) :
    giveAt c z φ h = giveAt c z φ h' := by
  cases c with
  | inr => rfl
  | inl i =>
    simp only [giveAt]
    split_ifs with answers
    · have alike := deaf.resolve_left (not_not.mpr answers)
      rw [swimOf_eq alike ((h, z) : Sensed start), swimOf_eq alike ((h', z) : Sensed start)]
    · rfl

/-- **The levels of a run are near those that go with the flow of the model**, whatever is stated.
They are off by a part that falls by the factor `q` with every solve, and in proportion to the
errors that the cells have had so far. -/
theorem exists_levelBy_near (sound : model.isSound) (covered : model.isCovered)
    (faces : model.environment.device.facesOneWay)
    (cells : Stirring (Spot start) (Number start → ℝ)
      (start.alive → Fin model.names.signals → ℝ) model.device kernelAt T)
    (grip_eq : cells.grip = model.grip) (stating_eq : cells.stating = model.stating)
    (give_eq : cells.give = giveAt) (T_nonneg : 0 ≤ T) (lag : ℕ) {H G : ℝ} (H_pos : 0 < H) :
    ∃ q ≥ 0, q < 1 ∧ ∃ K ≥ 0, ∃ R₀, ∀ η > 0, ∃ d₀ > 0,
      ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : ℕ → g.shape.Face → ℝ}
        {p : ℕ → Spot start → g.FluidSite → ℝ} {d Δt : ℝ} {N : ℕ} {fed : ℕ → Spot start → ℝ³}
        {U : ℕ → g.shape.Face → ℝ} {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → Number start → ℝ}
        {hear : ℕ → start.alive → Fin model.names.signals → ℝ}, d ≤ d₀ →
          cells.IsSolvedFor model.environment.device.portAxes g o held p lag H G R₀ d Δt N fed U Q Z
            hear → ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
              ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r) →
                ∀ here : model.Statement, IsStated here → ∀ k i,
                  |model.levelBy k here i (g.inflow o model.device i (U n)) -
                    model.level k here (cells.u (n * Δt)).fst i| ≤ η + K *
                      (q ^ n + partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n) := by
  have opens := opensApart_of_isSound sound
  have fit := isFit_device opens faces
  have bounded := fit.isBounded
  have apart (i k : ℕ) (ne : i ≠ k) := disjoint_ports sound ne
  obtain ⟨L, L_nonneg, follows⟩ := model.exists_levelBy_sub_le
  have sups_nonneg {Z : ℕ → Number start → ℝ} {Δt : ℝ} (n : ℕ) :
      0 ≤ partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n :=
    (norm_nonneg _).trans (le_partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n)
  by_cases deaf : ¬ model.answers ∨ model.swimsAlike
  · obtain ⟨q, q_nonneg, q_lt, K, K_nonneg, R₀, r', r'_pos, -, near⟩ :=
      cells.exists_inflow_near (grip_eq ▸ suits_device opens faces) bounded finite_ports
        model.isCompact_port apart fit.liesAcross T_nonneg lag model.port_eq_empty (G := G) H_pos
          fun c y φ h h' => by
          rw [give_eq]
          exact giveAt_eq deaf c y φ h h'
    let Λ : ℝ := ∑ k, |model.highest k|
    have Λ_nonneg : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨q, q_nonneg, q_lt, L * K + Λ / r', by positivity, R₀, fun η η_pos => ?_⟩
    obtain ⟨d₀, d₀_pos, near⟩ := near (η / (L + 1)) (by positivity)
    refine ⟨d₀, d₀_pos, fun {g o held p d Δt N fed U Q Z hear} d_le run n n_lt close here stated
      k i => ?_⟩
    have S_nonneg := sups_nonneg (Z := Z) (Δt := Δt) n
    set S := partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n
    have q_n : 0 ≤ q ^ n := pow_nonneg q_nonneg n
    by_cases i_mem : i ∈ model.numbers
    swap
    · rw [levelBy_eq_zero k i_mem, level_eq_zero k i_mem, sub_zero, abs_zero]
      positivity
    have more : 0 ≤ Λ / r' * q ^ n := by positivity
    by_cases all : ∀ j ≤ n, ‖Z j - cells.z (j * Δt)‖ ≤ r'
    · have moved := follows here stated k i (g.inflow o model.device i (U n))
        (model.device.entering i (cells.u (n * Δt)).fst)
      refine moved.trans ?_
      have one := mul_le_mul_of_nonneg_left (near d_le run n n_lt
        (fun j j_le => ⟨all j j_le, (close j j_le).2⟩) i i_mem) L_nonneg
      have two : L * (η / (L + 1)) ≤ η := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      have three : 0 ≤ Λ / r' * S := by positivity
      linarith
    · push Not at all
      obtain ⟨j, j_le, far⟩ := all
      have far' : r' ≤ S :=
        far.le.trans (le_partialSups_of_le (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) j_le)
      have whole : Λ ≤ Λ / r' * S := by
        rw [div_mul_eq_mul_div, le_div_iff₀ r'_pos]
        exact mul_le_mul_of_nonneg_left far' Λ_nonneg
      have high : model.highest k ≤ Λ := (le_abs_self _).trans (Finset.single_le_sum
        (f := fun k => |model.highest k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
      have rest : 0 ≤ L * K * (q ^ n + S) := by positivity
      have low := levelBy_nonneg k here i (g.inflow o model.device i (U n))
      have low' := level_nonneg k here (cells.u (n * Δt)).fst i
      have top := levelBy_le_highest k stated i (g.inflow o model.device i (U n))
      have top' := level_le_highest k stated (cells.u (n * Δt)).fst i
      rw [abs_le]
      constructor <;> linarith
  · push Not at deaf
    have settles : model.settlesMedia := by
      have feedback := (covers_of_isCovered covered).2
      simp only [coversFeedback, enabled_of_answers deaf.1, Bool.not_true, Bool.false_or,
        Bool.or_eq_true] at feedback
      exact feedback.resolve_right deaf.2
    obtain ⟨C, C_nonneg, near⟩ := cells.exists_inflow_near_of_alone
      (axis := model.environment.device.portAxes) bounded apart model.port_eq_empty
        (nonempty_solutes_untied opens)
    refine ⟨0, le_rfl, zero_lt_one, 0, le_rfl, 0, fun η η_pos => ⟨η / (L * C + 1), by positivity,
      fun {g o held p d Δt N fed U Q Z hear} d_le run n n_lt _ here stated k i => ?_⟩⟩
    rw [zero_mul, add_zero]
    by_cases i_mem : i ∈ model.numbers
    swap
    · rw [levelBy_eq_zero k i_mem, level_eq_zero k i_mem, sub_zero, abs_zero]
      exact η_pos.le
    rcases levelBy_eq_or_alone settles i_mem with same | alone
    · rw [level, same k here stated _ (model.device.entering i (cells.u (n * Δt)).fst), sub_self,
        abs_zero]
      exact η_pos.le
    · refine (follows here stated k i _ _).trans ((mul_le_mul_of_nonneg_left (near run n n_lt i
        i_mem fun m m_mem ne => stating_eq ▸ alone m m_mem ne) L_nonneg).trans ?_)
      rw [le_div_iff₀ (by positivity)] at d_le
      have := run.Δt_pos.le.trans run.Δt_le
      linarith

end MicroSimulator.Model

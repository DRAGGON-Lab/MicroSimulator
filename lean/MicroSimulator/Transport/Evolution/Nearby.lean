module

public import MicroSimulator.Transport.Evolution.Clocked /- IsClocked.exists_near -/
public import MicroSimulator.Transport.Evolution.Cutoff /- lt_of_continuousOn -/

/-!
# Near rates give near solutions

`IsMild.exists_near` compares two solutions whose starts are near, in the state and in time, and
whose rates are near wherever the first solution goes. Its rate has to be Lipschitz only in a ball
that is a little larger than what the solution needs, and nothing at all is asked of the other
solution but that it exists. It cannot leave the ball, because it would have to move away from the
first one before it did.

This is what continuous dependence on the start comes down to. Where a cell stands and how thick it
is decides which part of a signal it reads, so a change of the start changes the rate as well.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] {S : ℝ → SpreadingLaw E} {T₀ A : ℝ}

/-- **Near starts and near rates give near solutions**, for as long as both last. The rates are
those at a time of the clock, and one solution starts at `b` and the other a moment earlier or
later. -/
theorem IsMild.exists_near {F : ℝ → E → E} {b K C R T : ℝ} {y₀ : E} {y : ℝ → E}
    (mild : IsMild (S b) (fun t => F (b + t)) T y₀ y) (clocked : IsClocked S T₀ A)
    (T_nonneg : 0 ≤ T) (T_le : T + 1 ≤ T₀) (within : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R) (K_nonneg : 0 ≤ K)
    (lipschitz : ∀ t x x', ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 → ‖F t x - F t x'‖ ≤ K * ‖x - x'‖)
    (zero_le : ∀ t, ‖F t 0‖ ≤ C) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ (F' : ℝ → E → E) (a : ℝ) (y₀' : E) (y' : ℝ → E) (T' : ℝ), |a - b| ≤ δ → 0 ≤ T' →
      a + T' ≤ b + T → IsMild (S a) (fun t => F' (a + t)) T' y₀' y' → ‖y₀' - y₀‖ ≤ δ →
        (∀ t x, ‖x‖ ≤ R + 1 → ‖F' t x - F t x‖ ≤ δ) →
          ∀ t ∈ Icc 0 T', ‖y' t - y (since b a t)‖ < ε := by
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (within 0 ⟨le_rfl, T_nonneg⟩)
  have C_nonneg : 0 ≤ C := (norm_nonneg _).trans (zero_le 0)
  -- the distance that is not to be reached
  let far := min ε 1
  have far_pos : 0 < far := lt_min ε_pos one_pos
  have size (t : ℝ) (x : E) (x_le : ‖x‖ ≤ R + 1) : ‖F t x‖ ≤ K * (R + 1) + C := by
    have near := lipschitz t x 0 x_le (by simpa using by positivity)
    rw [sub_zero] at near
    have := norm_le_norm_add_norm_sub' (F t x) (F t 0)
    linarith [zero_le t, mul_le_mul_of_nonneg_left x_le K_nonneg]
  obtain ⟨δ, δ_pos, near⟩ := clocked.exists_near T_nonneg T_le mild.law K_nonneg
    (M := 2 * (K * (R + 1) + C)) (by positivity) far_pos
  have continuous := (clocked.spreading b).continuousOn mild.law
  -- the first solution hardly moves in the moment between the starts
  obtain ⟨δ', δ'_pos, moment⟩ := Metric.continuousWithinAt_iff.mp
    (continuous 0 ⟨le_rfl, T_nonneg⟩) (far / 2) (by positivity)
  refine ⟨min (min δ (far / 4)) (δ' / 2), by positivity, ?_⟩
  intro F' a y₀' y' T' close T'_nonneg ends mild' start rates
  have le₁ : min (min δ (far / 4)) (δ' / 2) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have le₂ : min (min δ (far / 4)) (δ' / 2) ≤ far / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have le₃ : min (min δ (far / 4)) (δ' / 2) ≤ δ' / 2 := min_le_right _ _
  have zero_mem : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, T'_nonneg⟩
  suffices all : ∀ t ∈ Icc 0 T', ‖y' t - y (since b a t)‖ < far from
    fun t t_mem => (all t t_mem).trans_le (min_le_left _ _)
  refine lt_of_continuousOn (((clocked.spreading a).continuousOn mild'.law).sub
    (continuous.comp (continuous_since b a).continuousOn
      fun t t_mem => since_mem T_nonneg ends t_mem)).norm ?_ fun t t_mem until_t => ?_
  · have at_start : ‖y (since b a 0) - y₀‖ < far / 2 := by
      rw [← mild.start, ← dist_eq_norm]
      refine moment (since_mem T_nonneg ends zero_mem) ?_
      rw [Real.dist_eq]
      exact (abs_since_sub_le le_rfl).trans_lt (by linarith)
    have split := norm_sub_le_norm_sub_add_norm_sub (y' 0) y₀ (y (since b a 0))
    rw [norm_sub_rev] at at_start
    rw [mild'.start] at split ⊢
    linarith
  · refine near a t _ y' (close.trans le₁) t_mem.1 (by linarith [t_mem.2])
      ((clocked.spreading a).mono mild'.law t_mem) ?_ (fun s s_mem => ?_) t ⟨t_mem.1, le_rfl⟩
    · rw [mild'.start, mild.start]
      exact start.trans le₁
    have s_mem' : s ∈ Icc 0 T' := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
    have y_le := within _ (since_mem T_nonneg ends s_mem')
    have y'_le : ‖y' s‖ ≤ R + 1 := by
      have := norm_sub_norm_le (y' s) (y (since b a s))
      have := until_t s s_mem
      have := min_le_right ε 1
      linarith
    have rate := rates (a + s) (y' s) y'_le
    rcases lt_or_ge s (b - a) with alone | both
    · rw [indicator_of_mem (mem_Iio.mpr alone)]
      have first := _root_.norm_sub_le (F' (a + s) (y' s)) (F (b + since b a s) (y (since b a s)))
      have second := norm_le_norm_add_norm_sub' (F' (a + s) (y' s)) (F (a + s) (y' s))
      have := size (a + s) _ y'_le
      have := size (b + since b a s) _ (y_le.trans (by linarith))
      have := mul_nonneg K_nonneg (norm_nonneg (y' s - y (since b a s)))
      linarith
    · rw [indicator_of_notMem (notMem_Iio.mpr both), add_zero]
      have same : b + since b a s = a + s := by
        rw [since, max_eq_right (by linarith)]
        ring
      rw [same]
      have split := norm_sub_le_norm_sub_add_norm_sub (F' (a + s) (y' s)) (F (a + s) (y' s))
        (F (a + s) (y (since b a s)))
      linarith [lipschitz (a + s) _ _ y'_le (y_le.trans (by linarith))]

end MicroSimulator

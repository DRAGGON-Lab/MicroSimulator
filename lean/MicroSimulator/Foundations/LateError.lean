module

public import Mathlib.Analysis.SpecialFunctions.Exp /- Real.exp -/
public import Mathlib.Tactic.Linarith /- nlinarith -/

/-!
# Two errors, one of which comes late

A run carries an error `b` from step to step, and in each step a second error `a` is made anew from
the one before, of which it keeps the share `q < 1`. The second feeds the first at a rate, and so
over a short step by little. The first feeds the second at once. The two stay small together,
`exists_late_error_le`: the sum `b + m Δt a`, for a large enough `m`, grows at some rate, however
short the steps are. The second error may begin at any size, since it is forgotten in a few steps.

What a step adds to the first error besides may be large in some steps. Only the sum of these
amounts `w` over the run has to be small.
-/

@[expose] public section

namespace MicroSimulator

/-- One step of the sum of the two errors. -/
private theorem late_step {L K q m Δt η w b b' a a' : ℝ} (L_nonneg : 0 ≤ L) (K_nonneg : 0 ≤ K)
    (m_nonneg : 0 ≤ m) (keeps : 2 * L ≤ m * (1 - q)) (Δt_nonneg : 0 ≤ Δt) (Δt_le : Δt ≤ 1)
    (short : m * K * Δt ≤ 1) (η_nonneg : 0 ≤ η) (w_nonneg : 0 ≤ w) (b_nonneg : 0 ≤ b)
    (a_nonneg : 0 ≤ a) (first : b' ≤ (1 + L * Δt) * b + L * Δt * a + Δt * η + w)
    (second : a' ≤ q * a + K * (b + b') + η) :
    b' + m * Δt * a' ≤
      (1 + (L + 2 * m * K + m * K * L) * Δt) * (b + m * Δt * a) + Δt * ((2 + m) * η) + 2 * w := by
  have mK : 0 ≤ m * K := mul_nonneg m_nonneg K_nonneg
  have step₁ : b' + m * Δt * a' ≤
      (1 + m * K * Δt) * ((1 + L * Δt) * b + L * Δt * a + Δt * η + w) +
        m * Δt * (q * a + K * b + η) := by
    have one := mul_le_mul_of_nonneg_left second (mul_nonneg m_nonneg Δt_nonneg)
    have two := mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ 1 + m * K * Δt)
    linarith
  have on_b : m * K * L * Δt * Δt * b ≤ m * K * L * Δt * b := by
    have := mul_le_mul_of_nonneg_left Δt_le (by positivity : 0 ≤ m * K * L * Δt * b)
    linarith
  have on_a₁ : m * K * Δt * (L * Δt * a) ≤ L * Δt * a :=
    mul_le_of_le_one_left (by positivity) short
  have on_a₂ : 2 * L * (Δt * a) ≤ m * (1 - q) * (Δt * a) :=
    mul_le_mul_of_nonneg_right keeps (by positivity)
  have on_η : m * K * Δt * (Δt * η) ≤ Δt * η := mul_le_of_le_one_left (by positivity) short
  have on_w : m * K * Δt * w ≤ w := mul_le_of_le_one_left w_nonneg short
  have rest : 0 ≤ (L + 2 * m * K + m * K * L) * Δt * (m * Δt * a) := by positivity
  linarith

/-- **Two errors of which one comes late stay small together.** Let `b` grow at the rate `L` and by
the rate `L` times `a`, and let `a` keep the share `q < 1` of itself and take `K` times `b`. For
every `ε` there is an `η` such that, with steps, a start, and further errors of at most `η`, those
among them that come as amounts `w` being at most `η` in their sum over the run, the
error `b` stays below `ε`. The error `a` stays below a multiple of `ε`, but for what is left of its
start. What is asked of a step may take `b ≤ ε` for granted. -/
theorem exists_late_error_le {L K q T A ε : ℝ} (L_nonneg : 0 ≤ L) (K_nonneg : 0 ≤ K)
    (q_nonneg : 0 ≤ q) (q_lt : q < 1) (T_nonneg : 0 ≤ T) (A_nonneg : 0 ≤ A) (ε_pos : 0 < ε) :
    ∃ η > 0, ∀ {Δt : ℝ} {N : ℕ} {b a w : ℕ → ℝ}, 0 < Δt → Δt ≤ η → N * Δt ≤ T → (∀ n, 0 ≤ b n) →
      (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ w n) → ∑ n ∈ Finset.range N, w n ≤ η → b 0 ≤ η → a 0 ≤ A →
        (∀ n < N, b n ≤ ε → b (n + 1) ≤ (1 + L * Δt) * b n + L * Δt * a n + Δt * η + w n) →
          (∀ n < N, b n ≤ ε → b (n + 1) ≤ ε → a (n + 1) ≤ q * a n + K * (b n + b (n + 1)) + η) →
            ∀ n ≤ N, b n ≤ ε ∧ a n ≤ q ^ n * A + (2 * K + 1) / (1 - q) * ε := by
  have gap : 0 < 1 - q := sub_pos.mpr q_lt
  let m : ℝ := 2 * L / (1 - q)
  have m_nonneg : 0 ≤ m := by positivity
  have keeps : 2 * L ≤ m * (1 - q) := (div_mul_cancel₀ _ gap.ne').ge
  let C : ℝ := L + 2 * m * K + m * K * L
  have C_nonneg : 0 ≤ C := by positivity
  let M : ℝ := Real.exp (C * T) * (3 + m * A + T * (2 + m))
  have M_nonneg : 0 ≤ M := by positivity
  let η : ℝ := min (min 1 (1 / (m * K + 1))) (min ε (ε / (M + 1)))
  have η_pos : 0 < η := by positivity
  have η_le_one : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have η_short : m * K * η ≤ 1 := by
    have le : η ≤ 1 / (m * K + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ m * K + 1)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  have η_le_ε : η ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have η_small : M * η ≤ ε := by
    have le : η ≤ ε / (M + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ M + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  refine ⟨η, η_pos, fun {Δt N b a w} Δt_pos Δt_le ends b_nonneg a_nonneg w_nonneg w_sum b_zero
    a_zero first second => ?_⟩
  have grow : 1 ≤ 1 + C * Δt := by linarith [mul_nonneg C_nonneg Δt_pos.le]
  have within {n : ℕ} (n_le : n ≤ N) : (1 + C * Δt) ^ n *
      (η * (1 + m * A) + n * Δt * ((2 + m) * η) + 2 * ∑ k ∈ Finset.range n, w k) ≤ ε := by
    have added : ∑ k ∈ Finset.range n, w k ≤ η := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono n_le) fun k _ _ => w_nonneg k).trans w_sum
    have added_nonneg : 0 ≤ ∑ k ∈ Finset.range n, w k := Finset.sum_nonneg fun k _ => w_nonneg k
    have time : n * Δt ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans ends
    have power : (1 + C * Δt) ^ n ≤ Real.exp (C * T) := by
      refine (pow_le_pow_left₀ (by positivity) (add_comm 1 (C * Δt) ▸
        Real.add_one_le_exp (C * Δt)) n).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left time C_nonneg
      linarith
    refine le_trans (mul_le_mul power (add_le_add (add_le_add_right
      (mul_le_mul_of_nonneg_right time (by positivity)) _)
        (mul_le_mul_of_nonneg_left added zero_le_two)) (by positivity) (by positivity)) ?_
    refine le_trans (le_of_eq ?_) η_small
    simp only [M]
    ring
  have sums (n : ℕ) (n_le : n ≤ N) : b n + m * Δt * a n ≤
      (1 + C * Δt) ^ n *
        (η * (1 + m * A) + n * Δt * ((2 + m) * η) + 2 * ∑ k ∈ Finset.range n, w k) := by
    induction n with
    | zero =>
      have start := mul_le_mul (mul_le_mul_of_nonneg_left Δt_le m_nonneg) a_zero (a_nonneg 0)
        (by positivity)
      simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul, Finset.range_zero,
        Finset.sum_empty, mul_zero]
      linarith
    | succ n previous =>
      have before := previous (by omega)
      have b_le : b n ≤ ε := by
        have := mul_nonneg (mul_nonneg m_nonneg Δt_pos.le) (a_nonneg n)
        linarith [before.trans (within (by omega))]
      have b_nonneg' := b_nonneg n
      have a_nonneg' := a_nonneg n
      have L_le_C : L ≤ C := by
        have : 0 ≤ 2 * m * K + m * K * L := by positivity
        simp only [C]
        linarith
      have L_le_m : L ≤ m := by nlinarith [mul_nonneg m_nonneg q_nonneg]
      -- one step of the bound
      have w_nonneg' := w_nonneg n
      have next : (1 + C * Δt) * (b n + m * Δt * a n) + Δt * ((2 + m) * η) + 2 * w n ≤
          (1 + C * Δt) ^ (n + 1) * (η * (1 + m * A) + (n + 1 : ℕ) * Δt * ((2 + m) * η) +
            2 * ∑ k ∈ Finset.range (n + 1), w k) := by
        have one := mul_le_mul_of_nonneg_left before (by positivity : 0 ≤ 1 + C * Δt)
        have two : Δt * ((2 + m) * η) ≤ (1 + C * Δt) ^ (n + 1) * (Δt * ((2 + m) * η)) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ grow)
        have three : 2 * w n ≤ (1 + C * Δt) ^ (n + 1) * (2 * w n) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ grow)
        refine (add_le_add (add_le_add one two) three).trans (le_of_eq ?_)
        rw [Finset.sum_range_succ]
        push_cast
        ring
      have b_next : b (n + 1) ≤ ε := by
        refine le_trans ((first n n_le b_le).trans (le_trans ?_ next)) (within n_le)
        have one := mul_le_mul_of_nonneg_right L_le_C (by positivity : 0 ≤ Δt * b n)
        have two := mul_le_mul_of_nonneg_right L_le_m (by positivity : 0 ≤ Δt * a n)
        have three : 0 ≤ C * Δt * (m * Δt * a n) := by positivity
        have four : 0 ≤ Δt * ((1 + m) * η) := by positivity
        linarith
      exact (late_step L_nonneg K_nonneg m_nonneg keeps Δt_pos.le (Δt_le.trans η_le_one)
        ((mul_le_mul_of_nonneg_left Δt_le (by positivity)).trans η_short) η_pos.le w_nonneg'
        b_nonneg' a_nonneg' (first n n_le b_le) (second n n_le b_le b_next)).trans next
  have b_le (n : ℕ) (n_le : n ≤ N) : b n ≤ ε := by
    have := mul_nonneg (mul_nonneg m_nonneg Δt_pos.le) (a_nonneg n)
    linarith [(sums n n_le).trans (within n_le)]
  refine fun n n_le => ⟨b_le n n_le, ?_⟩
  set B : ℝ := (2 * K + 1) / (1 - q) * ε with B_eq
  have B_same : (1 - q) * B = (2 * K + 1) * ε := by
    rw [B_eq]
    field_simp
  have B_nonneg : 0 ≤ B := by positivity
  induction n with
  | zero => simpa using a_zero.trans (le_add_of_nonneg_right B_nonneg)
  | succ n previous =>
    have before := mul_le_mul_of_nonneg_left (previous (by omega)) q_nonneg
    have now := b_le n (by omega)
    have later := b_le (n + 1) n_le
    have both := mul_le_mul_of_nonneg_left (add_le_add now later) K_nonneg
    refine (second n n_le now later).trans ?_
    rw [pow_succ]
    linarith

end MicroSimulator

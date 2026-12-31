module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset /- one_le_prod₀ -/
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

A run may carry an error `s` beside `b` that is known in the mean square alone, so that `b` grows by
its root. The three stay small together too, `exists_late_square_le`, by the same argument for their
squares.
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

/-- One step of the squares of two errors, of which the first grows by the root of the second. -/
private theorem squares_step {L Δt η ω w e e' s s' a : ℝ} (L_nonneg : 0 ≤ L) (Δt_pos : 0 < Δt)
    (Δt_le : Δt ≤ 1) (η_nonneg : 0 ≤ η) (η_le : η ≤ 1) (ω_nonneg : 0 ≤ ω)
    (e'_nonneg : 0 ≤ e') (s_nonneg : 0 ≤ s)
    (first : e' ≤ (1 + L * Δt) * e + L * Δt * (a + √s) + Δt * η)
    (second : s' ≤ (1 + L * Δt) * s + L * Δt * (a ^ 2 + η) + L * ω * (e ^ 2 + η) + w) :
    e' ^ 2 + s' ≤ (1 + (1 + 8 * L ^ 2 + L) * Δt) * ((1 + L * ω) * (e ^ 2 + s)) +
      (1 + 8 * L ^ 2 + L) * Δt * a ^ 2 + Δt * ((8 + L) * η) + (L * η * ω + w) := by
  have root : √s ^ 2 = s := Real.sq_sqrt s_nonneg
  let R : ℝ := L * e + L * a + L * √s + η
  have R_sq : R ^ 2 ≤ 4 * (L ^ 2 * e ^ 2 + L ^ 2 * a ^ 2 + L ^ 2 * s + η) := by
    have η_sq : η ^ 2 ≤ η := pow_le_of_le_one η_nonneg η_le two_ne_zero
    rw [← root]
    simp only [R]
    linarith [sq_nonneg (L * e - L * a), sq_nonneg (L * e - L * √s), sq_nonneg (L * e - η),
      sq_nonneg (L * a - L * √s), sq_nonneg (L * a - η), sq_nonneg (L * √s - η)]
  have moved : e' ^ 2 ≤ (e + Δt * R) ^ 2 := by
    refine pow_le_pow_left₀ e'_nonneg (first.trans (le_of_eq ?_)) 2
    simp only [R]
    ring
  have short : Δt * Δt * R ^ 2 ≤ Δt * R ^ 2 := by
    have := mul_le_mul_of_nonneg_right Δt_le (mul_nonneg Δt_pos.le (sq_nonneg R))
    linarith
  have mixed := mul_nonneg Δt_pos.le (sq_nonneg (e - R))
  have grown := mul_le_mul_of_nonneg_left R_sq (by positivity : 0 ≤ 2 * Δt)
  have one : 0 ≤ (1 + 8 * L ^ 2 + L) * Δt * (L * ω * (e ^ 2 + s)) := by positivity
  have two : 0 ≤ L * Δt * e ^ 2 + (1 + L * ω) * 0 + Δt * s + L * ω * s + Δt * a ^ 2 := by
    positivity
  linarith

/-- **Three errors stay small together**, two that a run carries and one that comes late. The errors
`e` and `a` are as before, `s` is a mean square, and `e` grows by its root. What `e` adds to `s` in
a step is no share of the time that the step takes. It comes with a weight `ω`, and only the sum of
these weights over the run has a bound `Θ`. The errors `e` and `√s` stay below `ε`, and so does `a`,
but for what is left of its start. -/
theorem exists_late_square_le {L K q T Θ A : ℝ} (L_nonneg : 0 ≤ L) (K_nonneg : 0 ≤ K)
    (q_nonneg : 0 ≤ q) (q_lt : q < 1) (T_nonneg : 0 ≤ T) (A_nonneg : 0 ≤ A) :
    ∃ p ≥ 0, p < 1 ∧ ∀ ε > 0, ∃ η > 0, ∀ {Δt : ℝ} {N : ℕ} {e s a ω w : ℕ → ℝ},
      0 < Δt → Δt ≤ η → N * Δt ≤ T → (∀ n, 0 ≤ e n) → (∀ n, 0 ≤ s n) → (∀ n, 0 ≤ a n) →
        (∀ n, 0 ≤ ω n) → (∀ n, 0 ≤ w n) → ∑ n ∈ Finset.range N, ω n ≤ Θ →
          ∑ n ∈ Finset.range N, w n ≤ η → e 0 ≤ η → s 0 ≤ η → a 0 ≤ A →
            (∀ n < N, e n ≤ ε → s n ≤ ε ^ 2 →
              e (n + 1) ≤ (1 + L * Δt) * e n + L * Δt * (a n + √(s n)) + Δt * η) →
            (∀ n < N, e n ≤ ε → s n ≤ ε ^ 2 → s (n + 1) ≤ (1 + L * Δt) * s n +
              L * Δt * (a n ^ 2 + η) + L * ω n * (e n ^ 2 + η) + w n) →
            (∀ n < N, e n ≤ ε → s n ≤ ε ^ 2 → e (n + 1) ≤ ε →
              a (n + 1) ≤ q * a n + K * (e n + e (n + 1) + √(s n)) + η) →
              ∀ n ≤ N, e n ≤ ε ∧ s n ≤ ε ^ 2 ∧ a n ≤ p ^ n * A + ε := by
  -- the squares, over what the weights make of them
  let κ : ℝ := (1 - q ^ 2) / 2
  have q_sq : q ^ 2 < 1 := pow_lt_one₀ q_nonneg q_lt two_ne_zero
  have κ_pos : 0 < κ := by simp only [κ]; linarith
  let p : ℝ := √((1 + q ^ 2) / 2)
  have p_sq : p ^ 2 = (1 + q ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have p_lt : p ^ 2 < 1 := by rw [p_sq]; linarith
  have share : q ^ 2 * (1 + κ) ≤ p ^ 2 := by
    rw [p_sq]
    have := mul_le_mul_of_nonneg_right q_sq.le κ_pos.le
    simp only [κ] at this ⊢
    linarith
  refine ⟨p, Real.sqrt_nonneg _, (sq_lt_one_iff₀ (Real.sqrt_nonneg _)).mp p_lt,
    fun ε ε_pos => ?_⟩
  let E : ℝ := Real.exp (L * max Θ 0)
  have E_one : 1 ≤ E := Real.one_le_exp (by positivity)
  let C : ℝ := 1 + 8 * L ^ 2 + L
  let K' : ℝ := (1 + 1 / κ) * (4 * K ^ 2 * E)
  have K'_nonneg : 0 ≤ K' := by positivity
  let B : ℝ := (2 * K' + 1) / (1 - p ^ 2)
  have gap : 0 < 1 - p ^ 2 := by linarith
  have B_nonneg : 0 ≤ B := by positivity
  let ε' : ℝ := ε ^ 2 / (E + B)
  have ε'_pos : 0 < ε' := by positivity
  have ε'_eq : (E + B) * ε' = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
  have ε'_E : E * ε' ≤ ε ^ 2 := by linarith [mul_nonneg B_nonneg ε'_pos.le]
  have ε'_B : B * ε' ≤ ε ^ 2 := by linarith [mul_nonneg (one_pos.le.trans E_one) ε'_pos.le]
  obtain ⟨η₁, η₁_pos, close⟩ := exists_late_error_le (L := C) (K := K') (q := p ^ 2) (T := T)
    (A := A ^ 2) (by positivity) K'_nonneg (sq_nonneg p) p_lt T_nonneg (sq_nonneg A) ε'_pos
  let F : ℝ := 8 + L + L * max Θ 0 + 4 * (1 + 1 / κ) + 2
  let η : ℝ := min 1 (η₁ / F)
  have F_pos : 0 < F := by positivity
  have η_pos : 0 < η := by positivity
  have η_le : η ≤ 1 := min_le_left _ _
  have η_small : F * η ≤ η₁ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) F_pos.le).trans_eq (mul_div_cancel₀ _ F_pos.ne')
  have η_sq : η ^ 2 ≤ η := pow_le_of_le_one η_pos.le η_le two_ne_zero
  have parts : (8 + L) * η ≤ η₁ ∧ L * max Θ 0 * η + η ≤ η₁ ∧ 4 * (1 + 1 / κ) * η ≤ η₁ ∧
      2 * η ≤ η₁ := by
    have h₁ : 0 ≤ (8 + L) * η := by positivity
    have h₂ : 0 ≤ L * max Θ 0 * η := by positivity
    have h₃ : 0 ≤ 4 * (1 + 1 / κ) * η := by positivity
    simp only [F] at η_small
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨η_time, η_sum, η_late, η_start⟩ := parts
  refine ⟨η, η_pos, fun {Δt N e s a ω w} Δt_pos Δt_le ends e_nonneg s_nonneg a_nonneg ω_nonneg
    w_nonneg ω_sum w_sum e_zero s_zero a_zero first second late => ?_⟩
  let P (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (1 + L * ω k)
  have factor (n : ℕ) : 1 ≤ 1 + L * ω n := le_add_of_nonneg_right (mul_nonneg L_nonneg (ω_nonneg n))
  have P_one (n : ℕ) : 1 ≤ P n := Finset.one_le_prod₀ fun k _ => factor k
  have P_pos (n : ℕ) : 0 < P n := one_pos.trans_le (P_one n)
  have P_le {n : ℕ} (n_le : n ≤ N) : P n ≤ E := by
    have each : P n ≤ ∏ k ∈ Finset.range n, Real.exp (L * ω k) := by
      refine Finset.prod_le_prod₀ (fun k _ => one_pos.le.trans (factor k)) fun k _ => ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine each.trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ L_nonneg)
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono n_le)
      fun k _ _ => ω_nonneg k).trans ω_sum).trans (le_max_left _ _)
  have P_succ (n : ℕ) : P (n + 1) = P n * (1 + L * ω n) := Finset.prod_range_succ _ n
  let b (n : ℕ) : ℝ := (e n ^ 2 + s n) / P n
  have whole (n : ℕ) : e n ^ 2 + s n = P n * b n := (mul_div_cancel₀ _ (P_pos n).ne').symm
  have b_nonneg (n : ℕ) : 0 ≤ b n :=
    div_nonneg (add_nonneg (sq_nonneg _) (s_nonneg n)) (P_pos n).le
  have within {n : ℕ} (n_le : n ≤ N) : e n ^ 2 + s n ≤ E * b n := by
    rw [whole]
    exact mul_le_mul_of_nonneg_right (P_le n_le) (b_nonneg n)
  have small {n : ℕ} (n_le : n ≤ N) (b_le : b n ≤ ε') : e n ≤ ε ∧ s n ≤ ε ^ 2 := by
    have both := ((within n_le).trans (mul_le_mul_of_nonneg_left b_le
      (one_pos.le.trans E_one))).trans ε'_E
    exact ⟨le_of_sq_le_sq (by linarith [s_nonneg n]) ε_pos.le, by linarith [sq_nonneg (e n)]⟩
  have all := close (b := b) (a := fun n => a n ^ 2) (w := fun n => L * η * ω n + w n) Δt_pos
    (Δt_le.trans (by linarith)) ends b_nonneg (fun n => sq_nonneg _)
    (fun n => add_nonneg (mul_nonneg (by positivity) (ω_nonneg n)) (w_nonneg n)) ?_ ?_
    (pow_le_pow_left₀ (a_nonneg 0) a_zero 2) (fun n n_lt b_le => ?_) fun n n_lt b_le b_le' => ?_
  · intro n n_le
    obtain ⟨b_le, a_le⟩ := all n n_le
    refine ⟨(small n_le b_le).1, (small n_le b_le).2, le_of_sq_le_sq (a_le.trans ?_)
      (by positivity)⟩
    have : 0 ≤ p ^ n * A * ε := by positivity
    rw [← pow_mul, mul_comm 2 n, pow_mul]
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (ω_sum.trans (le_max_left Θ 0))
      (by positivity : 0 ≤ L * η)
    linarith
  · have same : b 0 = e 0 ^ 2 + s 0 := by simp [b, P]
    rw [same]
    have := pow_le_pow_left₀ (e_nonneg 0) e_zero 2
    linarith
  · obtain ⟨e_le, s_le⟩ := small n_lt.le b_le
    have step := squares_step L_nonneg Δt_pos (Δt_le.trans η_le) η_pos.le η_le (ω_nonneg n)
      (e_nonneg _) (s_nonneg n) (first n n_lt e_le s_le) (second n n_lt e_le s_le)
    have Q_pos := P_pos (n + 1)
    have over {x : ℝ} (x_nonneg : 0 ≤ x) : x ≤ P (n + 1) * x :=
      le_mul_of_one_le_left x_nonneg (P_one _)
    refine (div_le_iff₀' Q_pos).mpr (step.trans ?_)
    rw [whole n]
    have h₁ := over (by positivity : 0 ≤ C * Δt * a n ^ 2)
    have h₂ := over (by positivity : 0 ≤ Δt * ((8 + L) * η))
    have h₃ := over (add_nonneg (mul_nonneg (by positivity : 0 ≤ L * η) (ω_nonneg n)) (w_nonneg n))
    have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left η_time Δt_pos.le) Q_pos.le
    have h₅ : (1 + C * Δt) * ((1 + L * ω n) * (P n * b n)) =
        P (n + 1) * ((1 + C * Δt) * b n) := by
      rw [P_succ]
      ring
    change (1 + C * Δt) * _ + C * Δt * a n ^ 2 + _ + _ ≤ _
    rw [h₅]
    linarith
  · have now := within n_lt.le
    have next := within (Nat.succ_le_of_lt n_lt)
    have step := late n n_lt (small n_lt.le b_le).1 (small n_lt.le b_le).2 (small n_lt b_le').1
    have a_nonneg' := a_nonneg n
    have e_nonneg' := e_nonneg n
    have e_nonneg'' := e_nonneg (n + 1)
    have s_nonneg' := Real.sqrt_nonneg (s n)
    set y := K * (e n + e (n + 1) + √(s n)) + η with y_eq
    have y_nonneg : 0 ≤ y := by positivity
    have split : a (n + 1) ^ 2 ≤ (1 + κ) * (q * a n) ^ 2 + (1 + 1 / κ) * y ^ 2 := by
      refine (pow_le_pow_left₀ (a_nonneg _) (step.trans_eq (add_assoc _ _ _)) 2).trans ?_
      have cross : 2 * (q * a n) * y ≤ κ * (q * a n) ^ 2 + 1 / κ * y ^ 2 := by
        have := mul_nonneg (one_div_pos.mpr κ_pos).le (sq_nonneg (κ * (q * a n) - y))
        have same : 1 / κ * (κ * (q * a n) - y) ^ 2 =
            κ * (q * a n) ^ 2 + 1 / κ * y ^ 2 - 2 * (q * a n) * y := by
          field_simp
          ring
        linarith
      linarith
    have y_sq : y ^ 2 ≤ 4 * K ^ 2 * (e n ^ 2 + e (n + 1) ^ 2 + s n) + 4 * η := by
      have root : K ^ 2 * √(s n) ^ 2 = K ^ 2 * s n := by rw [Real.sq_sqrt (s_nonneg n)]
      rw [y_eq]
      linarith [sq_nonneg (K * e n - K * e (n + 1)), sq_nonneg (K * e n - η),
        sq_nonneg (K * e (n + 1) - η), sq_nonneg (K * e n - K * √(s n)),
        sq_nonneg (K * e (n + 1) - K * √(s n)), sq_nonneg (K * √(s n) - η)]
    have kept := mul_le_mul_of_nonneg_right share (sq_nonneg (a n))
    have squares : e n ^ 2 + e (n + 1) ^ 2 + s n ≤ E * (b n + b (n + 1)) := by
      linarith [s_nonneg n, s_nonneg (n + 1)]
    have h₁ := mul_le_mul_of_nonneg_left (y_sq.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left squares (by positivity : 0 ≤ 4 * K ^ 2)) _))
        (by positivity : 0 ≤ 1 + 1 / κ)
    simp only [K']
    linarith

/-- **An error that is made anew from one a few steps back** stays below one that is made from that
of the last step. The errors `e` keep the share `q < 1` of one from at most `lag + 1` steps before,
and add what came in at that step. In the first `lag` steps they have only a bound. The errors that
bound them keep a greater share `ρ < 1`, and count at most `C` times what comes in. -/
theorem exists_lagged_bound {q : ℝ} (q_pos : 0 < q) (q_lt : q < 1) (lag : ℕ) :
    ∃ ρ ≥ 0, ρ < 1 ∧ ∃ C ≥ 0, ∀ {A : ℝ} {w : ℕ → ℝ}, 0 ≤ A → (∀ n, 0 ≤ w n) →
      ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ a 0 = C * A ∧ (∀ n, a (n + 1) = ρ * a n + C * w n) ∧
        ∀ {e : ℕ → ℝ} {n : ℕ}, (∀ i ≤ n, i < lag ∧ e i ≤ A ∨
          ∃ r, r + 1 ≤ i ∧ i < r + 1 + lag ∧ e i ≤ q * e r + w r) → e n ≤ a n := by
  let ρ : ℝ := 1 - (1 - q) / (lag + 1)
  have part_pos : 0 < (1 - q) / (lag + 1) := div_pos (sub_pos.mpr q_lt) (by positivity)
  have part_le : (1 - q) / (lag + 1) ≤ 1 - q :=
    div_le_self (sub_pos.mpr q_lt).le (by linarith [(Nat.cast_nonneg lag : (0 : ℝ) ≤ lag)])
  have ρ_ge : q ≤ ρ := by
    simp only [ρ]
    linarith
  have ρ_lt : ρ < 1 := by
    simp only [ρ]
    linarith
  have ρ_nonneg : 0 ≤ ρ := q_pos.le.trans ρ_ge
  have keeps : q ≤ ρ ^ (lag + 1) := by
    have bernoulli := one_add_mul_le_pow (a := -((1 - q) / (lag + 1))) (by linarith) (lag + 1)
    refine le_trans ?_ (bernoulli.trans_eq (by simp only [ρ, sub_eq_add_neg]))
    have whole : (lag + 1 : ℝ) * ((1 - q) / (lag + 1)) = 1 - q := by field_simp
    push_cast
    linarith
  refine ⟨ρ, ρ_nonneg, ρ_lt, 1 / q, by positivity, fun {A w} A_nonneg w_nonneg => ?_⟩
  let a : ℕ → ℝ := fun n => Nat.rec (1 / q * A) (fun n a => ρ * a + 1 / q * w n) n
  have next (n : ℕ) : a (n + 1) = ρ * a n + 1 / q * w n := rfl
  have a_nonneg (n : ℕ) : 0 ≤ a n := by
    induction n with
    | zero => exact (by positivity : 0 ≤ 1 / q * A)
    | succ n before =>
      have := w_nonneg n
      rw [next]
      positivity
  have falls (r m : ℕ) : ρ ^ m * a r ≤ a (r + m) := by
    induction m with
    | zero => simp
    | succ m before =>
      have := mul_le_mul_of_nonneg_left before ρ_nonneg
      have := w_nonneg (r + m)
      have : 0 ≤ 1 / q * w (r + m) := by positivity
      rw [← add_assoc, next, pow_succ']
      linarith
  -- over at most `lag + 1` steps they keep the share `q`
  have share {m : ℕ} (m_le : m ≤ lag + 1) : q ≤ ρ ^ m :=
    keeps.trans (pow_le_pow_of_le_one ρ_nonneg ρ_lt.le m_le)
  refine ⟨a, a_nonneg, rfl, next, fun {e n} errors => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n before =>
    rcases errors n le_rfl with ⟨n_lt, small⟩ | ⟨r, r_lt, n_lt, small⟩
    · have kept := (mul_le_mul_of_nonneg_right (share (by omega : n ≤ lag + 1))
        (a_nonneg 0)).trans (falls 0 n)
      have first : q * a 0 = A := by
        change q * (1 / q * A) = A
        field_simp
      rw [zero_add, first] at kept
      exact small.trans kept
    · have own := before r (by omega) fun i i_le => errors i (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, n = r + 1 + m := ⟨n - (r + 1), by omega⟩
      have kept := falls (r + 1) m
      rw [next, mul_add, ← mul_assoc, ← pow_succ] at kept
      have old := mul_le_mul_of_nonneg_right (share (by omega : m + 1 ≤ lag + 1)) (a_nonneg r)
      have new : w r ≤ ρ ^ m * (1 / q * w r) := by
        have := mul_le_mul_of_nonneg_right (share (by omega : m ≤ lag + 1))
          (mul_nonneg (by positivity : 0 ≤ 1 / q) (w_nonneg r))
        rwa [← mul_assoc, mul_one_div_cancel q_pos.ne', one_mul] at this
      have := mul_le_mul_of_nonneg_left own q_pos.le
      linarith

end MicroSimulator

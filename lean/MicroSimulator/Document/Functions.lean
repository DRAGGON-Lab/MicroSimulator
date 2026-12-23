module

public import MicroSimulator.Document.Holds /- Holds -/

/-!
# The bounds of quotients, exponentials, logarithms, and powers are true

These operations are where a rule can go wrong. A quotient, a logarithm, and a power below one are
not Lipschitz at zero, so their bounds ask that what they are taken of stays above a positive number
or is not negative. A square and an exponential grow faster than what they are taken of, and a
quotient grows slower than what is divided.
-/

@[expose] public section

namespace MicroSimulator

open Monomial

variable {κ ξ : Type*} [Fintype κ] [Fintype ξ] {X : Type*} [PseudoEMetricSpace X]
  {q : X → Document.Quantity κ ξ → ℝ} {still : X → ℝ} {x y z : Bound κ ξ} {f g : X → ℝ}

/-! ### Quotients -/

/-- A monomial hides no more than what is left of it over a floor. -/
theorem Monomial.over_eq_top [DecidableEq κ] [DecidableEq ξ] {t : Monomial κ ξ}
    {floor : List (Monomial κ ξ)}
    (finite : ∀ s ∈ floor, ∀ v, s v ≠ ⊤) {v : Document.Quantity κ ξ} (hidden : t v = ⊤) :
    t.over floor v = ⊤ := by
  unfold over
  split_ifs with power
  · obtain ⟨s, s_mem, found⟩ := List.any_eq_true.mp power
    obtain ⟨_, _, below⟩ := of_decide_eq_true found
    exact absurd (top_le_iff.mp (hidden ▸ below v)) (finite s s_mem v)
  · cases found : List.find? _ floor with
    | none => exact hidden
    | some s =>
      have mem := List.mem_of_find?_eq_some found
      change t v - s v = ⊤
      rw [hidden]
      obtain ⟨a, a_eq⟩ := WithTop.ne_top_iff_exists.mp (finite s mem v)
      rw [← a_eq]
      exact WithTop.top_sub_coe

/-- **What is left of a monomial over a floor** bounds the quotient. -/
theorem Holds.exists_value_div_le [DecidableEq κ] [DecidableEq ξ] (holds : Holds q still y g)
    (positive : y.isPositive)
    (q_nonneg : ∀ p, 0 ≤ q p) (t : Monomial κ ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, t.value (q p) / g p ≤ C * (t.over y.floor).value (q p) := by
  obtain ⟨b, b_pos, above⟩ := holds.exists_pos_le positive
  have g_pos p : 0 < g p := b_pos.trans_le (above p)
  unfold over
  split_ifs with power
  · obtain ⟨s, s_mem, found⟩ := List.any_eq_true.mp power
    obtain ⟨v, alone, below⟩ := of_decide_eq_true found
    obtain ⟨c, c_pos, floor⟩ := holds.floor s s_mem
    refine ⟨b⁻¹ + c⁻¹, by positivity, fun p => ?_⟩
    have single (r : Monomial κ ξ) (r_alone : ∀ w, w ≠ v → r w = 0) :
        r.value (q p) = q p v ^ (((r v).untopD 0 : ℚ≥0) : ℝ) :=
      Finset.prod_eq_single v (fun w _ other => by simp [r_alone w other]) (by simp)
    have t_alone w (other : w ≠ v) : t w = 0 := le_antisymm ((below w).trans_eq (alone w other))
      zero_le
    obtain ⟨m, m_eq⟩ := WithTop.ne_top_iff_exists.mp (holds.finite s s_mem v)
    obtain ⟨n, n_eq⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (holds.finite s s_mem v) (below v))
    have n_le : n ≤ m := by
      have := below v
      rw [← m_eq, ← n_eq] at this
      exact_mod_cast this
    have small : t.value (q p) ≤ 1 + s.value (q p) := by
      rw [single t t_alone, single s alone, ← m_eq, ← n_eq, WithTop.untopD_coe, WithTop.untopD_coe]
      have level := q_nonneg p v
      rcases le_total (q p v) 1 with le_one | one_le
      · exact (Real.rpow_le_one level le_one (NNRat.cast_nonneg _)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg level _))
      · exact (Real.rpow_le_rpow_of_exponent_le one_le (NNRat.cast_le.mpr n_le)).trans
          (le_add_of_nonneg_left zero_le_one)
    rw [value_zero, mul_one, div_le_iff₀ (g_pos p), add_mul]
    refine small.trans (add_le_add ?_ ?_)
    · rw [inv_mul_eq_div, one_le_div b_pos]
      exact above p
    · rw [inv_mul_eq_div, le_div_iff₀ c_pos, mul_comm]
      exact floor p
  · split
    · rename_i s found
      have s_mem := List.mem_of_find?_eq_some found
      have divides := List.find?_some found
      obtain ⟨_, below⟩ := of_decide_eq_true divides
      obtain ⟨c, c_pos, floor⟩ := holds.floor s s_mem
      refine ⟨c⁻¹, by positivity, fun p => ?_⟩
      have split : t.value (q p) ≤ value (fun w => t w - s w) (q p) *
          s.value (q p) := by
        unfold value
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun v _ => Real.rpow_nonneg (q_nonneg p v) _) fun v _ => ?_
        obtain ⟨m, m_eq⟩ := WithTop.ne_top_iff_exists.mp (holds.finite s s_mem v)
        rcases eq_or_ne (t v) ⊤ with hidden | seen
        · have zero : s v = 0 := (below v).2.resolve_right (not_not_intro hidden)
          simp [hidden, zero]
        obtain ⟨n, n_eq⟩ := WithTop.ne_top_iff_exists.mp seen
        have m_le : m ≤ n := by
          have := (below v).1
          rw [← m_eq, ← n_eq] at this
          exact_mod_cast this
        dsimp only
        rw [← m_eq, ← n_eq, ← WithTop.coe_sub, WithTop.untopD_coe, WithTop.untopD_coe,
          WithTop.untopD_coe, ← Real.rpow_add_of_nonneg (q_nonneg p v) (NNRat.cast_nonneg _)
          (NNRat.cast_nonneg _), ← NNRat.cast_add, tsub_add_cancel_of_le m_le]
      rw [div_le_iff₀ (g_pos p)]
      calc t.value (q p) ≤ _ := split
        _ ≤ value (fun w => t w - s w) (q p) * (c⁻¹ * g p) :=
            mul_le_mul_of_nonneg_left (by
              rw [inv_mul_eq_div, le_div_iff₀ c_pos, mul_comm]
              exact floor p) (value_nonneg (q_nonneg p))
        _ = _ := by ring
    · refine ⟨b⁻¹, by positivity, fun p => ?_⟩
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ b_pos (above p)) (value_nonneg (q_nonneg p))

/-- **A quotient** grows with what is left of the monomials. -/
theorem Grows.div [DecidableEq κ] [DecidableEq ξ] {list : List (Monomial κ ξ)}
    (grows : Grows q still list f)
    (holds : Holds q still y g) (positive : y.isPositive) (q_nonneg : ∀ p, 0 ≤ q p) :
    Grows q still (list.map (·.over y.floor)).dedup fun p => f p / g p := by
  obtain ⟨b, b_pos, above⟩ := holds.exists_pos_le positive
  have sums : ∀ rest ⊆ list, ∃ D : ℝ, 0 ≤ D ∧ ∀ p,
      total rest (q p) / g p ≤ D * total (list.map (·.over y.floor)).dedup (q p) := by
    intro rest
    induction rest with
    | nil => exact fun _ => ⟨0, le_rfl, fun p => by simp [total]⟩
    | cons t rest step =>
      intro subset
      obtain ⟨D, D_nonneg, bound⟩ := step fun _ mem => subset (List.mem_cons_of_mem _ mem)
      obtain ⟨E, E_nonneg, one⟩ := holds.exists_value_div_le positive q_nonneg t
      refine ⟨E + D, add_nonneg E_nonneg D_nonneg, fun p => ?_⟩
      have sum : total (t :: rest) (q p) = t.value (q p) + total rest (q p) := by simp [total]
      rw [sum, add_div, add_mul]
      exact add_le_add ((one p).trans (mul_le_mul_of_nonneg_left (value_le_total (q_nonneg p)
        (List.mem_dedup.mpr (List.mem_map_of_mem (f := (·.over y.floor))
          (subset List.mem_cons_self)))) E_nonneg)) (bound p)
  intro K
  obtain ⟨C, C_nonneg, bound⟩ := grows K
  obtain ⟨D, D_nonneg, quotient⟩ := sums list fun _ => id
  refine ⟨C * D, mul_nonneg C_nonneg D_nonneg, fun p near within => ?_⟩
  have hides : Within list (q p) K := fun t t_mem v hidden =>
    within _ (List.mem_dedup.mpr (List.mem_map_of_mem (f := (·.over y.floor)) t_mem)) v
      (over_eq_top holds.finite hidden)
  calc f p / g p ≤ C * total list (q p) / g p :=
        div_le_div_of_nonneg_right (bound p near hides) (b_pos.le.trans (above p))
    _ = C * (total list (q p) / g p) := mul_div_assoc _ _ _
    _ ≤ C * (D * _) := mul_le_mul_of_nonneg_left (quotient p) C_nonneg
    _ = _ := (mul_assoc _ _ _).symm

/-- **The bound of a quotient.** -/
protected theorem Holds.div [DecidableEq κ] [DecidableEq ξ] (first : Holds q still x f)
    (second : Holds q still y g)
    (q_nonneg : ∀ p, 0 ≤ q p) (eq : x.div y = some z) : Holds q still z fun p => f p / g p := by
  unfold Bound.div at eq
  split at eq
  · simp at eq
  rename_i b b_mem
  split_ifs at eq with sign
  have b_pos : (0 : ℝ) < b := by exact_mod_cast not_le.mp sign
  have above := second.least b b_mem
  have g_pos p : 0 < g p := b_pos.trans_le (above p)
  have positive : y.isPositive := by simp [Bound.isPositive, b_mem, not_le.mp sign]
  have inverse : Holds q still ⟨some (y.greatest.elim 0 (·⁻¹)), some b⁻¹, [0], [], []⟩
      fun p => (g p)⁻¹ := by
    refine ⟨LocallyLipschitz.contDiffAt_comp (φ := fun a => a⁻¹) second.lipschitz
      fun p => contDiffAt_inv ℝ (g_pos p).ne', ?_, ?_, ?_, ?_, by simp, by simp⟩
    · intro a a_mem p
      obtain rfl : y.greatest.elim 0 (·⁻¹) = a := by simpa using a_mem
      rcases greatest : y.greatest with _ | c
      · simpa using (g_pos p).le
      · simpa using inv_anti₀ (g_pos p) (second.greatest c greatest p)
    · intro a a_mem p
      obtain rfl : b⁻¹ = a := by simpa using a_mem
      simpa using inv_anti₀ b_pos (above p)
    · exact .of_le (b : ℝ)⁻¹ fun p => inv_anti₀ b_pos (above p)
    · exact .of_nonpos fun p => neg_nonpos.mpr (inv_nonneg.mpr (g_pos p).le)
  have product := first.mul q_nonneg inverse
  simp only [← div_eq_mul_inv] at product
  obtain rfl := Option.some.inj eq
  exact { product with
    rise := first.rise.div second positive q_nonneg
    fall := (first.fall.div second positive q_nonneg).mono fun p => (neg_div _ _).ge }

/-! ### Exponentials and logarithms -/

/-- **The bound of an exponential.** -/
protected theorem Holds.exp (holds : Holds q still x f) (q_nonneg : ∀ p, 0 ≤ q p) :
    Holds q still x.exp fun p => Real.exp (f p) where
  lipschitz := LocallyLipschitz.contDiffAt_comp holds.lipschitz
    fun _ => Real.contDiff_exp.contDiffAt
  least a a_mem p := by
    obtain rfl := Option.some.inj a_mem
    rcases least : x.least with _ | a
    · simpa using (Real.exp_pos _).le
    simp only [Option.elim_some]
    have below := holds.least a least p
    split_ifs with sign
    · simpa using (Rat.cast_nonneg.mpr sign).trans below
    · push_cast
      rw [inv_le_comm₀ (by positivity) (Real.exp_pos _), ← Real.exp_neg]
      calc Real.exp (-f p) ≤ Real.exp (⌈-a⌉₊ * 1) := Real.exp_le_exp.mpr (by
            have : (-a : ℝ) ≤ ⌈-a⌉₊ := by exact_mod_cast Nat.le_ceil (-a)
            linarith)
        _ = Real.exp 1 ^ ⌈-a⌉₊ := Real.exp_nat_mul 1 _
        _ ≤ 3 ^ ⌈-a⌉₊ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  greatest b b_mem p := by
    obtain ⟨a, a_mem, rfl⟩ := Option.map_eq_some_iff.mp b_mem
    push_cast
    calc Real.exp (f p) ≤ Real.exp (⌈a⌉₊ * 1) := Real.exp_le_exp.mpr (by
          have : (a : ℝ) ≤ ⌈a⌉₊ := by exact_mod_cast Nat.le_ceil a
          linarith [holds.greatest a a_mem p])
      _ = Real.exp 1 ^ ⌈a⌉₊ := Real.exp_nat_mul 1 _
      _ ≤ 3 ^ ⌈a⌉₊ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  rise := by
    intro K
    obtain ⟨C, C_nonneg, bound⟩ := holds.rise K
    let M : ℝ := (x.rise.map fun t => ∏ v, max 1 K ^ (((t v).untopD 0 : ℚ≥0) : ℝ)).sum
    refine ⟨Real.exp (C * M), (Real.exp_pos _).le, fun p near within => ?_⟩
    have limited : ∀ t ∈ x.rise, ∀ v, t v ≠ 0 → q p v ≤ K := fun t t_mem v v_mem =>
      within t.unbounded (List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem t_mem))) v
        (ite_eq_right v_mem)
    have hides : Within x.rise (q p) K := fun t t_mem v hidden =>
      limited t t_mem v (by simp [hidden])
    have sum : total x.rise (q p) ≤ M := List.sum_le_sum fun t t_mem =>
      Finset.prod_le_prod₀ (fun v _ => Real.rpow_nonneg (q_nonneg p v) _) fun v _ => by
        by_cases v_mem : t v = 0
        · simp [v_mem]
        · exact Real.rpow_le_rpow (q_nonneg p v)
            ((limited t t_mem v v_mem).trans (le_max_right _ _)) (NNRat.cast_nonneg _)
    have one_le : 1 ≤ total x.exp.rise (q p) := by
      have := value_le_total (t := (0 : Monomial κ ξ)) (q_nonneg p)
        (List.mem_dedup.mpr (List.mem_cons_self (l := x.rise.map (·.unbounded))))
      rwa [value_zero] at this
    calc Real.exp (f p) ≤ Real.exp (C * M) := Real.exp_le_exp.mpr
          ((bound p near hides).trans (mul_le_mul_of_nonneg_left sum C_nonneg))
      _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le one_le
  fall := .of_nonpos fun _ => neg_nonpos.mpr (Real.exp_pos _).le
  finite := by simp [Bound.exp]
  floor := by simp [Bound.exp]

/-- **The bound of a logarithm.** -/
protected theorem Holds.log (holds : Holds q still x f) (eq : x.log = some z) :
    Holds q still z fun p => Real.log (f p) := by
  unfold Bound.log at eq
  split at eq
  · simp at eq
  rename_i a a_mem
  split_ifs at eq with sign
  obtain rfl := Option.some.inj eq
  have a_pos : (0 : ℝ) < a := by exact_mod_cast not_le.mp sign
  have above := holds.least a a_mem
  have f_pos p : 0 < f p := a_pos.trans_le (above p)
  have below p : 1 - (a : ℝ)⁻¹ ≤ Real.log (f p) :=
    (Real.one_sub_inv_le_log_of_pos a_pos).trans (Real.log_le_log a_pos (above p))
  refine ⟨LocallyLipschitz.contDiffAt_comp holds.lipschitz
    fun p => Real.contDiffAt_log.mpr (f_pos p).ne', ?_, ?_, ?_, ?_, by simp, by simp⟩
  · intro b b_mem p
    obtain rfl := Option.some.inj b_mem
    simpa using below p
  · intro b b_mem p
    obtain ⟨c, c_mem, rfl⟩ := Option.map_eq_some_iff.mp b_mem
    push_cast
    exact (Real.log_le_sub_one_of_pos (f_pos p)).trans
      (sub_le_sub_right (holds.greatest c c_mem p) 1)
  · exact holds.rise.mono fun p =>
      (Real.log_le_sub_one_of_pos (f_pos p)).trans (sub_le_self _ zero_le_one)
  · exact .of_le (-(1 - (a : ℝ)⁻¹)) fun p => neg_le_neg (below p)

/-! ### Powers -/

/-- A power lies between the whole powers around it, on the side of the lesser. -/
private theorem min_pow_le_rpow {a : ℝ} (a_nonneg : 0 ≤ a) {p : ℚ} (p_pos : 0 < p) :
    min (a ^ ⌊p⌋₊) (a ^ ⌈p⌉₊) ≤ a ^ (p : ℝ) := by
  have p_pos' : (0 : ℝ) < p := by exact_mod_cast p_pos
  rcases a_nonneg.eq_or_lt with rfl | a_pos
  · have : ⌈p⌉₊ ≠ 0 := (Nat.ceil_pos.mpr p_pos).ne'
    simp [this, Real.zero_rpow p_pos'.ne']
  rw [← Real.rpow_natCast, ← Real.rpow_natCast]
  rcases le_total a 1 with small | large
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge a_pos small
      (by exact_mod_cast Nat.le_ceil p))
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le large
      (by exact_mod_cast Nat.floor_le p_pos.le))

/-- A power lies between the whole powers around it, on the side of the greater. -/
private theorem rpow_le_max_pow {a : ℝ} (a_nonneg : 0 ≤ a) {p : ℚ} (p_pos : 0 < p) :
    a ^ (p : ℝ) ≤ max (a ^ ⌊p⌋₊) (a ^ ⌈p⌉₊) := by
  have p_pos' : (0 : ℝ) < p := by exact_mod_cast p_pos
  rcases a_nonneg.eq_or_lt with rfl | a_pos
  · rw [Real.zero_rpow p_pos'.ne']
    positivity
  rw [← Real.rpow_natCast, ← Real.rpow_natCast]
  rcases le_total a 1 with small | large
  · exact (Real.rpow_le_rpow_of_exponent_ge a_pos small
      (by exact_mod_cast Nat.floor_le p_pos.le)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le large
      (by exact_mod_cast Nat.le_ceil p)).trans (le_max_right _ _)

/-- A negative power as a positive one of the inverse. -/
private theorem rpow_eq_inv {a : ℝ} (a_pos : 0 < a) (p : ℚ) :
    a ^ (p : ℝ) = a⁻¹ ^ ((-p : ℚ) : ℝ) := by
  rw [Rat.cast_neg, Real.inv_rpow a_pos.le, Real.rpow_neg a_pos.le, inv_inv]

/-- **The bound of a power.** -/
protected theorem Holds.pow (holds : Holds q still x f) (q_nonneg : ∀ p, 0 ≤ q p) {p : ℚ}
    (eq : x.pow p = some z) : Holds q still z fun point => f point ^ (p : ℝ) := by
  unfold Bound.pow at eq
  dsimp only at eq
  split_ifs at eq with zero negative positive nonneg low whole even
  · obtain rfl := Option.some.inj eq
    subst zero
    simpa using Holds.constant (q := q) (still := still) 1
  · -- a negative power
    obtain rfl := Option.some.inj eq
    obtain ⟨a, a_mem, a_sign⟩ := (Option.any_eq_true _ _).mp positive
    have a_pos : (0 : ℝ) < a := by exact_mod_cast of_decide_eq_true a_sign
    have f_pos point : 0 < f point := a_pos.trans_le (holds.least a a_mem point)
    have exponent : 0 < -p := neg_pos.mpr negative
    have most point : f point ^ (p : ℝ) ≤ max 1 ((a : ℝ)⁻¹ ^ ⌈-p⌉₊) := by
      have inv_le : (f point)⁻¹ ≤ (a : ℝ)⁻¹ := inv_anti₀ a_pos (holds.least a a_mem point)
      rw [rpow_eq_inv (f_pos point)]
      refine (Real.rpow_le_rpow (inv_nonneg.mpr (f_pos point).le) inv_le
        (by exact_mod_cast exponent.le)).trans ?_
      rcases le_total (a : ℝ)⁻¹ 1 with small | large
      · exact (Real.rpow_le_one (by positivity) small (by exact_mod_cast exponent.le)).trans
          (le_max_left _ _)
      · rw [← Real.rpow_natCast]
        exact (Real.rpow_le_rpow_of_exponent_le large
          (by exact_mod_cast Nat.le_ceil (-p))).trans (le_max_right _ _)
    refine ⟨LocallyLipschitz.contDiffAt_comp (φ := fun b => b ^ (p : ℝ)) holds.lipschitz
      fun point => Real.contDiffAt_rpow_const_of_ne (f_pos point).ne', ?_, ?_,
      .of_le _ most, .of_nonpos fun point => neg_nonpos.mpr (Real.rpow_nonneg (f_pos point).le _),
      by simp, by simp⟩
    · intro b b_mem point
      obtain rfl := Option.some.inj b_mem
      rcases greatest : x.greatest with _ | c
      · simpa using Real.rpow_nonneg (f_pos point).le _
      have f_le := holds.greatest c greatest point
      have c_pos : (0 : ℝ) < c := (f_pos point).trans_le f_le
      simp only [Option.elim_some]
      push_cast
      rw [rpow_eq_inv (f_pos point)]
      refine le_trans ?_ (Real.rpow_le_rpow (inv_nonneg.mpr c_pos.le)
        (inv_anti₀ (f_pos point) f_le) (by exact_mod_cast exponent.le))
      rcases le_total (c : ℝ)⁻¹ 1 with small | large
      · rw [← Real.rpow_natCast]
        exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge (by positivity) small
          (by exact_mod_cast Nat.le_ceil (-p)))
      · exact (min_le_left _ _).trans (Real.one_le_rpow large (by exact_mod_cast exponent.le))
    · intro b b_mem point
      obtain ⟨c, c_mem, rfl⟩ := Option.map_eq_some_iff.mp b_mem
      obtain rfl : a = c := Option.some.inj (a_mem.symm.trans c_mem)
      push_cast
      exact most point
  · -- a positive power of what is not negative
    obtain rfl := Option.some.inj eq
    have p_pos : 0 < p := lt_of_le_of_ne (not_lt.mp negative) (Ne.symm zero)
    have cast : ((p.toNNRat : ℚ≥0) : ℝ) = p := by
      rw [← Rat.cast_nnratCast, Rat.coe_toNNRat p p_pos.le]
    have ne_zero : p.toNNRat ≠ 0 := (Rat.toNNRat_pos.mpr p_pos).ne'
    have f_nonneg := holds.nonneg nonneg
    refine ⟨LocallyLipschitz.contDiffAt_comp (φ := fun b => b ^ (p : ℝ)) holds.lipschitz
      fun point => ?_, ?_, ?_, ?_,
      .of_nonpos fun point => neg_nonpos.mpr (Real.rpow_nonneg (f_nonneg point) _), ?_, ?_⟩
    · rcases le_or_gt 1 p with high | below
      · exact Real.contDiffAt_rpow_const (n := 1) (.inr (by exact_mod_cast high))
      · obtain ⟨a, a_pos, above⟩ := holds.exists_pos_le
          (not_not.mp fun not_positive => low ⟨below, not_positive⟩)
        exact Real.contDiffAt_rpow_const_of_ne (a_pos.trans_le (above point)).ne'
    · intro b b_mem point
      obtain ⟨a, a_mem, rfl⟩ := Option.map_eq_some_iff.mp b_mem
      have a_nonneg : (0 : ℝ) ≤ a := by
        obtain ⟨a', a'_mem, sign⟩ := (Option.any_eq_true _ _).mp nonneg
        obtain rfl : a = a' := Option.some.inj (a_mem.symm.trans a'_mem)
        exact_mod_cast of_decide_eq_true sign
      push_cast
      exact (min_pow_le_rpow a_nonneg p_pos).trans (Real.rpow_le_rpow a_nonneg
        (holds.least a a_mem point) (by exact_mod_cast p_pos.le))
    · intro b b_mem point
      obtain ⟨a, a_mem, rfl⟩ := Option.map_eq_some_iff.mp b_mem
      have below := holds.greatest a a_mem point
      push_cast
      exact (Real.rpow_le_rpow (f_nonneg point) below (by exact_mod_cast p_pos.le)).trans
        (rpow_le_max_pow ((f_nonneg point).trans below) p_pos)
    · simpa only [cast] using holds.rise.rpow q_nonneg f_nonneg ne_zero
    · intro t t_mem v
      obtain ⟨s, s_mem, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp t_mem)
      exact WithTop.mul_ne_top (holds.finite s s_mem v) WithTop.coe_ne_top
    · intro t t_mem
      obtain ⟨s, s_mem, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp t_mem)
      obtain ⟨c, c_pos, below⟩ := holds.floor s s_mem
      refine ⟨c ^ (p : ℝ), Real.rpow_pos_of_pos c_pos _, fun point => ?_⟩
      have s_nonneg : 0 ≤ s.value (q point) := value_nonneg (q_nonneg point)
      rw [value_pow (q_nonneg point) ne_zero, cast, ← Real.mul_rpow c_pos.le s_nonneg]
      exact Real.rpow_le_rpow (by positivity) (below point) (by exact_mod_cast p_pos.le)
  all_goals
    have p_pos : 0 < p := lt_of_le_of_ne (not_lt.mp negative) (Ne.symm zero)
    have num_pos : 0 < p.num := Rat.num_pos.mpr p_pos
    obtain ⟨n, n_eq⟩ := Int.eq_ofNat_of_zero_le num_pos.le
    have p_eq : p = n := by
      rw [← Rat.coe_int_num_of_den_eq_one whole, n_eq]
      simp
    have n_ne : n ≠ 0 := by
      rintro rfl
      simp [n_eq] at num_pos
    have cast : ((p.toNNRat : ℚ≥0) : ℝ) = n := by
      rw [← Rat.cast_nnratCast, Rat.coe_toNNRat p p_pos.le, p_eq]
      simp
    have ne_zero : p.toNNRat ≠ 0 := (Rat.toNNRat_pos.mpr p_pos).ne'
    have power (b : ℝ) : b ^ (p : ℝ) = b ^ n := by
      rw [p_eq, Rat.cast_natCast, Real.rpow_natCast]
    have lipschitz : LocallyLipschitz fun point => f point ^ n :=
      LocallyLipschitz.contDiffAt_comp (φ := fun b => b ^ n) holds.lipschitz
        fun _ => (contDiff_id.pow n).contDiffAt
    have rises := (holds.rise.positive q_nonneg).rpow q_nonneg (fun _ => le_max_right _ _) ne_zero
    have falls := (holds.fall.positive q_nonneg).rpow q_nonneg (fun _ => le_max_right _ _) ne_zero
    simp only [cast, Real.rpow_natCast] at rises falls
    simp only [power]
    obtain rfl := Option.some.inj eq
  · -- an even power
    have n_even : Even n := by
      rw [n_eq] at even
      exact Nat.even_iff.mpr (by exact_mod_cast even)
    have sums := ((holds.rise.positive q_nonneg).add q_nonneg
      (holds.fall.positive q_nonneg)).rpow q_nonneg
      (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) ne_zero
    simp only [cast, Real.rpow_natCast] at sums
    refine ⟨lipschitz, ?_, by simp, ?_,
      .of_nonpos fun point => neg_nonpos.mpr (n_even.pow_nonneg _), by simp, by simp⟩
    · intro b b_mem point
      obtain rfl := Option.some.inj b_mem
      simpa using n_even.pow_nonneg (f point)
    · refine sums.mono fun point => ?_
      rw [← n_even.pow_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le'.mpr ⟨?_, ?_⟩) n
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
      · exact (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))
  · -- an odd power
    have n_odd : Odd n := by
      rw [n_eq] at even
      exact Nat.odd_iff.mpr (by omega)
    exact ⟨lipschitz, by simp, by simp, rises.mono fun point => n_odd.strictMono_pow.monotone
      (le_max_left _ _), falls.mono fun point => by
        rw [← n_odd.neg_pow]
        exact n_odd.strictMono_pow.monotone (le_max_left _ _), by simp, by simp⟩

end MicroSimulator

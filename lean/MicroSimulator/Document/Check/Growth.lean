module

public import MicroSimulator.Document.Check.Bound /- Monomial, products, over -/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real /- rpow -/

/-!
# What it means to grow with monomials

`Bound` lists monomials for a value. `Grows` says what such a list means. Let `q` give each quantity
a level that is not negative at every point `p`, and let `f` be a value that depends on `p`. Then
`f` grows with the monomials `t₁, …, tₙ` when a constant `C` has

  `f(p) ≤ C (t₁(q) + ⋯ + tₙ(q))`.

One thing loosens this. A monomial may give a quantity an infinite exponent, as that of `exp a`
does, and says nothing of how `f` grows with it. The constant may therefore depend on a number `K`
that bounds such quantities.

This is what a proof that nothing runs away needs. It bounds the quantities one loop after another,
and when it comes to a loop, whatever feeds the loop from outside is already below some `K`.

Sums, products, and powers of values that grow with monomials grow with the sums, products, and
powers of the monomials. A quotient grows with what is left of each monomial over the floor of the
divisor.
-/

@[expose] public section

namespace MicroSimulator

variable {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π]

namespace Monomial

/-- **The value of a monomial** at the levels `q`, where an infinite exponent counts as zero. -/
noncomputable def value (t : Monomial κ ξ π) (q : Document.Quantity κ ξ π → ℝ) : ℝ :=
  ∏ v, q v ^ (((t v).untopD 0 : ℚ≥0) : ℝ)

variable {t s : Monomial κ ξ π} {q : Document.Quantity κ ξ π → ℝ}

/-- A monomial is not negative. -/
theorem value_nonneg (q_nonneg : 0 ≤ q) : 0 ≤ t.value q :=
  Finset.prod_nonneg fun v _ => Real.rpow_nonneg (q_nonneg v) _

/-- The monomial with no quantity is one. -/
@[simp]
theorem value_zero : value (0 : Monomial κ ξ π) q = 1 :=
  Finset.prod_eq_one fun v _ => by simp

/-- The monomial of one quantity is its level. -/
@[simp]
theorem value_of [DecidableEq κ] [DecidableEq ξ] [DecidableEq π] (v : Document.Quantity κ ξ π) :
    (of v).value q = q v := by
  refine (Finset.prod_eq_single v (fun w _ other => ?_) (by simp)).trans ?_
  · simp [of, other]
  · simp [of]

/-- **A monomial of a total power of at most one** in the quantities of a set is at most a multiple
of one more than their sum, where its other quantities are at most `K`. -/
theorem value_le_of_sum_le {few : Finset (Document.Quantity κ ξ π)} (K : ℝ) (q_nonneg : 0 ≤ q)
    (total_le : ∑ w ∈ few, t w ≤ 1) (outside : ∀ w, t w ≠ 0 → w ∉ few → q w ≤ K) :
    t.value q ≤ (∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ)) * (1 + ∑ w ∈ few, q w) := by
  classical
  set S := ∑ w ∈ few, q w with S_eq
  have S_nonneg : 0 ≤ S := Finset.sum_nonneg fun w _ => q_nonneg w
  have one_le (w) : 1 ≤ max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ) :=
    Real.one_le_rpow (le_max_left _ _) (NNRat.cast_nonneg _)
  have finite : ∀ w ∈ few, t w ≠ ⊤ := fun w w_mem infinite => by
    have := (Finset.single_le_sum (f := t) (fun _ _ => zero_le) w_mem).trans total_le
    rw [infinite] at this
    exact absurd (top_le_iff.mp this) WithTop.one_ne_top
  have exponent : ∑ w ∈ few, (((t w).untopD 0 : ℚ≥0) : ℝ) ≤ 1 := by
    have lift : ((∑ w ∈ few, (t w).untopD 0 : ℚ≥0) : WithTop ℚ≥0) ≤ 1 := by
      rw [WithTop.coe_sum]
      refine (Finset.sum_congr rfl fun w w_mem => ?_).trans_le total_le
      obtain ⟨a, a_eq⟩ := WithTop.ne_top_iff_exists.mp (finite w w_mem)
      rw [← a_eq, WithTop.untopD_coe]
    have small : ∑ w ∈ few, (t w).untopD 0 ≤ 1 := by exact_mod_cast lift
    refine (map_sum (NNRat.castHom ℝ) _ _).symm.trans_le ?_
    exact (NNRat.cast_le.mpr small).trans_eq NNRat.cast_one
  unfold value
  calc ∏ w, q w ^ (((t w).untopD 0 : ℚ≥0) : ℝ)
      ≤ ∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ) *
          (if w ∈ few then (1 + S) ^ (((t w).untopD 0 : ℚ≥0) : ℝ) else 1) := by
        refine Finset.prod_le_prod₀ (fun w _ => Real.rpow_nonneg (q_nonneg w) _) fun w _ => ?_
        split_ifs with inside
        · refine (Real.rpow_le_rpow (q_nonneg w) ?_ (NNRat.cast_nonneg _)).trans
            (le_mul_of_one_le_left (by positivity) (one_le w))
          exact (Finset.single_le_sum (f := q) (fun w _ => q_nonneg w) inside).trans
            (le_add_of_nonneg_left zero_le_one)
        · rw [mul_one]
          by_cases absent : t w = 0
          · simp [absent]
          refine Real.rpow_le_rpow (q_nonneg w) ((outside w absent inside).trans (le_max_right _ _))
            (NNRat.cast_nonneg _)
    _ = (∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ)) *
          (1 + S) ^ ∑ w ∈ few, (((t w).untopD 0 : ℚ≥0) : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
          Real.rpow_sum_of_pos (by linarith : 0 < 1 + S)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun w _ => zero_le_one.trans (one_le w))
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + S) exponent

/-- What no infinite exponent of a list hides is at most `K`. -/
def Within (list : List (Monomial κ ξ π)) (q : Document.Quantity κ ξ π → ℝ) (K : ℝ) : Prop :=
  ∀ t ∈ list, ∀ v, t v = ⊤ → q v ≤ K

/-- The sum of the monomials of a list. -/
noncomputable def total (list : List (Monomial κ ξ π)) (q : Document.Quantity κ ξ π → ℝ) : ℝ :=
  (list.map fun t => t.value q).sum

/-- A sum of monomials is not negative. -/
theorem total_nonneg {list : List (Monomial κ ξ π)} (q_nonneg : 0 ≤ q) : 0 ≤ total list q :=
  List.sum_nonneg fun a a_mem => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp a_mem
    exact value_nonneg q_nonneg

/-- A monomial is at most the sum of a list that has it. -/
theorem value_le_total {list : List (Monomial κ ξ π)} (q_nonneg : 0 ≤ q) (t_mem : t ∈ list) :
    t.value q ≤ total list q :=
  List.single_le_sum (fun a a_mem => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp a_mem
    exact value_nonneg q_nonneg) _ (List.mem_map_of_mem t_mem)

/-- A sum of monomials is greater for greater quantities. -/
theorem total_mono (list : List (Monomial κ ξ π))
    {q y : Document.Quantity κ ξ π → ℝ} (q_nonneg : 0 ≤ q) (le : q ≤ y) :
    total list q ≤ total list y :=
  List.sum_le_sum fun _ _ => Finset.prod_le_prod₀
    (fun w _ => Real.rpow_nonneg (q_nonneg w) _)
    fun w _ => Real.rpow_le_rpow (q_nonneg w) (le w) (NNRat.cast_nonneg _)

/-- A bound on each monomial of a list bounds their sum. -/
theorem total_le {list list' : List (Monomial κ ξ π)} {K : ℝ}
    (each : ∀ t ∈ list, ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, 0 ≤ q → Within list' q K → t.value q ≤ C * total list' q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, 0 ≤ q → Within list' q K → total list q ≤ C * total list' q := by
  induction list with
  | nil => exact ⟨0, le_rfl, fun q _ _ => by simp [total]⟩
  | cons t list step =>
    obtain ⟨C, C_nonneg, first⟩ := each t List.mem_cons_self
    obtain ⟨D, D_nonneg, rest⟩ := step fun s s_mem => each s (List.mem_cons_of_mem _ s_mem)
    refine ⟨C + D, add_nonneg C_nonneg D_nonneg, fun q q_nonneg within => ?_⟩
    have sum : total (t :: list) q = t.value q + total list q := by simp [total]
    rw [sum, add_mul]
    exact add_le_add (first q q_nonneg within) (rest q q_nonneg within)

/-- **A product of two monomials** is at most a multiple of the monomial of their sum, where what
that hides is at most `K`. -/
theorem value_mul_le (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Document.Quantity κ ξ π → ℝ, 0 ≤ q →
    (∀ v, (s + t) v = ⊤ → q v ≤ K) → s.value q * t.value q ≤ C * (s + t).value q := by
  let e (v : Document.Quantity κ ξ π) : ℝ :=
    (((s v).untopD 0 : ℚ≥0) : ℝ) + (((t v).untopD 0 : ℚ≥0) : ℝ)
  have e_nonneg : ∀ v, 0 ≤ e v := fun v => by positivity
  refine ⟨∏ v, max 1 K ^ e v, Finset.prod_nonneg fun v _ =>
    Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _, fun q q_nonneg within => ?_⟩
  unfold value
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun v _ => mul_nonneg (Real.rpow_nonneg (q_nonneg v) _)
    (Real.rpow_nonneg (q_nonneg v) _)) fun v _ => ?_
  rw [← Real.rpow_add_of_nonneg (q_nonneg v) (by positivity) (by positivity)]
  have large : 1 ≤ max 1 K ^ e v := Real.one_le_rpow (le_max_left _ _) (e_nonneg v)
  by_cases hidden : (s + t) v = ⊤
  · rw [hidden]
    simp only [WithTop.untopD_top, NNRat.cast_zero, Real.rpow_zero, mul_one]
    exact Real.rpow_le_rpow (q_nonneg v) ((within v hidden).trans (le_max_right _ _)) (e_nonneg v)
  · have finite := WithTop.add_ne_top.mp hidden
    obtain ⟨a, a_eq⟩ := WithTop.ne_top_iff_exists.mp finite.1
    obtain ⟨b, b_eq⟩ := WithTop.ne_top_iff_exists.mp finite.2
    have sum : (((s + t) v).untopD 0 : ℚ≥0) = a + b := by
      rw [Pi.add_apply, ← a_eq, ← b_eq, ← WithTop.coe_add, WithTop.untopD_coe]
    rw [sum, ← a_eq, ← b_eq, WithTop.untopD_coe, WithTop.untopD_coe, NNRat.cast_add]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (q_nonneg v) _)
      (by simpa [e, ← a_eq, ← b_eq] using large)

/-- The monomial of a sum is the product, where neither has an infinite exponent. -/
theorem value_add (q_nonneg : 0 ≤ q) (s_finite : ∀ v, s v ≠ ⊤) (t_finite : ∀ v, t v ≠ ⊤) :
    (s + t).value q = s.value q * t.value q := by
  unfold value
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨a, a_eq⟩ := WithTop.ne_top_iff_exists.mp (s_finite v)
  obtain ⟨b, b_eq⟩ := WithTop.ne_top_iff_exists.mp (t_finite v)
  rw [Pi.add_apply, ← a_eq, ← b_eq, ← WithTop.coe_add, WithTop.untopD_coe, WithTop.untopD_coe,
    WithTop.untopD_coe, NNRat.cast_add,
    Real.rpow_add_of_nonneg (q_nonneg v) (NNRat.cast_nonneg _) (NNRat.cast_nonneg _)]

/-- **A power of a monomial** is the monomial of the power. -/
theorem value_pow (q_nonneg : 0 ≤ q) {p : ℚ≥0} (p_ne_zero : p ≠ 0) :
    (t.pow p).value q = t.value q ^ (p : ℝ) := by
  unfold value
  rw [← Real.finsetProd_rpow _ _ fun v _ => Real.rpow_nonneg (q_nonneg v) _]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Real.rpow_mul (q_nonneg v)]
  congr 1
  unfold pow
  rcases hidden : t v with _ | a
  · have top : (⊤ : WithTop ℚ≥0) * (p : WithTop ℚ≥0) = ⊤ :=
      WithTop.top_mul (by exact_mod_cast p_ne_zero)
    change (((⊤ * (p : WithTop ℚ≥0) : WithTop ℚ≥0).untopD 0 : ℚ≥0) : ℝ) =
      (((⊤ : WithTop ℚ≥0).untopD 0 : ℚ≥0) : ℝ) * p
    rw [top]
    simp
  · change ((((a : WithTop ℚ≥0) * (p : WithTop ℚ≥0)).untopD 0 : ℚ≥0) : ℝ) = (a : ℝ) * p
    rw [← WithTop.coe_mul, WithTop.untopD_coe, NNRat.cast_mul]

omit [Fintype κ] [Fintype ξ] [Fintype π] in
/-- A power hides what the monomial hides. -/
theorem pow_eq_top {p : ℚ≥0} (p_ne_zero : p ≠ 0) {v : Document.Quantity κ ξ π} (hidden : t v = ⊤) :
    t.pow p v = ⊤ := by
  unfold pow
  rw [hidden]
  exact WithTop.top_mul (by exact_mod_cast p_ne_zero)

/-- A sum of monomials to a power is at most a multiple of the sum of their powers. -/
theorem total_rpow_le {p : ℚ≥0}
    (p_ne_zero : p ≠ 0) (list : List (Monomial κ ξ π)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, 0 ≤ q → total list q ^ (p : ℝ) ≤ C * total ((list.map (·.pow p)).dedup) q := by
  have p_pos : (0 : ℝ) < p := NNRat.cast_pos.mpr (pos_of_ne_zero p_ne_zero)
  refine ⟨(list.length : ℝ) ^ (p : ℝ), by positivity, fun q nonneg => ?_⟩
  rcases eq_or_ne list [] with rfl | nonempty
  · simp [total, Real.zero_rpow p_pos.ne']
  obtain ⟨t, t_mem, most⟩ : ∃ t ∈ list, ∀ s ∈ list, s.value q ≤ t.value q := by
    have := list.toFinset.exists_max_image (fun t => t.value q)
      (List.toFinset_nonempty_iff _ |>.mpr nonempty)
    simpa using this
  have sum : total list q ≤ list.length * t.value q := by
    have := List.sum_le_length_nsmul (list.map fun t => t.value q) (t.value q) (by simpa using most)
    simpa [total, nsmul_eq_mul] using this
  calc total list q ^ (p : ℝ) ≤ (list.length * t.value q) ^ (p : ℝ) :=
        Real.rpow_le_rpow (total_nonneg nonneg) sum p_pos.le
    _ = (list.length : ℝ) ^ (p : ℝ) * (t.pow p).value q := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (value_nonneg nonneg), value_pow nonneg p_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (value_le_total nonneg
        (List.mem_dedup.mpr (List.mem_map_of_mem (f := (·.pow p)) t_mem))) (by positivity)

end Monomial

open Monomial

variable {X : Type*} (q : X → Document.Quantity κ ξ π → ℝ)

/-- **A value grows with monomials**: where what they hide is at most `K`, a multiple of their sum
bounds it. -/
def Grows (list : List (Monomial κ ξ π)) (f : X → ℝ) : Prop :=
  ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Within list (q p) K → f p ≤ C * total list (q p)

variable {q} {list list' : List (Monomial κ ξ π)} {f g : X → ℝ}

namespace Grows

/-- What is below a value grows no faster. -/
theorem mono (grows : Grows q list f) (below : ∀ p, g p ≤ f p) : Grows q list g :=
  fun K => (grows K).imp fun _ ⟨C_nonneg, bound⟩ =>
    ⟨C_nonneg, fun p within => (below p).trans (bound p within)⟩

/-- A value that is at most a constant grows with nothing. -/
theorem of_le (a : ℝ) (below : ∀ p, f p ≤ a) : Grows q [0] f :=
  fun _ => ⟨max a 0, le_max_right _ _, fun p _ => by
    simpa [total] using (below p).trans (le_max_left _ _)⟩

/-- A value that is not positive has no positive part to grow. -/
theorem of_nonpos (below : ∀ p, f p ≤ 0) : Grows q [] f :=
  fun _ => ⟨0, le_rfl, fun p _ => by simpa [total] using below p⟩

variable (q_nonneg : ∀ p, 0 ≤ q p)
include q_nonneg

/-- **A list may be exchanged** for another that hides as much and bounds each of its monomials. -/
theorem exchange (grows : Grows q list f)
    (hides : ∀ q K, Within list' q K → Within list q K)
    (each : ∀ K, ∀ t ∈ list, ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, 0 ≤ q → Within list' q K → t.value q ≤ C * total list' q) :
    Grows q list' f := by
  intro K
  obtain ⟨C, C_nonneg, bound⟩ := grows K
  obtain ⟨D, D_nonneg, sum⟩ := total_le (each K)
  refine ⟨C * D, mul_nonneg C_nonneg D_nonneg, fun p within => ?_⟩
  rw [mul_assoc]
  exact (bound p (hides _ _ within)).trans
    (mul_le_mul_of_nonneg_left (sum _ (q_nonneg p) within) C_nonneg)

/-- A value that grows with some monomials grows with more. -/
theorem of_subset (grows : Grows q list f) (subset : list ⊆ list') :
    Grows q list' f :=
  grows.exchange q_nonneg (fun _ _ within t t_mem => within t (subset t_mem)) fun _ _ t_mem =>
    ⟨1, zero_le_one, fun _ nonneg _ =>
      (value_le_total nonneg (subset t_mem)).trans_eq (one_mul _).symm⟩

/-- The positive part of a value grows with the same monomials. -/
theorem positive (grows : Grows q list f) : Grows q list fun p => max (f p) 0 :=
  fun K => (grows K).imp fun _ ⟨C_nonneg, bound⟩ => ⟨C_nonneg, fun p within =>
    max_le (bound p within) (mul_nonneg C_nonneg (total_nonneg (q_nonneg p)))⟩

/-- A sum grows with the monomials of both terms. -/
theorem add (first : Grows q list f)
    (second : Grows q list' g) : Grows q (list ∪ list') fun p => f p + g p := by
  intro K
  obtain ⟨C, C_nonneg, bound⟩ :=
    first.of_subset q_nonneg (list' := list ∪ list') (fun _ mem => List.mem_union_left mem _) K
  obtain ⟨D, D_nonneg, bound'⟩ :=
    second.of_subset q_nonneg (list' := list ∪ list') (fun _ => List.mem_union_right _) K
  refine ⟨C + D, add_nonneg C_nonneg D_nonneg, fun p within => ?_⟩
  rw [add_mul]
  exact add_le_add (bound p within) (bound' p within)

/-- **A product** of values that are not negative grows with the products of their monomials. -/
theorem mul (first : Grows q list f)
    (second : Grows q list' g) (f_nonneg : ∀ p, 0 ≤ f p) (g_nonneg : ∀ p, 0 ≤ g p) :
    Grows q (Bound.products list list') fun p => f p * g p := by
  have product_mem : ∀ s ∈ list, ∀ t ∈ list', s + t ∈ Bound.products list list' :=
    fun s s_mem t t_mem => List.mem_dedup.mpr
      (List.mem_flatMap.mpr ⟨s, s_mem, List.mem_map_of_mem t_mem⟩)
  rcases list.eq_nil_or_concat with rfl | ⟨_, s₀, rfl⟩
  · intro K
    obtain ⟨C, _, bound⟩ := first K
    refine ⟨0, le_rfl, fun p _ => ?_⟩
    have zero : f p = 0 := le_antisymm
      ((bound p (by simp [Within])).trans_eq (by simp [total])) (f_nonneg p)
    simp [zero]
  rcases list'.eq_nil_or_concat with rfl | ⟨_, t₀, rfl⟩
  · intro K
    obtain ⟨C, _, bound⟩ := second K
    refine ⟨0, le_rfl, fun p _ => ?_⟩
    have zero : g p = 0 := le_antisymm
      ((bound p (by simp [Within])).trans_eq (by simp [total])) (g_nonneg p)
    simp [zero]
  intro K
  set a := List.concat _ s₀ with a_eq
  set b := List.concat _ t₀ with b_eq
  have s₀_mem : s₀ ∈ a := by simp [a_eq]
  have t₀_mem : t₀ ∈ b := by simp [b_eq]
  have row : ∀ s ∈ a, ∀ rest ⊆ b, ∃ D : ℝ, 0 ≤ D ∧ ∀ q, 0 ≤ q → Within (Bound.products a b) q K →
      s.value q * total rest q ≤ D * total (Bound.products a b) q := by
    intro s s_mem rest
    induction rest with
    | nil => exact fun _ => ⟨0, le_rfl, fun q _ _ => by simp [total]⟩
    | cons t rest step =>
      intro subset
      obtain ⟨D, D_nonneg, bound⟩ := step fun _ mem => subset (List.mem_cons_of_mem _ mem)
      obtain ⟨E, E_nonneg, pair⟩ := value_mul_le (s := s) (t := t) K
      have mem := product_mem s s_mem t (subset List.mem_cons_self)
      refine ⟨E + D, add_nonneg E_nonneg D_nonneg, fun q nonneg within => ?_⟩
      have sum : total (t :: rest) q = t.value q + total rest q := by simp [total]
      rw [sum, mul_add, add_mul]
      exact add_le_add ((pair q nonneg fun v => within _ mem v).trans
        (mul_le_mul_of_nonneg_left (value_le_total nonneg mem) E_nonneg)) (bound q nonneg within)
  have table : ∀ rest ⊆ a, ∃ D : ℝ, 0 ≤ D ∧ ∀ q, 0 ≤ q → Within (Bound.products a b) q K →
      total rest q * total b q ≤ D * total (Bound.products a b) q := by
    intro rest
    induction rest with
    | nil => exact fun _ => ⟨0, le_rfl, fun q _ _ => by simp [total]⟩
    | cons s rest step =>
      intro subset
      obtain ⟨D, D_nonneg, bound⟩ := step fun _ mem => subset (List.mem_cons_of_mem _ mem)
      obtain ⟨E, E_nonneg, line⟩ := row s (subset List.mem_cons_self) b fun _ => id
      refine ⟨E + D, add_nonneg E_nonneg D_nonneg, fun q nonneg within => ?_⟩
      have sum : total (s :: rest) q = s.value q + total rest q := by simp [total]
      rw [sum, add_mul, add_mul]
      exact add_le_add (line q nonneg within) (bound q nonneg within)
  obtain ⟨C, C_nonneg, bound⟩ := first K
  obtain ⟨D, D_nonneg, bound'⟩ := second K
  obtain ⟨E, E_nonneg, sums⟩ := table a fun _ => id
  refine ⟨C * D * E, by positivity, fun p within => ?_⟩
  have hides : Within a (q p) K := fun s s_mem v hidden =>
    within _ (product_mem s s_mem t₀ t₀_mem) v (by rw [Pi.add_apply, hidden, WithTop.top_add])
  have hides' : Within b (q p) K := fun t t_mem v hidden =>
    within _ (product_mem s₀ s₀_mem t t_mem) v (by rw [Pi.add_apply, hidden, WithTop.add_top])
  calc f p * g p ≤ (C * total a (q p)) * (D * total b (q p)) :=
        mul_le_mul (bound p hides) (bound' p hides') (g_nonneg p)
          (mul_nonneg C_nonneg (total_nonneg (q_nonneg p)))
    _ = C * D * (total a (q p) * total b (q p)) := by ring
    _ ≤ C * D * (E * total (Bound.products a b) (q p)) :=
        mul_le_mul_of_nonneg_left (sums _ (q_nonneg p) within) (by positivity)
    _ = C * D * E * total (Bound.products a b) (q p) := by ring

/-- **A power** of a value that is not negative grows with the powers of its monomials. -/
theorem rpow (grows : Grows q list f)
    (f_nonneg : ∀ p, 0 ≤ f p) {p : ℚ≥0} (p_ne_zero : p ≠ 0) :
    Grows q ((list.map (·.pow p)).dedup) fun x => f x ^ (p : ℝ) := by
  intro K
  obtain ⟨C, C_nonneg, bound⟩ := grows K
  obtain ⟨D, D_nonneg, power⟩ := total_rpow_le p_ne_zero list
  refine ⟨C ^ (p : ℝ) * D, by positivity, fun x within => ?_⟩
  have hides : Within list (q x) K := fun t t_mem v hidden =>
    within _ (List.mem_dedup.mpr (List.mem_map_of_mem t_mem)) v (pow_eq_top p_ne_zero hidden)
  calc f x ^ (p : ℝ) ≤ (C * total list (q x)) ^ (p : ℝ) :=
        Real.rpow_le_rpow (f_nonneg x) (bound x hides) (NNRat.cast_nonneg _)
    _ = C ^ (p : ℝ) * total list (q x) ^ (p : ℝ) :=
        Real.mul_rpow C_nonneg (total_nonneg (q_nonneg x))
    _ ≤ C ^ (p : ℝ) * (D * total _ (q x)) :=
        mul_le_mul_of_nonneg_left (power _ (q_nonneg x)) (by positivity)
    _ = _ := by ring

end Grows

end MicroSimulator

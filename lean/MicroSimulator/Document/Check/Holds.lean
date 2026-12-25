module

public import MicroSimulator.Document.Check.Growth /- Grows -/
public import MicroSimulator.Foundations.LocallyLipschitz /- contDiffAt_comp -/
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv /- the derivative of log -/
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv /- the derivative of a power -/
public import Mathlib.Analysis.Complex.ExponentialBounds /- e < 3 -/

/-!
# The arithmetic of bounds is true

A `Bound` holds of a value `f` when `f` stays in the range, grows with the monomials, and stays
above a multiple of each monomial of the floor. The value must also be locally Lipschitz in what it
depends on, which is what an equation needs to have one solution. `Holds` says all of this.

For each operation on values there is one on bounds, and the theorems here say that they agree: if
bounds hold of `f` and `g`, then `Bound.add` of them holds of `f + g`, and so on.
-/

@[expose] public section

namespace MicroSimulator

open Monomial Topology

/-! ### Values that vary continuously -/

/-- **A value that is locally Lipschitz near each point** is locally Lipschitz. -/
theorem _root_.LocallyLipschitz.of_near {X : Type*} [PseudoEMetricSpace X] {f : X → ℝ}
    (near : ∀ p, ∃ g : X → ℝ, LocallyLipschitz g ∧ ∀ᶠ p' in 𝓝 p, f p' = g p') :
    LocallyLipschitz f := by
  intro p
  obtain ⟨g, g_lip, same⟩ := near p
  obtain ⟨K, s, s_mem, on_s⟩ := g_lip p
  refine ⟨K, s ∩ {p' | f p' = g p'}, Filter.inter_mem s_mem same, fun a a_mem b b_mem => ?_⟩
  rw [a_mem.2, b_mem.2]
  exact on_s a_mem.1 b_mem.1

/-! ### Numbers that may be infinite -/

/-- A number is at most another that may be infinite. -/
def Under (r : ℝ) (w : WithTop ℚ≥0) : Prop :=
  ∀ b : ℚ≥0, w = b → r ≤ b

/-- A product of numbers that are not negative is at most the product of what bounds them. -/
theorem Under.mul {r s : ℝ} {w u : WithTop ℚ≥0} (r_nonneg : 0 ≤ r) (s_nonneg : 0 ≤ s)
    (first : Under r w) (second : Under s u) : Under (r * s) (w * u) := by
  intro b product
  rcases eq_or_ne w 0 with rfl | w_ne
  · have : r = 0 := le_antisymm (by simpa using first 0 rfl) r_nonneg
    simp [this, NNRat.cast_nonneg]
  rcases eq_or_ne u 0 with rfl | u_ne
  · have : s = 0 := le_antisymm (by simpa using second 0 rfl) s_nonneg
    simp [this, NNRat.cast_nonneg]
  induction w with
  | top => exact absurd product (by simp [WithTop.top_mul u_ne])
  | coe w =>
    induction u with
    | top => exact absurd product (by simp [WithTop.mul_top w_ne])
    | coe u =>
      have eq : w * u = b := by exact_mod_cast product
      rw [← eq, NNRat.cast_mul]
      exact mul_le_mul (first w rfl) (second u rfl) s_nonneg (NNRat.cast_nonneg _)

/-- What is at most one of two numbers is at most the greater. -/
theorem Under.max {r : ℝ} {w u : WithTop ℚ≥0} (either : Under r w ∨ Under r u) :
    Under r (Max.max w u) := by
  intro b eq
  have w_le : w ≤ b := eq ▸ le_max_left w u
  have u_le : u ≤ b := eq ▸ le_max_right w u
  rcases either with bound | bound
  · obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top) w_le)
    exact (bound a rfl).trans (by exact_mod_cast w_le)
  · obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top) u_le)
    exact (bound a rfl).trans (by exact_mod_cast u_le)

/-- The finite value of what bounds a number bounds it. -/
theorem Under.finite {r : ℝ} {w : WithTop ℚ≥0} (under : Under r w) {a : ℚ}
    (a_mem : a ∈ Bound.finite w) : r ≤ a := by
  induction w with
  | top => simp [Bound.finite] at a_mem
  | coe w =>
    obtain rfl : (w : ℚ) = a := by simpa [Bound.finite] using a_mem
    simpa using under w rfl

/-! ### Bounds that hold -/

variable {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π] {X : Type*} [PseudoEMetricSpace X]

/-- **A bound holds of a value** `f` that depends on a point of `X`, where `q` gives the level of
each quantity at the point. -/
structure Holds (q : X → Document.Quantity κ ξ π → ℝ) (x : Bound κ ξ π) (f : X → ℝ) :
    Prop where
  /-- the value is locally Lipschitz -/
  lipschitz : LocallyLipschitz f
  /-- the value is never below the least -/
  least : ∀ a ∈ x.least, ∀ p, (a : ℝ) ≤ f p
  /-- the value is never above the greatest -/
  greatest : ∀ a ∈ x.greatest, ∀ p, f p ≤ a
  /-- the positive part grows with its monomials -/
  rise : Grows q x.rise f
  /-- the negative part grows with its monomials -/
  fall : Grows q x.fall fun p => -f p
  /-- the monomials of the floor are finite -/
  finite : ∀ t ∈ x.floor, ∀ v, t v ≠ ⊤
  /-- the value is above a multiple of each monomial of the floor -/
  floor : ∀ t ∈ x.floor, ∃ c : ℝ, 0 < c ∧ ∀ p, c * t.value (q p) ≤ f p

variable {q : X → Document.Quantity κ ξ π → ℝ} {x y : Bound κ ξ π} {f g h : X → ℝ}

namespace Holds

/-- A value whose bound says so is not negative. -/
theorem nonneg (holds : Holds q x f) (sign : x.isNonneg) (p : X) : 0 ≤ f p := by
  obtain ⟨a, a_mem, a_nonneg⟩ := (Option.any_eq_true _ _).mp sign
  exact (Rat.cast_nonneg.mpr (of_decide_eq_true a_nonneg)).trans (holds.least a a_mem p)

/-- **A value that is never negative** has a bound that says so. -/
protected theorem atLeastZero (holds : Holds q x f) (f_nonneg : ∀ p, 0 ≤ f p) :
    Holds q x.atLeastZero f where
  lipschitz := holds.lipschitz
  least a a_mem p := by
    obtain rfl := Option.some.inj a_mem
    rcases least : x.least with _ | b
    · simpa using f_nonneg p
    · simpa using ⟨f_nonneg p, holds.least b least p⟩
  greatest := holds.greatest
  rise := holds.rise
  fall := .of_nonpos fun p => neg_nonpos.mpr (f_nonneg p)
  finite := holds.finite
  floor := holds.floor

/-- A value whose bound says so is above a positive number. -/
theorem exists_pos_le (holds : Holds q x f) (sign : x.isPositive) :
    ∃ a : ℝ, 0 < a ∧ ∀ p, a ≤ f p := by
  obtain ⟨a, a_mem, a_pos⟩ := (Option.any_eq_true _ _).mp sign
  exact ⟨a, Rat.cast_pos.mpr (of_decide_eq_true a_pos), holds.least a a_mem⟩

/-- The positive part is at most what the bound says of it. -/
theorem positivePart (holds : Holds q x f) (p : X) : Under (max (f p) 0) x.positivePart := by
  intro b eq
  unfold Bound.positivePart at eq
  rcases greatest : x.greatest with _ | a
  · simp [greatest] at eq
  · rw [greatest] at eq
    obtain rfl : a.toNNRat = b := WithTop.coe_injective eq
    have cast : ((a.toNNRat : ℚ≥0) : ℝ) = max (a : ℝ) 0 := by
      rw [← Rat.cast_nnratCast]
      exact (Rat.cast_max a 0).trans (by rw [Rat.cast_zero])
    rw [cast]
    exact max_le_max_right 0 (holds.greatest a greatest p)

/-- The negative part is at most what the bound says of it. -/
theorem negativePart (holds : Holds q x f) (p : X) :
    Under (max (-f p) 0) x.negativePart := by
  intro b eq
  unfold Bound.negativePart at eq
  rcases least : x.least with _ | a
  · simp [least] at eq
  · rw [least] at eq
    obtain rfl : (-a).toNNRat = b := WithTop.coe_injective eq
    have cast : (((-a).toNNRat : ℚ≥0) : ℝ) = max (-a : ℝ) 0 := by
      rw [← Rat.cast_nnratCast]
      exact (Rat.cast_max (-a) 0).trans (by rw [Rat.cast_zero, Rat.cast_neg])
    rw [cast]
    exact max_le_max_right 0 (neg_le_neg (holds.least a least p))

/-- **A value that does not change near any point**, and has finitely many values where what `t`
hides is bounded, has the bound of what only events change. -/
theorem ofSteady {t : Monomial κ ξ π} (hides : ∀ v, t v = 0 ∨ t v = ⊤)
    (near : ∀ p, ∀ᶠ p' in 𝓝 p, f p' = f p)
    (finite : ∀ K : ℝ, {a | ∃ p, (∀ v, t v = ⊤ → q p v ≤ K) ∧ f p = a}.Finite) :
    Holds q (.ofSteady t) f := by
  have one (y : Document.Quantity κ ξ π → ℝ) : total [t] y = 1 := by
    simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact Finset.prod_eq_one fun v _ => by rcases hides v with eq | eq <;> simp [eq]
  refine ⟨.of_near fun p => ⟨fun _ => f p, .const _, near p⟩, by simp [Bound.ofSteady],
    by simp [Bound.ofSteady], fun K => ?_, fun K => ?_, by simp [Bound.ofSteady],
    by simp [Bound.ofSteady]⟩
  · obtain ⟨C, above⟩ := (finite K).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun p within => ?_⟩
    rw [Bound.ofSteady, one, mul_one]
    exact (above ⟨p, within t List.mem_cons_self, rfl⟩).trans (le_max_left _ _)
  · obtain ⟨C, below⟩ := (finite K).bddBelow
    refine ⟨max (-C) 0, le_max_right _ _, fun p within => ?_⟩
    rw [Bound.ofSteady, one, mul_one]
    exact (neg_le_neg (below ⟨p, within t List.mem_cons_self, rfl⟩)).trans (le_max_left _ _)

/-- The bound of a number. -/
protected theorem constant (a : ℚ) : Holds q (.constant a) fun _ => (a : ℝ) :=
  ⟨.const _, by simp [Bound.constant], by simp [Bound.constant], .of_le a fun _ => le_rfl,
    .of_le (-a) fun _ => le_rfl, by simp [Bound.constant], by simp [Bound.constant]⟩

/-- The bound of a value between zero and one that does not change near any point. -/
protected theorem share (near : ∀ p, ∀ᶠ p' in 𝓝 p, f p' = f p) (range : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    Holds q .share f :=
  ⟨.of_near fun p => ⟨fun _ => f p, .const _, near p⟩,
    by simpa [Bound.share] using fun p => (range p).1,
    by simpa [Bound.share] using fun p => (range p).2, .of_le 1 fun p => (range p).2,
    .of_nonpos fun p => neg_nonpos.mpr (range p).1, by simp [Bound.share], by simp [Bound.share]⟩

/-- **Tidying a bound** keeps it true. -/
protected theorem tidy (holds : Holds q x f) : Holds q x.tidy f where
  lipschitz := holds.lipschitz
  least := holds.least
  greatest := holds.greatest
  rise := by
    unfold Bound.tidy
    rcases greatest : x.greatest with _ | a
    · exact holds.rise
    · simp only [Option.elim_some]
      split_ifs with sign
      · exact .of_nonpos fun p =>
          (holds.greatest a greatest p).trans (by exact_mod_cast sign)
      · exact .of_le a (holds.greatest a greatest)
  fall := by
    unfold Bound.tidy
    rcases least : x.least with _ | a
    · exact holds.fall
    · simp only [Option.elim_some]
      split_ifs with sign
      · exact .of_nonpos fun p => neg_nonpos.mpr
          ((Rat.cast_nonneg.mpr sign).trans (holds.least a least p))
      · exact .of_le (-a) fun p => neg_le_neg (holds.least a least p)
  finite := by
    unfold Bound.tidy
    dsimp only
    split_ifs
    · exact List.forall_mem_cons.mpr ⟨by simp, holds.finite⟩
    · exact holds.finite
    · simp
  floor := by
    unfold Bound.tidy
    dsimp only
    split_ifs with sign
    · refine List.forall_mem_cons.mpr ⟨?_, holds.floor⟩
      obtain ⟨a, a_pos, below⟩ := holds.exists_pos_le sign
      exact ⟨a, a_pos, by simpa using below⟩
    · exact holds.floor
    · simp

/-- The bound of an opposite. -/
protected theorem neg (holds : Holds q x f) : Holds q x.neg fun p => -f p where
  lipschitz := LocallyLipschitz.contDiffAt_comp (φ := fun a => -a) holds.lipschitz
    fun _ => contDiff_neg.contDiffAt
  least a a_mem p := by
    obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp a_mem
    simpa using holds.greatest b b_mem p
  greatest a a_mem p := by
    obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp a_mem
    simpa using holds.least b b_mem p
  rise := holds.fall
  fall := by simpa [Bound.neg] using holds.rise
  finite := by simp [Bound.neg]
  floor := by simp [Bound.neg]

variable (q_nonneg : ∀ p, 0 ≤ q p)
include q_nonneg

/-- **The size of a value** grows with the monomials of both its parts. -/
theorem abs_le (holds : Holds q x f) (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p,
    Within (x.rise ++ x.fall) (q p) K → |f p| ≤ C * total (x.rise ++ x.fall) (q p) := by
  obtain ⟨C, C_nonneg, forward⟩ := holds.rise K
  obtain ⟨D, D_nonneg, backward⟩ := holds.fall K
  refine ⟨C + D, add_nonneg C_nonneg D_nonneg, fun p within => ?_⟩
  have ahead := forward p fun t t_mem => within t (List.mem_append_left _ t_mem)
  have behind := backward p fun t t_mem => within t (List.mem_append_right _ t_mem)
  have rises := total_nonneg (list := x.rise) (q_nonneg p)
  have falls := total_nonneg (list := x.fall) (q_nonneg p)
  have split : total (x.rise ++ x.fall) (q p) = total x.rise (q p) + total x.fall (q p) := by
    simp [total]
  rw [split]
  have := mul_nonneg C_nonneg rises
  have := mul_nonneg C_nonneg falls
  have := mul_nonneg D_nonneg rises
  have := mul_nonneg D_nonneg falls
  exact abs_le'.mpr ⟨by linarith, by linarith⟩

/-- **What lies between zero and a value** has the bound of what a load may lessen. -/
protected theorem under {pressed : Bool} (holds : Holds q x f) (lipschitz : LocallyLipschitz g)
    (between : ∀ p, 0 ≤ g p ∧ g p ≤ f p ∨ f p ≤ g p ∧ g p ≤ 0)
    (same : pressed = false → ∀ p, g p = f p) : Holds q (x.under pressed) g := by
  cases pressed with
  | false => exact funext (same rfl) ▸ holds
  | true =>
    refine ⟨lipschitz, fun a a_mem p => ?_, fun a a_mem p => ?_, fun K => ?_, fun K => ?_,
      by simp [Bound.under], by simp [Bound.under]⟩
    · obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp a_mem
      rw [Rat.cast_min, Rat.cast_zero]
      rcases between p with inside | inside
      · exact (min_le_left _ _).trans inside.1
      · exact (min_le_right _ _).trans ((holds.least b b_mem p).trans inside.1)
    · obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp a_mem
      rw [Rat.cast_max, Rat.cast_zero]
      rcases between p with inside | inside
      · exact (inside.2.trans (holds.greatest b b_mem p)).trans (le_max_right _ _)
      · exact inside.2.trans (le_max_left _ _)
    · obtain ⟨C, C_nonneg, bound⟩ := holds.rise K
      refine ⟨C, C_nonneg, fun p within => ?_⟩
      rcases between p with inside | inside
      · exact inside.2.trans (bound p within)
      · exact inside.2.trans (mul_nonneg C_nonneg (total_nonneg (q_nonneg p)))
    · obtain ⟨C, C_nonneg, bound⟩ := holds.fall K
      refine ⟨C, C_nonneg, fun p within => ?_⟩
      rcases between p with inside | inside
      · exact (neg_nonpos.mpr inside.1).trans (mul_nonneg C_nonneg (total_nonneg (q_nonneg p)))
      · exact (neg_le_neg inside.1).trans (bound p within)

/-- What stays above a multiple of a monomial is not negative. -/
theorem nonneg_of_floor (holds : Holds q x f) {t : Monomial κ ξ π} (t_mem : t ∈ x.floor)
    (p : X) : 0 ≤ f p := by
  obtain ⟨c, c_pos, below⟩ := holds.floor t t_mem
  exact (mul_nonneg c_pos.le (value_nonneg (q_nonneg p))).trans (below p)

/-- A floor of one term is a floor of a sum that stays not negative or above a positive number. -/
private theorem floor_add (first : Holds q x f) (second : Holds q y g)
    (sign : (x.isNonneg && y.isNonneg) = true ∨
      (x.least.bind fun a => y.least.map (a + ·)).any (0 < ·) = true)
    {t : Monomial κ ξ π} (t_mem : t ∈ x.floor) :
    ∃ c : ℝ, 0 < c ∧ ∀ p, c * t.value (q p) ≤ f p + g p := by
  obtain ⟨c, c_pos, below⟩ := first.floor t t_mem
  have f_nonneg := first.nonneg_of_floor q_nonneg t_mem
  rcases sign with sign | sign
  · exact ⟨c, c_pos, fun p => (below p).trans
      (le_add_of_nonneg_right (second.nonneg (Bool.and_eq_true_iff.mp sign).2 p))⟩
  obtain ⟨s, s_mem, s_pos⟩ := (Option.any_eq_true _ _).mp sign
  obtain ⟨a, a_mem, s_mem⟩ := Option.bind_eq_some_iff.mp s_mem
  obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp s_mem
  have sum_pos : (0 : ℝ) < a + b := by exact_mod_cast of_decide_eq_true s_pos
  rcases le_or_gt 0 (b : ℝ) with b_nonneg | b_neg
  · exact ⟨c, c_pos, fun p => (below p).trans
      (le_add_of_nonneg_right (b_nonneg.trans (second.least b b_mem p)))⟩
  have a_pos : (0 : ℝ) < a := by linarith
  refine ⟨(a + b) / a * c, by positivity, fun p => ?_⟩
  have large := first.least a a_mem p
  have share : (a + b : ℝ) / a * f p ≤ f p + b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ a_pos]
    nlinarith
  calc (a + b : ℝ) / a * c * t.value (q p) = (a + b) / a * (c * t.value (q p)) := by ring
    _ ≤ (a + b) / a * f p := mul_le_mul_of_nonneg_left (below p) (by positivity)
    _ ≤ f p + b := share
    _ ≤ f p + g p := by linarith [second.least b b_mem p]

/-- **The bound of a sum.** -/
protected theorem add (first : Holds q x f) (second : Holds q y g) :
    Holds q (x.add y) fun p => f p + g p where
  lipschitz := LocallyLipschitz.contDiffAt_comp (φ := fun a : ℝ × ℝ => a.1 + a.2)
    (first.lipschitz.prodMk second.lipschitz) fun _ => (contDiff_fst.add contDiff_snd).contDiffAt
  least s s_mem p := by
    obtain ⟨a, a_mem, s_mem⟩ := Option.bind_eq_some_iff.mp s_mem
    obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp s_mem
    push_cast
    exact add_le_add (first.least a a_mem p) (second.least b b_mem p)
  greatest s s_mem p := by
    obtain ⟨a, a_mem, s_mem⟩ := Option.bind_eq_some_iff.mp s_mem
    obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp s_mem
    push_cast
    exact add_le_add (first.greatest a a_mem p) (second.greatest b b_mem p)
  rise := first.rise.add q_nonneg second.rise
  fall := (first.fall.add q_nonneg second.fall).mono fun p => (neg_add _ _).le
  finite := by
    simp only [Bound.add]
    split_ifs
    · exact fun t t_mem => (List.mem_union_iff.mp t_mem).elim (first.finite t) (second.finite t)
    · simp
  floor := by
    simp only [Bound.add]
    split_ifs with sign
    · intro t t_mem
      rw [Bool.or_eq_true] at sign
      rcases List.mem_union_iff.mp t_mem with t_mem | t_mem
      · exact floor_add q_nonneg first second sign t_mem
      · obtain ⟨c, c_pos, below⟩ := floor_add q_nonneg second first (sign.imp
          (fun both => by rwa [Bool.and_comm]) fun sum => by
            rcases x_least : x.least with _ | a <;> rcases y_least : y.least with _ | b <;>
              simp_all [add_comm]) t_mem
        exact ⟨c, c_pos, fun p => (below p).trans_eq (add_comm _ _)⟩
    · simp

omit [Fintype κ] [Fintype ξ] [Fintype π] [PseudoEMetricSpace X] q_nonneg in
/-- A product in terms of the parts of its factors. -/
private theorem mul_parts (a b : ℝ) :
    a * b = max a 0 * max b 0 + max (-a) 0 * max (-b) 0 -
      (max a 0 * max (-b) 0 + max (-a) 0 * max b 0) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;> simp [ha, hb]

/-- **The bound of a product.** -/
protected theorem mul (first : Holds q x f) (second : Holds q y g) :
    Holds q (x.mul y) fun p => f p * g p where
  lipschitz := LocallyLipschitz.contDiffAt_comp (φ := fun a : ℝ × ℝ => a.1 * a.2)
    (first.lipschitz.prodMk second.lipschitz) fun _ => (contDiff_fst.mul contDiff_snd).contDiffAt
  least s s_mem p := by
    have other : ∀ s ∈ Bound.mul.below x y, (s : ℝ) ≤ f p * g p := by
      intro s s_mem
      obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp s_mem
      have parts : max (f p) 0 * max (-g p) 0 + max (-f p) 0 * max (g p) 0 ≤ b := by
        refine Under.finite ?_ b_mem
        apply Under.max
        rcases le_total 0 (f p) with sign | sign
        · refine .inl ?_
          have := (first.positivePart p).mul (le_max_right _ _) (le_max_right _ _)
            (second.negativePart p)
          simpa [max_eq_right (neg_nonpos.mpr sign)] using this
        · refine .inr ?_
          have := (first.negativePart p).mul (le_max_right _ _) (le_max_right _ _)
            (second.positivePart p)
          simpa [max_eq_right sign] using this
      rw [mul_parts]
      push_cast
      have : 0 ≤ max (f p) 0 * max (g p) 0 + max (-f p) 0 * max (-g p) 0 := by positivity
      linarith
    simp only [Bound.mul] at s_mem
    split at s_mem
    · rename_i a b a_mem b_mem
      split_ifs at s_mem with sign
      · obtain rfl : a * b = s := by simpa using s_mem
        push_cast
        exact mul_le_mul (first.least a a_mem p) (second.least b b_mem p)
          (by exact_mod_cast sign.2)
          ((Rat.cast_nonneg.mpr sign.1).trans (first.least a a_mem p))
      · exact other s s_mem
    · exact other s s_mem
  greatest s s_mem p := by
    have parts : max (f p) 0 * max (g p) 0 + max (-f p) 0 * max (-g p) 0 ≤ s := by
      refine Under.finite ?_ s_mem
      apply Under.max
      rcases le_total 0 (f p) with sign | sign
      · refine .inl ?_
        have := (first.positivePart p).mul (le_max_right _ _) (le_max_right _ _)
          (second.positivePart p)
        simpa [max_eq_right (neg_nonpos.mpr sign)] using this
      · refine .inr ?_
        have := (first.negativePart p).mul (le_max_right _ _) (le_max_right _ _)
          (second.negativePart p)
        simpa [max_eq_right sign] using this
    rw [mul_parts]
    have : 0 ≤ max (f p) 0 * max (-g p) 0 + max (-f p) 0 * max (g p) 0 := by positivity
    linarith
  rise := by
    have parts := ((first.rise.positive q_nonneg).mul q_nonneg (second.rise.positive q_nonneg)
      (fun _ => le_max_right _ _) fun _ => le_max_right _ _).add q_nonneg
      ((first.fall.positive q_nonneg).mul q_nonneg (second.fall.positive q_nonneg)
        (fun _ => le_max_right _ _) fun _ => le_max_right _ _)
    refine parts.mono fun p => ?_
    rw [mul_parts]
    exact sub_le_self _ (by positivity)
  fall := by
    have parts := ((first.rise.positive q_nonneg).mul q_nonneg (second.fall.positive q_nonneg)
      (fun _ => le_max_right _ _) fun _ => le_max_right _ _).add q_nonneg
      ((first.fall.positive q_nonneg).mul q_nonneg (second.rise.positive q_nonneg)
        (fun _ => le_max_right _ _) fun _ => le_max_right _ _)
    refine parts.mono fun p => ?_
    rw [mul_parts, neg_sub]
    exact sub_le_self _ (by positivity)
  finite := by
    intro r r_mem v
    obtain ⟨s, s_mem, r_mem⟩ := List.mem_flatMap.mp (List.mem_dedup.mp r_mem)
    obtain ⟨t, t_mem, rfl⟩ := List.mem_map.mp r_mem
    exact WithTop.add_ne_top.mpr ⟨first.finite s s_mem v, second.finite t t_mem v⟩
  floor := by
    intro r r_mem
    obtain ⟨s, s_mem, r_mem⟩ := List.mem_flatMap.mp (List.mem_dedup.mp r_mem)
    obtain ⟨t, t_mem, rfl⟩ := List.mem_map.mp r_mem
    obtain ⟨c, c_pos, below⟩ := first.floor s s_mem
    obtain ⟨d, d_pos, below'⟩ := second.floor t t_mem
    refine ⟨c * d, by positivity, fun p => ?_⟩
    rw [value_add (q_nonneg p) (first.finite s s_mem) (second.finite t t_mem)]
    calc c * d * (s.value (q p) * t.value (q p))
        = (c * s.value (q p)) * (d * t.value (q p)) := by ring
      _ ≤ f p * g p := mul_le_mul (below p) (below' p)
          (mul_nonneg d_pos.le (value_nonneg (q_nonneg p)))
          (first.nonneg_of_floor q_nonneg s_mem p)

/-- **The bound of one of two values.** Which of them it is may differ from point to point. -/
protected theorem either (first : Holds q x f) (second : Holds q y g)
    (lipschitz : LocallyLipschitz h) (one : ∀ p, h p = f p ∨ h p = g p) :
    Holds q (x.either y) h where
  lipschitz := lipschitz
  least s s_mem p := by
    obtain ⟨a, a_mem, s_mem⟩ := Option.bind_eq_some_iff.mp s_mem
    obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp s_mem
    rw [Rat.cast_min]
    rcases one p with eq | eq <;> rw [eq]
    · exact (min_le_left _ _).trans (first.least a a_mem p)
    · exact (min_le_right _ _).trans (second.least b b_mem p)
  greatest s s_mem p := by
    obtain ⟨a, a_mem, s_mem⟩ := Option.bind_eq_some_iff.mp s_mem
    obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp s_mem
    rw [Rat.cast_max]
    rcases one p with eq | eq <;> rw [eq]
    · exact (first.greatest a a_mem p).trans (le_max_left _ _)
    · exact (second.greatest b b_mem p).trans (le_max_right _ _)
  rise := ((first.rise.positive q_nonneg).add q_nonneg (second.rise.positive q_nonneg)).mono
    fun p => by
      rcases one p with eq | eq <;> rw [eq]
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
      · exact (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))
  fall := ((first.fall.positive q_nonneg).add q_nonneg (second.fall.positive q_nonneg)).mono
    fun p => by
      rcases one p with eq | eq <;> rw [eq]
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
      · exact (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))
  finite t t_mem := first.finite t (List.mem_inter_iff.mp t_mem).1
  floor t t_mem := by
    obtain ⟨c, c_pos, below⟩ := first.floor t (List.mem_inter_iff.mp t_mem).1
    obtain ⟨d, d_pos, below'⟩ := second.floor t (List.mem_inter_iff.mp t_mem).2
    have t_nonneg p : 0 ≤ t.value (q p) := value_nonneg (q_nonneg p)
    refine ⟨min c d, lt_min c_pos d_pos, fun p => ?_⟩
    rcases one p with eq | eq <;> rw [eq]
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (t_nonneg p)).trans (below p)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (t_nonneg p)).trans (below' p)

/-- **The bound of the lesser of two values.** -/
protected theorem min (first : Holds q x f)
    (second : Holds q y g) : Holds q (x.min y) fun p => min (f p) (g p) where
  lipschitz := first.lipschitz.min second.lipschitz
  least s s_mem p := by
    obtain ⟨a, a_mem, s_mem⟩ := Option.bind_eq_some_iff.mp s_mem
    obtain ⟨b, b_mem, rfl⟩ := Option.map_eq_some_iff.mp s_mem
    rw [Rat.cast_min]
    exact min_le_min (first.least a a_mem p) (second.least b b_mem p)
  greatest s s_mem p := by
    simp only [Bound.min] at s_mem
    split at s_mem
    · rename_i a b a_mem b_mem
      obtain rfl : min a b = s := by simpa using s_mem
      rw [Rat.cast_min]
      exact min_le_min (first.greatest a a_mem p) (second.greatest b b_mem p)
    · exact (min_le_left _ _).trans (first.greatest s s_mem p)
    · exact (min_le_right _ _).trans (second.greatest s s_mem p)
  rise := by
    simp only [Bound.min]
    split_ifs
    · exact first.rise.mono fun _ => min_le_left _ _
    · exact second.rise.mono fun _ => min_le_right _ _
  fall := ((first.fall.positive q_nonneg).add q_nonneg (second.fall.positive q_nonneg)).mono
    fun p => by
      rcases min_choice (f p) (g p) with eq | eq <;> rw [eq]
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
      · exact (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))
  finite t t_mem := first.finite t (List.mem_inter_iff.mp t_mem).1
  floor t t_mem := by
    obtain ⟨c, c_pos, below⟩ := first.floor t (List.mem_inter_iff.mp t_mem).1
    obtain ⟨d, d_pos, below'⟩ := second.floor t (List.mem_inter_iff.mp t_mem).2
    have t_nonneg p : 0 ≤ t.value (q p) := value_nonneg (q_nonneg p)
    exact ⟨min c d, lt_min c_pos d_pos, fun p => le_min
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (t_nonneg p)).trans (below p))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (t_nonneg p)).trans (below' p))⟩

/-- **The bound of the greater of two values.** -/
protected theorem max (first : Holds q x f)
    (second : Holds q y g) : Holds q (x.max y) fun p => max (f p) (g p) := by
  have opposite := (first.neg.min q_nonneg second.neg).neg
  have eq : (fun p => -min (-f p) (-g p)) = fun p => max (f p) (g p) :=
    funext fun p => by rw [min_neg_neg, neg_neg]
  rw [eq] at opposite
  refine { opposite with
    finite := fun t t_mem =>
      (List.mem_union_iff.mp t_mem).elim (first.finite t) (second.finite t)
    floor := fun t t_mem => ?_ }
  rcases List.mem_union_iff.mp t_mem with t_mem | t_mem
  · exact (first.floor t t_mem).imp fun _ ⟨pos, below⟩ =>
      ⟨pos, fun p => (below p).trans (le_max_left _ _)⟩
  · exact (second.floor t t_mem).imp fun _ ⟨pos, below⟩ =>
      ⟨pos, fun p => (below p).trans (le_max_right _ _)⟩

end Holds

end MicroSimulator

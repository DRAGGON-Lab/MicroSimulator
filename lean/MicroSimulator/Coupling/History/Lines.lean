module

public import MicroSimulator.Coupling.History.History /- Draws, Draws.law -/
public import Mathlib.Probability.Independence.InfinitePi /- iIndepFun_infinitePi -/
public import Mathlib.Probability.Independence.Integration /- lintegral_prod_eq_prod_lintegral -/

/-!
# Lines of descent that hurry

A cell that grows faster the more molecules it holds divides more often the more often a reaction
has made one. The number of lines that descend from it then doubles with every few reactions, and
each line is one more chance for reactions to follow each other quickly. So a law of large numbers
for the waits of one cell is not enough. What is needed holds for all lines at once.

Follow a line from a cell to one of its descendants. `Draws.IsPast` says how many divisions `m` and
how many random events `n` of some sorts are behind the descendant, and what the waits for these
events add up to, `W`. Suppose that a line has at most `a + b n` divisions, as a growth in
proportion to the number of events allows. Then for almost all draws only finitely many lines have
waits that add up to at most a given number, `Draws.ae_exists_le`.

The proof gives each line the weight

  `z^m y^n exp(-θ W)`

and adds up the weights of all lines. A division has two daughters, and a random event is of one of
`k` sorts. The waits are independent, and `exp(-θ w)` has the mean `1 / (1 + θ)` for a wait `w`.
So the lines with one step more have the mean weight `2 z + k y / (1 + θ)` times that of the
others. For a small `z` and a great `θ` this is at most a half, whatever `y` is, and the weights of
all lines have a finite sum for almost all draws. With `y = 2 z^(-b)` a line with at most
`a + b n` divisions has at least the weight `2^n z^a exp(-θ W)`, and so `n` has a bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MicroSimulator.Draws

variable {η : Type*}

/-- The distribution of the numbers drawn for one event. -/
noncomputable abbrev lawOfOne : Measure (ℝ × (ℕ → unitInterval)) :=
  (expMeasure 1).prod (Measure.infinitePi fun _ => (volume : Measure unitInterval))

/-- It is a probability. -/
instance : IsProbabilityMeasure lawOfOne :=
  have := isProbabilityMeasure_expMeasure one_pos
  inferInstance

/-- **What is behind a cell** that descends from the cell `name₀`, which has had the numbers `c₀` of
random events: `m` divisions, and `n` random events of the given sorts, the waits for which add up
to `W`. -/
inductive IsPast (draws : Draws η) (sorts : Finset η) (name₀ : Name)
    (c₀ : η → ℕ) : Name → (η → ℕ) → ℕ → ℕ → ℝ → Prop
  /-- nothing is behind the first cell -/
  | start : IsPast draws sorts name₀ c₀ name₀ c₀ 0 0 0
  /-- a daughter has a division more behind it, and has had no random events -/
  | divide {name c m n W} (second : Bool) (past : IsPast draws sorts name₀ c₀ name c m n W) :
    IsPast draws sorts name₀ c₀ (name.daughter second) 0 (m + 1) n W
  /-- a random event ends the wait for it -/
  | strike {name c c' m n W sort} (mem : sort ∈ sorts) (more : c' sort = c sort + 1)
    (others : ∀ other ≠ sort, c' other = c other)
    (past : IsPast draws sorts name₀ c₀ name c m n W) :
    IsPast draws sorts name₀ c₀ name c' m (n + 1) (W + (draws (name, some (sort, c sort))).1)

/-! ### The mean weight of a wait -/

/-- The weight `exp(-θ w)` of a wait. -/
private noncomputable def weight (θ w : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(θ * w)))

private theorem measurable_weight (θ : ℝ) : Measurable (weight θ) := by
  unfold weight
  fun_prop

private theorem weight_add (θ w w' : ℝ) : weight θ (w + w') = weight θ w * weight θ w' := by
  unfold weight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- **The mean weight of a wait** is `1 / (1 + θ)`. -/
private theorem lintegral_weight {θ : ℝ} (θ_nonneg : 0 ≤ θ) :
    ∫⁻ x, weight θ x.1 ∂lawOfOne = ENNReal.ofReal (1 / (1 + θ)) := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  have pos : 0 < 1 + θ := by linarith
  have measurable : Measurable fun x : ℝ × (ℕ → unitInterval) => weight θ x.1 :=
    (measurable_weight θ).comp measurable_fst
  rw [lintegral_prod _ measurable.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  change ∫⁻ x, weight θ x ∂(volume.withDensity (exponentialPDF 1)) = _
  have density : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ density (measurable_weight θ)]
  have same (x : ℝ) : (exponentialPDF 1 * weight θ) x =
      ENNReal.ofReal (1 / (1 + θ)) * exponentialPDF (1 + θ) x := by
    rw [Pi.mul_apply]
    rcases lt_or_ge x 0 with neg | nonneg
    · rw [exponentialPDF_of_neg neg, exponentialPDF_of_neg neg, zero_mul, mul_zero]
    · rw [exponentialPDF_of_nonneg nonneg, exponentialPDF_of_nonneg nonneg, weight,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), one_mul,
        one_mul, ← Real.exp_add, ← mul_assoc, one_div_mul_cancel pos.ne', one_mul]
      congr 2
      ring
  have density' : Measurable (exponentialPDF (1 + θ)) :=
    (measurable_exponentialPDFReal _).ennreal_ofReal
  simp_rw [same]
  rw [lintegral_const_mul _ density', lintegral_exponentialPDF_eq_one pos, mul_one]

/-- **The waits for different events are independent**: the mean of the product of their weights is
that of one to the power of their number. -/
private theorem lintegral_prod_weight {θ : ℝ} (θ_nonneg : 0 ≤ θ)
    (events : Finset (Name × Option (η × ℕ))) :
    ∫⁻ draws, ∏ event ∈ events, weight θ (draws event).1 ∂law (η := η) =
      ENNReal.ofReal (1 / (1 + θ)) ^ events.card := by
  have independent := (iIndepFun_infinitePi (P := fun _ : Name × Option (η × ℕ) => lawOfOne)
    (X := fun _ x => weight θ x.1)
      (fun _ => (measurable_weight θ).comp measurable_fst)).precomp
        (g := fun event : events => (event : Name × Option (η × ℕ))) Subtype.val_injective
  have measurable (event : Name × Option (η × ℕ)) :
      Measurable fun draws : Draws η => weight θ (draws event).1 :=
    (measurable_weight θ).comp (measurable_fst.comp (measurable_pi_apply event))
  have each (event : Name × Option (η × ℕ)) :
      ∫⁻ draws, weight θ (draws event).1 ∂law (η := η) = ENNReal.ofReal (1 / (1 + θ)) := by
    rw [← lintegral_weight θ_nonneg]
    exact (measurePreserving_eval_infinitePi (fun _ : Name × Option (η × ℕ) => lawOfOne)
      event).lintegral_comp ((measurable_weight θ).comp measurable_fst)
  have product : ∫⁻ draws : Draws η, ∏ event : events, weight θ (draws event).1 ∂law =
      ∏ event : events, ∫⁻ draws : Draws η, weight θ (draws event).1 ∂law :=
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun (event : events) (draws : Draws η) => weight θ (draws event).1) independent
        fun event => measurable event
  simp_rw [← Finset.prod_coe_sort events]
  rw [product, Finset.prod_congr rfl fun (event : events) _ => each event, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe]

/-! ### The weights of all lines -/

variable [DecidableEq η]

/-- **The weights of all lines with `l` steps** from a cell, where a division has the weight `z` and
a random event `y exp(-θ w)` for the wait `w`. -/
private noncomputable def weights (sorts : Finset η) (z y : ℝ≥0∞) (θ : ℝ) :
    ℕ → Name → (η → ℕ) → Draws η → ℝ≥0∞
  | 0, _, _, _ => 1
  | l + 1, name, c, draws =>
    ∑ second, z * weights sorts z y θ l (name.daughter second) 0 draws +
      ∑ sort ∈ sorts, y * weight θ (draws (name, some (sort, c sort))).1 *
        weights sorts z y θ l name (Function.update c sort (c sort + 1)) draws

private theorem measurable_weights (sorts : Finset η) (z y : ℝ≥0∞) (θ : ℝ) (l : ℕ) :
    ∀ name c, Measurable (weights sorts z y θ l name c) := by
  induction l with
  | zero => exact fun _ _ => measurable_const
  | succ l ih =>
    intro name c
    refine (Finset.measurable_fun_sum _ fun second _ => (ih _ _).const_mul z).add
      (Finset.measurable_fun_sum _ fun sort _ => Measurable.mul (Measurable.const_mul
        ((measurable_weight θ).comp (measurable_fst.comp (measurable_pi_apply _))) y) (ih _ _))

/-- **The mean weight of all lines with `l` steps** falls with each step by the same factor. The
events of a set that all came before the first cell of the lines keep their own weight. -/
private theorem lintegral_weights {sorts : Finset η} {z y : ℝ≥0∞} {θ : ℝ} (θ_nonneg : 0 ≤ θ)
    (l : ℕ) : ∀ (name : Name) (c : η → ℕ) (before : Finset (Name × Option (η × ℕ))),
      (∀ event ∈ before, event.1.length < name.length ∨
        ∃ sort k, event = (name, some (sort, k)) ∧ k < c sort) →
      ∫⁻ draws, (∏ event ∈ before, weight θ (draws event).1) *
          weights sorts z y θ l name c draws ∂law =
        ENNReal.ofReal (1 / (1 + θ)) ^ before.card *
          (2 * z + sorts.card * (y * ENNReal.ofReal (1 / (1 + θ)))) ^ l := by
  set r := ENNReal.ofReal (1 / (1 + θ))
  have product (before : Finset (Name × Option (η × ℕ))) :
      Measurable fun draws : Draws η => ∏ event ∈ before, weight θ (draws event).1 :=
    Finset.measurable_fun_prod _ fun event _ =>
      (measurable_weight θ).comp (measurable_fst.comp (measurable_pi_apply event))
  induction l with
  | zero =>
    intro name c before _
    simp only [weights, mul_one, pow_zero]
    exact lintegral_prod_weight θ_nonneg before
  | succ l ih =>
    intro name c before earlier
    have fresh (sort : η) : (name, some (sort, c sort)) ∉ before := fun mem => by
      rcases earlier _ mem with short | ⟨sort', k, same, less⟩
      · exact lt_irrefl _ short
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Prod.mk.inj same).2)
        exact lt_irrefl _ less
    have split (draws : Draws η) : (∏ event ∈ before, weight θ (draws event).1) *
        weights sorts z y θ (l + 1) name c draws =
          ∑ second, z * ((∏ event ∈ before, weight θ (draws event).1) *
            weights sorts z y θ l (name.daughter second) 0 draws) +
          ∑ sort ∈ sorts, y * ((∏ event ∈ insert (name, some (sort, c sort)) before,
            weight θ (draws event).1) *
              weights sorts z y θ l name (Function.update c sort (c sort + 1)) draws) := by
      rw [weights, mul_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring)
        (Finset.sum_congr rfl fun sort _ => ?_)
      rw [Finset.prod_insert (fresh sort)]
      ring
    have daughters (second : Bool) := ih (name.daughter second) 0 before fun event mem => by
      refine .inl ?_
      have longer : (name.daughter second).length = name.length + 1 := by simp [Name.daughter]
      rcases earlier _ mem with short | ⟨_, _, rfl, _⟩ <;> rw [longer]
      exacts [short.trans (Nat.lt_succ_self _), Nat.lt_succ_self _]
    have events (sort : η) := ih name (Function.update c sort (c sort + 1))
      (insert (name, some (sort, c sort)) before) fun event mem => by
        rcases Finset.mem_insert.mp mem with rfl | mem
        · exact .inr ⟨sort, c sort, rfl, by simp⟩
        · refine (earlier _ mem).imp id fun ⟨other, k, same, less⟩ => ⟨other, k, same, ?_⟩
          by_cases eq : other = sort
          · subst eq
            rw [Function.update_self]
            omega
          · rwa [Function.update_of_ne eq]
    simp_rw [split]
    have measurable_daughter (second : Bool) : Measurable fun draws : Draws η =>
        (∏ event ∈ before, weight θ (draws event).1) *
          weights sorts z y θ l (name.daughter second) 0 draws :=
      (product before).mul (measurable_weights _ _ _ _ _ _ _)
    have measurable_event (sort : η) : Measurable fun draws : Draws η =>
        (∏ event ∈ insert (name, some (sort, c sort)) before, weight θ (draws event).1) *
          weights sorts z y θ l name (Function.update c sort (c sort + 1)) draws :=
      (product _).mul (measurable_weights _ _ _ _ _ _ _)
    rw [lintegral_add_left (Finset.measurable_fun_sum _ fun second _ =>
        (measurable_daughter second).const_mul z),
      lintegral_finsetSum _ fun second _ => (measurable_daughter second).const_mul z,
      lintegral_finsetSum _ fun sort _ => (measurable_event sort).const_mul y]
    simp_rw [lintegral_const_mul _ (measurable_daughter _),
      lintegral_const_mul _ (measurable_event _), daughters, events,
      Finset.card_insert_of_notMem (fresh _)]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    ring

/-- A line is one of those whose weights are added up. -/
private theorem IsPast.weight_le {draws : Draws η} {sorts : Finset η} {name₀ name : Name}
    {c₀ c : η → ℕ} {m n : ℕ} {W : ℝ} (past : draws.IsPast sorts name₀ c₀ name c m n W)
    (z y : ℝ≥0∞) (θ : ℝ) : ∀ l, z ^ m * y ^ n * weight θ W * weights sorts z y θ l name c draws ≤
      weights sorts z y θ (m + n + l) name₀ c₀ draws := by
  induction past with
  | start => intro l; simp [weight]
  | @divide name c m n W second _ ih =>
    intro l
    refine le_trans ?_ ((ih (l + 1)).trans_eq (by congr 1; ring))
    rw [show z ^ (m + 1) * y ^ n * weight θ W *
        weights sorts z y θ l (name.daughter second) 0 draws = z ^ m * y ^ n * weight θ W *
          (z * weights sorts z y θ l (name.daughter second) 0 draws) by ring]
    gcongr
    rw [weights]
    exact (Finset.single_le_sum (f := fun second =>
      z * weights sorts z y θ l (name.daughter second) 0 draws)
        (fun _ _ => zero_le) (Finset.mem_univ second)).trans le_self_add
  | @strike name c c' m n W sort mem more others _ ih =>
    intro l
    obtain rfl : c' = Function.update c sort (c sort + 1) :=
      Function.eq_update_iff.mpr ⟨more, others⟩
    refine le_trans ?_ ((ih (l + 1)).trans_eq (by congr 1; ring))
    rw [weight_add, show ∀ w a : ℝ≥0∞, z ^ m * y ^ (n + 1) * (weight θ W * w) * a =
      z ^ m * y ^ n * weight θ W * (y * w * a) from fun _ _ => by ring]
    gcongr
    rw [weights]
    exact (Finset.single_le_sum (f := fun sort =>
      y * weight θ (draws (name, some (sort, c sort))).1 *
        weights sorts z y θ l name (Function.update c sort (c sort + 1)) draws)
          (fun _ _ => zero_le) mem).trans le_add_self

omit [DecidableEq η] in
/-- **Only finitely many lines hurry.** For almost all draws, the lines from a cell that have at
most `a + b n` divisions for their `n` random events, and whose waits add up to at most `W`, have a
greatest number of random events. -/
theorem ae_exists_le [Finite η] : ∀ᵐ draws ∂law (η := η), ∀ (sorts : Finset η) (name₀ : Name)
    (c₀ : η → ℕ) (b a : ℕ) (W : ℝ), ∃ most : ℕ, ∀ {name c m n W'},
      draws.IsPast sorts name₀ c₀ name c m n W' → m ≤ a + b * n → W' ≤ W → n ≤ most := by
  classical
  refine ae_all_iff.mpr fun sorts => ae_all_iff.mpr fun name₀ => ae_all_iff.mpr fun c₀ =>
    ae_all_iff.mpr fun b => ?_
  set y : ℝ := 2 * 8 ^ b
  set θ : ℝ := 4 * sorts.card * y
  have y_pos : 0 < y := by positivity
  have θ_nonneg : 0 ≤ θ := by positivity
  -- each step takes away half of the mean weight
  have half : 2 * ENNReal.ofReal (1 / 8) + sorts.card * (ENNReal.ofReal y *
      ENNReal.ofReal (1 / (1 + θ))) ≤ 2⁻¹ := by
    have small : sorts.card * (y * (1 / (1 + θ))) ≤ 1 / 4 := by
      rw [← mul_assoc, mul_one_div, div_le_iff₀ (by linarith)]
      simp only [θ]
      linarith
    rw [← ENNReal.ofReal_mul y_pos.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have finite : ∫⁻ draws, ∑' l, weights sorts (ENNReal.ofReal (1 / 8)) (ENNReal.ofReal y) θ l
      name₀ c₀ draws ∂law ≠ ∞ := by
    rw [lintegral_tsum fun l => (measurable_weights _ _ _ _ _ _ _).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∑' l : ℕ, (2⁻¹ : ℝ≥0∞) ^ l) ?_
      (ENNReal.tsum_le_tsum fun l => ?_)
    · rw [ENNReal.tsum_geometric]
      simp
    · have mean := lintegral_weights (sorts := sorts) (z := ENNReal.ofReal (1 / 8))
        (y := ENNReal.ofReal y) θ_nonneg l name₀ c₀ ∅ (by simp)
      simp only [Finset.prod_empty, one_mul, Finset.card_empty, pow_zero] at mean
      rw [mean]
      gcongr
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun l =>
    (measurable_weights _ _ _ _ _ _ _).aemeasurable) finite] with draws sum_lt a W
  set sum := ∑' l, weights sorts (ENNReal.ofReal (1 / 8)) (ENNReal.ofReal y) θ l name₀ c₀ draws
  obtain ⟨most, more⟩ := pow_unbounded_of_one_lt
    (sum.toReal * (8 ^ a * Real.exp (θ * W))) one_lt_two
  refine ⟨most, fun {name c m n W'} past few short => ?_⟩
  have one := (past.weight_le (ENNReal.ofReal (1 / 8)) (ENNReal.ofReal y) θ 0).trans
    (ENNReal.le_tsum (f := fun l => weights sorts (ENNReal.ofReal (1 / 8))
      (ENNReal.ofReal y) θ l name₀ c₀ draws) _)
  change _ ≤ sum at one
  rw [weights, mul_one, weight, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_pow y_pos.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_iff_le_toReal sum_lt.ne] at one
  have least : (2 : ℝ) ^ n ≤ sum.toReal * (8 ^ a * Real.exp (θ * W)) := by
    have late : Real.exp (-(θ * W)) ≤ Real.exp (-(θ * W')) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left short θ_nonneg))
    have divided : (1 / 8 : ℝ) ^ (a + b * n) ≤ (1 / 8) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) few
    have weighs : (1 / 8 : ℝ) ^ (a + b * n) * y ^ n * Real.exp (-(θ * W)) ≤ sum.toReal :=
      le_trans (by gcongr) one
    have eq : (1 / 8 : ℝ) ^ (a + b * n) * y ^ n * Real.exp (-(θ * W)) *
        (8 ^ a * Real.exp (θ * W)) = 2 ^ n := by
      have inverse : Real.exp (-(θ * W)) * Real.exp (θ * W) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have power : (1 / 8 : ℝ) ^ (a + b * n) * (8 ^ a * (8 ^ b) ^ n) = 1 := by
        rw [← pow_mul, ← pow_add, ← mul_pow]
        norm_num
      simp only [y, mul_pow]
      linear_combination (2 : ℝ) ^ n * power * Real.exp (-(θ * W)) * Real.exp (θ * W) +
        (2 : ℝ) ^ n * inverse
    rw [← eq]
    exact mul_le_mul_of_nonneg_right weighs (by positivity)
  exact ((pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (least.trans_lt more)).le

end MicroSimulator.Draws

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

Follow a line from a cell to one of its descendants. `Draws.IsPast` says how many divisions `m` are
behind the descendant, how many random events `n s` of each sort `s`, and what the waits for these
add up to, `W s`. Suppose that a line has at most `a + b ∑ n` divisions, as a growth in proportion
to the number of events allows.

One sort of event may drive another. A cell makes proteins in proportion to its messages, so the
waits for proteins pass the faster the more messages came before. Give each sort a rank, and suppose
that the waits of a sort add up to at most `C (1 + N)`, where `N` is the number of events of lower
rank. Then for almost all draws only finitely many lines are like this, `Draws.ae_exists_le`.

The proof gives each line the weight

  `z^m ∏ (y s)^(n s) exp(-θ s W s)`

and adds up the weights of all lines. A division has two daughters, and a random event is of one of
finitely many sorts. The waits are independent, and `exp(-θ w)` has the mean `1 / (1 + θ)` for a
wait `w`. So the lines with one step more have the mean weight `2 z + ∑ y s / (1 + θ s)` times that
of the others. For a small `z` and great `θ` this is at most a half, whatever `y` is, and the
weights of all lines have a finite sum for almost all draws, `Draws.ae_exists_weight_le`.

What is left is to choose `y`, from the highest rank to the lowest. An event has to outweigh the `b`
divisions that it allows, and what it lets the waits of higher ranks add to the exponent, which is
`C θ s` for each such sort `s`. The `θ` of these are known by then. So a line has at least the
weight `2^(∑ n)`, up to a constant, and `∑ n` has a bound.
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
random events: `m` divisions, and `n s` random events of each sort `s` among the given ones, the
waits for which add up to `W s`. -/
inductive IsPast [DecidableEq η] (draws : Draws η) (sorts : Finset η) (name₀ : Name)
    (c₀ : η → ℕ) : Name → (η → ℕ) → ℕ → (η → ℕ) → (η → ℝ) → Prop
  /-- nothing is behind the first cell -/
  | start : IsPast draws sorts name₀ c₀ name₀ c₀ 0 0 0
  /-- a daughter has a division more behind it, and has had no random events -/
  | divide {name c m n W} (second : Bool) (past : IsPast draws sorts name₀ c₀ name c m n W) :
    IsPast draws sorts name₀ c₀ (name.daughter second) 0 (m + 1) n W
  /-- a random event ends the wait for it -/
  | strike {name c c' m n W sort} (mem : sort ∈ sorts) (more : c' sort = c sort + 1)
    (others : ∀ other ≠ sort, c' other = c other)
    (past : IsPast draws sorts name₀ c₀ name c m n W) :
    IsPast draws sorts name₀ c₀ name c' m (Function.update n sort (n sort + 1))
      (Function.update W sort (W sort + (draws (name, some (sort, c sort))).1))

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

/-- What the wait for an event weighs, where each sort of event has its own `θ`. -/
private noncomputable def weightOf (θ : η → ℕ) (draws : Draws η) (event : Name × Option (η × ℕ)) :
    ℝ≥0∞ :=
  weight ((event.2.map fun one => (θ one.1 : ℝ)).getD 0) (draws event).1

private theorem measurable_weightOf (θ : η → ℕ) (event : Name × Option (η × ℕ)) :
    Measurable fun draws : Draws η => weightOf θ draws event :=
  (measurable_weight _).comp (measurable_fst.comp (measurable_pi_apply event))

/-- The mean of what the wait for an event weighs. -/
private noncomputable def meanOf (θ : η → ℕ) (event : Name × Option (η × ℕ)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (1 + (event.2.map fun one => (θ one.1 : ℝ)).getD 0))

/-- **The waits for different events are independent**: the mean of the product of their weights is
the product of the means. -/
private theorem lintegral_prod_weight (θ : η → ℕ) (events : Finset (Name × Option (η × ℕ))) :
    ∫⁻ draws, ∏ event ∈ events, weightOf θ draws event ∂law (η := η) =
      ∏ event ∈ events, meanOf θ event := by
  have independent := (iIndepFun_infinitePi (P := fun _ : Name × Option (η × ℕ) => lawOfOne)
    (X := fun event x => weight ((event.2.map fun one => (θ one.1 : ℝ)).getD 0) x.1)
      (fun _ => (measurable_weight _).comp measurable_fst)).precomp
        (g := fun event : events => (event : Name × Option (η × ℕ))) Subtype.val_injective
  have nonneg (event : Name × Option (η × ℕ)) :
      0 ≤ (event.2.map fun one => (θ one.1 : ℝ)).getD 0 := by
    cases event.2 <;> simp
  have each (event : Name × Option (η × ℕ)) :
      ∫⁻ draws, weightOf θ draws event ∂law (η := η) = meanOf θ event := by
    rw [meanOf, ← lintegral_weight (nonneg event)]
    exact (measurePreserving_eval_infinitePi (fun _ : Name × Option (η × ℕ) => lawOfOne)
      event).lintegral_comp ((measurable_weight _).comp measurable_fst)
  have product : ∫⁻ draws : Draws η, ∏ event : events, weightOf θ draws event ∂law =
      ∏ event : events, ∫⁻ draws : Draws η, weightOf θ draws event ∂law :=
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun (event : events) (draws : Draws η) => weightOf θ draws event) independent
        fun event => measurable_weightOf θ event
  simp_rw [← Finset.prod_coe_sort events]
  rw [product, Finset.prod_congr rfl fun (event : events) _ => each event]

/-! ### The weights of all lines -/

variable [DecidableEq η]

/-- **The weights of all lines with `l` steps** from a cell, where a division has the weight `z` and
a random event of the sort `s` has `y s exp(-θ s w)` for the wait `w`. -/
private noncomputable def weights (sorts : Finset η) (z : ℝ≥0∞) (y θ : η → ℕ) :
    ℕ → Name → (η → ℕ) → Draws η → ℝ≥0∞
  | 0, _, _, _ => 1
  | l + 1, name, c, draws =>
    ∑ second, z * weights sorts z y θ l (name.daughter second) 0 draws +
      ∑ sort ∈ sorts, y sort * weightOf θ draws (name, some (sort, c sort)) *
        weights sorts z y θ l name (Function.update c sort (c sort + 1)) draws

private theorem measurable_weights (sorts : Finset η) (z : ℝ≥0∞) (y θ : η → ℕ) (l : ℕ) :
    ∀ name c, Measurable (weights sorts z y θ l name c) := by
  induction l with
  | zero => exact fun _ _ => measurable_const
  | succ l ih =>
    intro name c
    exact (Finset.measurable_fun_sum _ fun second _ => (ih _ _).const_mul z).add
      (Finset.measurable_fun_sum _ fun sort _ =>
        ((measurable_weightOf θ _).const_mul _).mul (ih _ _))

/-- **The mean weight of all lines with `l` steps** falls with each step by the same factor. The
events of a set that all came before the first cell of the lines keep their own weight. -/
private theorem lintegral_weights {sorts : Finset η} {z : ℝ≥0∞} {y θ : η → ℕ}
    (l : ℕ) : ∀ (name : Name) (c : η → ℕ) (before : Finset (Name × Option (η × ℕ))),
      (∀ event ∈ before, event.1.length < name.length ∨
        ∃ sort k, event = (name, some (sort, k)) ∧ k < c sort) →
      ∫⁻ draws, (∏ event ∈ before, weightOf θ draws event) *
          weights sorts z y θ l name c draws ∂law =
        (∏ event ∈ before, meanOf θ event) *
          (2 * z + ∑ sort ∈ sorts, y sort * ENNReal.ofReal (1 / (1 + θ sort))) ^ l := by
  have product (before : Finset (Name × Option (η × ℕ))) :
      Measurable fun draws : Draws η => ∏ event ∈ before, weightOf θ draws event :=
    Finset.measurable_fun_prod _ fun event _ => measurable_weightOf θ event
  induction l with
  | zero =>
    intro name c before _
    simp only [weights, mul_one, pow_zero]
    exact lintegral_prod_weight θ before
  | succ l ih =>
    intro name c before earlier
    have fresh (sort : η) : (name, some (sort, c sort)) ∉ before := fun mem => by
      rcases earlier _ mem with short | ⟨sort', k, same, less⟩
      · exact lt_irrefl _ short
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Prod.mk.inj same).2)
        exact lt_irrefl _ less
    have split (draws : Draws η) : (∏ event ∈ before, weightOf θ draws event) *
        weights sorts z y θ (l + 1) name c draws =
          ∑ second, z * ((∏ event ∈ before, weightOf θ draws event) *
            weights sorts z y θ l (name.daughter second) 0 draws) +
          ∑ sort ∈ sorts, y sort * ((∏ event ∈ insert (name, some (sort, c sort)) before,
            weightOf θ draws event) *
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
        (∏ event ∈ before, weightOf θ draws event) *
          weights sorts z y θ l (name.daughter second) 0 draws :=
      (product before).mul (measurable_weights _ _ _ _ _ _ _)
    have measurable_event (sort : η) : Measurable fun draws : Draws η =>
        (∏ event ∈ insert (name, some (sort, c sort)) before, weightOf θ draws event) *
          weights sorts z y θ l name (Function.update c sort (c sort + 1)) draws :=
      (product _).mul (measurable_weights _ _ _ _ _ _ _)
    rw [lintegral_add_left (Finset.measurable_fun_sum _ fun second _ =>
        (measurable_daughter second).const_mul z),
      lintegral_finsetSum _ fun second _ => (measurable_daughter second).const_mul z,
      lintegral_finsetSum _ fun sort _ => (measurable_event sort).const_mul _]
    simp_rw [lintegral_const_mul _ (measurable_daughter _),
      lintegral_const_mul _ (measurable_event _), daughters, events,
      Finset.prod_insert (fresh _)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    have mean (sort : η) :
        meanOf θ (name, some (sort, c sort)) = ENNReal.ofReal (1 / (1 + θ sort)) := by
      simp only [meanOf, Option.map_some, Option.getD_some]
    simp_rw [mean, ← mul_assoc, ← Finset.sum_mul]
    push_cast
    ring

/-- What a line weighs that has `m` divisions and `n` random events behind it. -/
private noncomputable def weighs (sorts : Finset η) (z : ℝ≥0∞) (y θ : η → ℕ) (m : ℕ) (n : η → ℕ)
    (W : η → ℝ) : ℝ≥0∞ :=
  z ^ m * ∏ sort ∈ sorts, (y sort : ℝ≥0∞) ^ n sort * weight (θ sort) (W sort)

/-- A line is one of those whose weights are added up. -/
private theorem IsPast.weight_le {draws : Draws η} {sorts : Finset η}
    {name₀ name : Name} {c₀ c : η → ℕ} {m : ℕ} {n : η → ℕ} {W : η → ℝ}
    (past : draws.IsPast sorts name₀ c₀ name c m n W) (z : ℝ≥0∞) (y θ : η → ℕ) :
    ∃ k, ∀ l, weighs sorts z y θ m n W * weights sorts z y θ l name c draws ≤
      weights sorts z y θ (k + l) name₀ c₀ draws := by
  induction past with
  | start => exact ⟨0, fun l => by simp [weighs, weight]⟩
  | @divide name c m n W second _ ih =>
    obtain ⟨k, ih⟩ := ih
    refine ⟨k + 1, fun l => le_trans ?_ ((ih (l + 1)).trans_eq (by congr 1; ring))⟩
    rw [show weighs sorts z y θ (m + 1) n W *
        weights sorts z y θ l (name.daughter second) 0 draws = weighs sorts z y θ m n W *
          (z * weights sorts z y θ l (name.daughter second) 0 draws) by unfold weighs; ring]
    gcongr
    rw [weights]
    exact (Finset.single_le_sum (f := fun second =>
      z * weights sorts z y θ l (name.daughter second) 0 draws)
        (fun _ _ => zero_le) (Finset.mem_univ second)).trans le_self_add
  | @strike name c c' m n W sort mem more others _ ih =>
    obtain ⟨k, ih⟩ := ih
    refine ⟨k + 1, fun l => ?_⟩
    obtain rfl : c' = Function.update c sort (c sort + 1) := by
      funext other
      by_cases eq : other = sort
      · subst eq; rw [more, Function.update_self]
      · rw [others other eq, Function.update_of_ne eq]
    refine le_trans ?_ ((ih (l + 1)).trans_eq (by congr 1; ring))
    have one : ∀ (n' : η → ℕ) (W' : η → ℝ), n' sort = n sort + 1 →
        W' sort = W sort + (draws (name, some (sort, c sort))).1 →
        (∀ other ≠ sort, n' other = n other ∧ W' other = W other) →
        weighs sorts z y θ m n' W' = weighs sorts z y θ m n W *
          (y sort * weightOf θ draws (name, some (sort, c sort))) := by
      intro n' W' n_eq W_eq rest
      unfold weighs
      rw [← Finset.mul_prod_erase _ _ mem, ← Finset.mul_prod_erase _ _ mem, n_eq, W_eq, weight_add,
        Finset.prod_congr rfl fun other other_mem => by
          rw [(rest other (Finset.ne_of_mem_erase other_mem)).1,
            (rest other (Finset.ne_of_mem_erase other_mem)).2]]
      simp only [weightOf, Option.map_some, Option.getD_some]
      ring
    rw [one _ _ (Function.update_self ..) (Function.update_self ..) fun other ne =>
      ⟨Function.update_of_ne ne .., Function.update_of_ne ne ..⟩, mul_assoc]
    gcongr
    rw [weights]
    exact (Finset.single_le_sum (f := fun sort =>
      y sort * weightOf θ draws (name, some (sort, c sort)) *
        weights sorts z y θ l name (Function.update c sort (c sort + 1)) draws)
          (fun _ _ => zero_le) mem).trans le_add_self

/-- **No line weighs much**, for almost all draws, where `y` is what an event of each sort weighs
and `θ` is many times as great. -/
private theorem ae_exists_weight_le [Finite η] : ∀ᵐ draws ∂law (η := η), ∀ (sorts : Finset η)
    (name₀ : Name) (c₀ y : η → ℕ), ∃ S : ℝ≥0∞, S ≠ ∞ ∧ ∀ {name c m n W},
      draws.IsPast sorts name₀ c₀ name c m n W →
        weighs sorts (ENNReal.ofReal (1 / 8)) y (fun s => 4 * sorts.card * y s) m n W ≤ S := by
  classical
  refine ae_all_iff.mpr fun sorts => ae_all_iff.mpr fun name₀ => ae_all_iff.mpr fun c₀ =>
    ae_all_iff.mpr fun y => ?_
  set θ : η → ℕ := fun s => 4 * sorts.card * y s with θ_eq
  -- each step takes away half of the mean weight
  have half : 2 * ENNReal.ofReal (1 / 8) +
      ∑ sort ∈ sorts, y sort * ENNReal.ofReal (1 / (1 + θ sort)) ≤ 2⁻¹ := by
    have small : ∑ sort ∈ sorts, (y sort : ℝ) * (1 / (1 + θ sort)) ≤ 1 / 4 := by
      refine (Finset.sum_le_card_nsmul sorts (fun sort => (y sort : ℝ) * (1 / (1 + θ sort)))
        (1 / (4 * sorts.card)) fun sort mem => ?_).trans ?_
      · have card : (0 : ℝ) < sorts.card := by exact_mod_cast Finset.card_pos.mpr ⟨sort, mem⟩
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        simp only [θ]
        push_cast
        linarith
      · rw [nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos sorts.card with zero | pos
        · rw [zero]; norm_num
        · have : (0 : ℝ) < sorts.card := by exact_mod_cast pos
          field_simp
          rfl
    have eq : ∑ sort ∈ sorts, (y sort : ℝ≥0∞) * ENNReal.ofReal (1 / (1 + θ sort)) =
        ENNReal.ofReal (∑ sort ∈ sorts, (y sort : ℝ) * (1 / (1 + θ sort))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      refine Finset.sum_congr rfl fun sort _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [eq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have finite : ∫⁻ draws, ∑' l, weights sorts (ENNReal.ofReal (1 / 8)) y θ l
      name₀ c₀ draws ∂law ≠ ∞ := by
    rw [lintegral_tsum fun l => (measurable_weights _ _ _ _ _ _ _).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∑' l : ℕ, (2⁻¹ : ℝ≥0∞) ^ l) ?_
      (ENNReal.tsum_le_tsum fun l => ?_)
    · rw [ENNReal.tsum_geometric]
      simp
    · have mean := lintegral_weights (sorts := sorts) (z := ENNReal.ofReal (1 / 8))
        (y := y) (θ := θ) l name₀ c₀ ∅ (by simp)
      simp only [Finset.prod_empty, one_mul] at mean
      rw [mean]
      gcongr
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun l =>
    (measurable_weights _ _ _ _ _ _ _).aemeasurable) finite] with draws sum_lt
  refine ⟨_, sum_lt.ne, fun {name c m n W} past => ?_⟩
  obtain ⟨k, le⟩ := past.weight_le (ENNReal.ofReal (1 / 8)) y θ
  have one := (le 0).trans (ENNReal.le_tsum (f := fun l => weights sorts (ENNReal.ofReal (1 / 8))
    y θ l name₀ c₀ draws) _)
  rwa [weights, mul_one] at one

/-! ### Only finitely many lines hurry -/

/-- **What an event weighs** that lets the waits of `j` higher ranks grow: enough for the `b`
divisions that it allows, and for what it adds to the exponents of `k` sorts of these ranks. -/
private noncomputable def heft (k b : ℕ) (C : ℝ) : ℕ → ℕ
  | 0 => 2 * 8 ^ b
  | j + 1 => ⌈2 * 8 ^ b * Real.exp (C * (k * (4 * k * heft k b C j)))⌉₊

private theorem heft_mono {k b : ℕ} {C : ℝ} (C_nonneg : 0 ≤ C) : Monotone (heft k b C) := by
  refine monotone_nat_of_le_succ fun j => ?_
  induction j with
  | zero =>
    have : (2 * 8 ^ b : ℝ) * 1 ≤ 2 * 8 ^ b * Real.exp (C * (k * (4 * k * heft k b C 0))) :=
      mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
    have := this.trans (Nat.le_ceil _)
    rw [mul_one] at this
    change 2 * 8 ^ b ≤ ⌈2 * 8 ^ b * Real.exp (C * (k * (4 * k * heft k b C 0)))⌉₊
    exact_mod_cast this
  | succ j ih => exact Nat.ceil_mono (by gcongr)

/-- **Only finitely many lines hurry.** Take the lines from a cell that have at most `a + b ∑ n`
divisions for their random events, and whose waits for each sort add up to at most `C (1 + N)`,
where `N` is the number of events of lower rank. For almost all draws these have a greatest number
of random events. -/
theorem ae_exists_le [Finite η] : ∀ᵐ draws ∂law (η := η), ∀ (sorts : Finset η) (name₀ : Name)
    (c₀ : η → ℕ) (rank : η → ℕ) (b a : ℕ) (C : ℝ), 0 ≤ C → ∃ most : ℕ, ∀ {name c m n W},
      draws.IsPast sorts name₀ c₀ name c m n W → m ≤ a + b * ∑ s ∈ sorts, n s →
      (∀ s ∈ sorts, W s ≤ C * (1 + ∑ t ∈ sorts with rank t < rank s, (n t : ℝ))) →
        ∑ s ∈ sorts, n s ≤ most := by
  filter_upwards [ae_exists_weight_le (η := η)] with
    draws bounded sorts name₀ c₀ rank b a C C_nonneg
  set k := sorts.card
  set R := sorts.sup rank
  set y : η → ℕ := fun s => heft k b C (R - rank s)
  set θ : η → ℕ := fun s => 4 * k * y s with θ_eq
  obtain ⟨S, finite, le⟩ := bounded sorts name₀ c₀ y
  have y_pos (s) : (0 : ℝ) < y s := by
    have : heft k b C 0 ≤ y s := heft_mono C_nonneg (Nat.zero_le _)
    exact_mod_cast (show 0 < heft k b C 0 by simp [heft]).trans_le this
  -- an event outweighs its divisions and what it adds to the waits of higher ranks
  have outweighs (t) (t_mem : t ∈ sorts) : (2 * 8 ^ b : ℝ) *
      Real.exp (C * ∑ s ∈ sorts with rank t < rank s, (θ s : ℝ)) ≤ y t := by
    rcases (sorts.filter fun s => rank t < rank s).eq_empty_or_nonempty with none | ⟨s, s_mem⟩
    · rw [none, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
      exact_mod_cast heft_mono (k := k) (b := b) C_nonneg (Nat.zero_le (R - rank t))
    · have below {s} (s_mem : s ∈ sorts.filter fun s => rank t < rank s) :
          rank s ≤ R ∧ rank t < rank s :=
        ⟨Finset.le_sup (f := rank) (Finset.mem_filter.mp s_mem).1, (Finset.mem_filter.mp s_mem).2⟩
      obtain ⟨j, j_eq⟩ : ∃ j, R - rank t = j + 1 := ⟨R - rank t - 1, by have := below s_mem; omega⟩
      change _ ≤ ((heft k b C (R - rank t) : ℕ) : ℝ)
      rw [j_eq, heft]
      refine le_trans ?_ (Nat.le_ceil _)
      gcongr
      refine (Finset.sum_le_card_nsmul _ _ (4 * k * heft k b C j : ℝ) fun s s_mem => ?_).trans ?_
      · have : y s ≤ heft k b C j := heft_mono C_nonneg (by have := below s_mem; omega)
        simp only [θ]
        push_cast
        gcongr
      · rw [nsmul_eq_mul]
        gcongr
        exact Finset.card_le_card (Finset.filter_subset (fun s => rank t < rank s) sorts)
  obtain ⟨most, more⟩ := pow_unbounded_of_one_lt
    (S.toReal * (8 ^ a * Real.exp (C * ∑ s ∈ sorts, (θ s : ℝ)))) one_lt_two
  refine ⟨most, fun {name c m n W} past few short => ?_⟩
  set N := ∑ s ∈ sorts, n s with N_eq
  have one := le past
  have real : weighs sorts (ENNReal.ofReal (1 / 8)) y θ m n W = ENNReal.ofReal ((1 / 8) ^ m *
      ∏ s ∈ sorts, ((y s : ℝ) ^ n s * Real.exp (-(θ s * W s)))) := by
    rw [weighs, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine congrArg _ (Finset.prod_congr rfl fun s _ => ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, weight]
  rw [real, ENNReal.ofReal_le_iff_le_toReal finite] at one
  -- what the waits add to the exponent, counted by the events that let them grow
  have exponent : ∑ s ∈ sorts, (θ s : ℝ) * W s ≤ C * ∑ s ∈ sorts, (θ s : ℝ) +
      ∑ t ∈ sorts, n t * (C * ∑ s ∈ sorts with rank t < rank s, (θ s : ℝ)) := by
    refine (Finset.sum_le_sum fun s mem =>
      mul_le_mul_of_nonneg_left (short s mem) (Nat.cast_nonneg _)).trans_eq ?_
    have swap : ∑ s ∈ sorts, ∑ t ∈ sorts with rank t < rank s, (θ s : ℝ) * (C * n t) =
        ∑ t ∈ sorts, ∑ s ∈ sorts with rank t < rank s, (θ s : ℝ) * (C * n t) := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    calc ∑ s ∈ sorts, (θ s : ℝ) * (C * (1 + ∑ t ∈ sorts with rank t < rank s, (n t : ℝ)))
        = ∑ s ∈ sorts, C * (θ s : ℝ) +
            ∑ s ∈ sorts, ∑ t ∈ sorts with rank t < rank s, (θ s : ℝ) * (C * n t) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [mul_add, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum, mul_comm C]
      _ = _ := by
          rw [swap, Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
  have product : (2 * 8 ^ b : ℝ) ^ N * Real.exp (-(C * ∑ s ∈ sorts, (θ s : ℝ))) ≤
      ∏ s ∈ sorts, ((y s : ℝ) ^ n s * Real.exp (-(θ s * W s))) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    have grown : (2 * 8 ^ b : ℝ) ^ N *
        Real.exp (∑ t ∈ sorts, n t * (C * ∑ s ∈ sorts with rank t < rank s, (θ s : ℝ))) ≤
          ∏ s ∈ sorts, (y s : ℝ) ^ n s := by
      rw [N_eq, ← Finset.prod_pow_eq_pow_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun t t_mem => ?_
      rw [Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (outweighs t t_mem) _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right grown (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    linarith
  have divided : (1 / 8 : ℝ) ^ (a + b * N) ≤ (1 / 8) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) few
  have least := (mul_le_mul divided product (by positivity) (by positivity)).trans one
  have power : (1 / 8 : ℝ) ^ (a + b * N) * (8 ^ a * (8 ^ b) ^ N) = 1 := by
    rw [← pow_mul, ← pow_add, ← mul_pow]
    norm_num
  have inverse : Real.exp (-(C * ∑ s ∈ sorts, (θ s : ℝ))) *
      Real.exp (C * ∑ s ∈ sorts, (θ s : ℝ)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have eq : (1 / 8 : ℝ) ^ (a + b * N) *
      ((2 * 8 ^ b) ^ N * Real.exp (-(C * ∑ s ∈ sorts, (θ s : ℝ)))) *
        (8 ^ a * Real.exp (C * ∑ s ∈ sorts, (θ s : ℝ))) = 2 ^ N := by
    rw [mul_pow]
    linear_combination (2 : ℝ) ^ N * power * Real.exp (-(C * ∑ s ∈ sorts, (θ s : ℝ))) *
      Real.exp (C * ∑ s ∈ sorts, (θ s : ℝ)) + (2 : ℝ) ^ N * inverse
  have last : (2 : ℝ) ^ N ≤ S.toReal * (8 ^ a * Real.exp (C * ∑ s ∈ sorts, (θ s : ℝ))) :=
    eq ▸ mul_le_mul_of_nonneg_right least (by positivity)
  exact ((pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (last.trans_lt more)).le

end MicroSimulator.Draws

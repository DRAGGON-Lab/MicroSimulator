module

public import Mathlib.Algebra.Order.Ring.Rat /- order of the rationals -/
public import MicroSimulator.Document.Format.Model /- Model, Strain.changeCondition -/

/-!
# Loops of changes of strain

A cell may change its strain where a species is high and change back where it is low. If the two
conditions can hold at one instant, the cell could change back and forth forever at that instant. If
they cannot, the level has to travel from the one to the other in between. That takes time, so only
so many changes fall in any time. A switch that turns on above one level and off below a lower one
is such a loop, as in a colony that senses its density by a signal.

`Expression.claims` reads from a condition what it says of the levels of a cell, which are the
signals around it, its species and properties, its place, its biomass, and its length. A comparison
says that some weighted sum of levels is at least a number. So `a + b > 2` does, and `a < b` says
that `b - a` is at least zero. Two claims are *opposed* where one is about the negative of the sum
of the other, and the two numbers add up to more than zero. That is so where one claim puts a sum
above a number and the other puts it below a lesser one.
`Model.unwinds` asks that every loop of conditions have two opposed claims along it. It follows all
ways through the strains that come back to where they began, and gives up on a way as soon as two of
its claims are opposed.

`exists_opposed` is what this gives: a cell that has gone through as many changes on conditions as
there are strains has met two opposed claims among them.
-/

@[expose] public section

namespace MicroSimulator

namespace Document

/-- **The levels that a cell has by itself**, for species indexed by `ξ` and properties by `π`. -/
inductive Own (ξ π : Type*) where
  /-- the level of a species -/
  | species (s : ξ)
  /-- the value of a property -/
  | property (p : π)
  /-- a coordinate of the center -/
  | center (j : Fin 3)
  /-- the biomass -/
  | biomass
  /-- the length of the centerline under the load -/
  | length
  deriving DecidableEq, Fintype

/-- **The names of the levels of a cell**: the signals around it, and its own levels. -/
abbrev _root_.MicroSimulator.Vocabulary.Level (names : Vocabulary) : Type :=
  Fin names.signals ⊕ Own (Fin names.species) (Fin names.properties)

/-- **A claim about levels**: a weighted sum of them is at least a number. -/
structure Claim (ι : Type*) where
  /-- the weight of each level -/
  of : ι → ℚ
  /-- the number -/
  value : ℚ

namespace Claim

variable {ι : Type*} [Fintype ι]

/-- **What a claim says** of the levels. -/
def Holds (claim : Claim ι) (v : ι → ℝ) : Prop :=
  (claim.value : ℝ) ≤ ∑ i, (claim.of i : ℝ) * v i

/-- **Two claims are opposed**: what one says to be above a number the other says to be below a
lesser one. -/
def isOpposed (a b : Claim ι) : Bool :=
  decide (∀ i, a.of i + b.of i = 0) && decide (0 < a.value + b.value)

/-- **The claims of a list cannot hold together**, since two of them are opposed. -/
def areApart (claims : List (Claim ι)) : Bool :=
  claims.any fun a => claims.any fun b => a.isOpposed b

/-- **Where opposed claims hold some level differs**, by at least some distance. -/
theorem exists_apart {a b : Claim ι} (opposed : a.isOpposed b) : ∃ δ : ℝ, 0 < δ ∧
    ∀ v w : ι → ℝ, a.Holds v → b.Holds w → ∃ i, δ ≤ |v i - w i| := by
  simp only [isOpposed, Bool.and_eq_true, decide_eq_true_eq] at opposed
  obtain ⟨turned, more⟩ := opposed
  have more' : (0 : ℝ) < a.value + b.value := mod_cast more
  have turned' (i : ι) : (b.of i : ℝ) = -a.of i := by
    have : ((a.of i + b.of i : ℚ) : ℝ) = 0 := mod_cast turned i
    push_cast at this
    linarith
  set S : ℝ := ∑ i, |(a.of i : ℝ)|
  have S_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(a.value + b.value) / (1 + S), by positivity, fun v w holds holds' => ?_⟩
  by_contra! near
  have total : (a.value : ℝ) + b.value ≤ ∑ i, (a.of i : ℝ) * (v i - w i) := by
    refine (add_le_add holds holds').trans_eq ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [turned' i]; ring
  have small : ∑ i, (a.of i : ℝ) * (v i - w i) ≤ S * ((a.value + b.value) / (1 + S)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (near i).le (abs_nonneg _)
  have less : S * ((a.value + b.value) / (1 + S)) < a.value + b.value := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end Claim

end Document

namespace Expression

open Document

variable {κ ξ π : Type*} [DecidableEq κ] [DecidableEq ξ] [DecidableEq π]

/-- A level by itself. -/
def level (v : κ ⊕ Own ξ π) : Option ((κ ⊕ Own ξ π → ℚ) × ℚ) :=
  some (Pi.single v 1, 0)

/-- **The weighted sum of levels that an expression is**, with a number to add to it, if it is
one. -/
def linear : Expression κ ξ π → Option ((κ ⊕ Own ξ π → ℚ) × ℚ)
  | constant value => some (0, value)
  | signal k => level (.inl k)
  | species s => level (.inr (.species s))
  | property p => level (.inr (.property p))
  | cell .x => level (.inr (.center 0))
  | cell .y => level (.inr (.center 1))
  | cell .z => level (.inr (.center 2))
  | cell .volume => level (.inr .biomass)
  | cell .length => level (.inr .length)
  | unary .negate a => a.linear.map fun f => (-f.1, -f.2)
  | binary .add a b => a.linear.bind fun f => b.linear.map fun g => (f.1 + g.1, f.2 + g.2)
  | binary .subtract a b => a.linear.bind fun f => b.linear.map fun g => (f.1 - g.1, f.2 - g.2)
  | binary .multiply (constant c) a => a.linear.map fun f => (c • f.1, c * f.2)
  | binary .multiply a (constant c) => a.linear.map fun f => (c • f.1, c * f.2)
  | binary .divide a (constant c) => a.linear.map fun f => (c⁻¹ • f.1, c⁻¹ * f.2)
  | _ => none

/-- What `a ≥ b` says of the levels, where both sides are weighted sums of them. -/
def claimsOfLe (a b : Expression κ ξ π) : List (Claim (κ ⊕ Own ξ π)) :=
  ((binary .subtract a b).linear.map fun f => ⟨f.1, -f.2⟩).toList

/-- **What a condition says of the levels** where it holds. -/
def claims : Expression κ ξ π → List (Claim (κ ⊕ Own ξ π))
  | binary .greater a b | binary .greaterEqual a b => claimsOfLe a b
  | binary .less a b | binary .lessEqual a b => claimsOfLe b a
  | binary .minimum a b | binary .multiply a b => a.claims ++ b.claims
  | _ => []

omit [DecidableEq κ] [DecidableEq ξ] [DecidableEq π] in
/-- **The levels that claims are about**, as a scope has them. -/
def _root_.MicroSimulator.Scope.levels (scope : Scope κ ξ π) : κ ⊕ Own ξ π → ℝ :=
  Sum.elim scope.signal fun
    | .species s => scope.species s
    | .property p => scope.property p
    | .center 0 => scope.cell .x
    | .center 1 => scope.cell .y
    | .center 2 => scope.cell .z
    | .biomass => scope.cell .volume
    | .length => scope.cell .length

variable [Fintype κ] [Fintype ξ] [Fintype π] {scope : Scope κ ξ π}

/-- The value of a weighted sum of levels, with a number to add to it. -/
def sumOf (f : (κ ⊕ Own ξ π → ℚ) × ℚ) (v : κ ⊕ Own ξ π → ℝ) : ℝ :=
  ∑ i, (f.1 i : ℝ) * v i + f.2

/-- A level by itself has its value. -/
private theorem sumOf_level {v : κ ⊕ Own ξ π} {f} (is : level v = some f) :
    sumOf f scope.levels = scope.levels v := by
  obtain rfl := Option.some.inj is
  rw [sumOf, Finset.sum_eq_single v (fun i _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
  simp

omit [DecidableEq κ] [DecidableEq ξ] [DecidableEq π] in
/-- A multiple of a weighted sum is one. -/
private theorem sumOf_smul (c : ℚ) (f : (κ ⊕ Own ξ π → ℚ) × ℚ) (v : κ ⊕ Own ξ π → ℝ) :
    sumOf (c • f.1, c * f.2) v = c * sumOf f v := by
  simp only [sumOf, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_add, Finset.mul_sum, mul_assoc]

/-- **An expression has the value of its weighted sum.** -/
theorem value_of_linear {e : Expression κ ξ π} {f} (is : e.linear = some f) :
    e.value scope = sumOf f scope.levels := by
  fun_induction linear e generalizing f with
  | case1 number =>
    obtain rfl := Option.some.inj is
    simp [value, sumOf]
  | case2 | case3 | case4 | case5 | case6 | case7 | case8 | case9 => exact (sumOf_level is).symm
  | case10 a step =>
    obtain ⟨g, g_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [value, UnaryOp.apply, step g_eq, sumOf, Pi.neg_apply, Rat.cast_neg, neg_mul,
      Finset.sum_neg_distrib, neg_add]
  | case11 a b left right =>
    obtain ⟨g, g_eq, is⟩ := Option.bind_eq_some_iff.mp is
    obtain ⟨h, h_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [value, BinaryOp.apply, left g_eq, right h_eq, sumOf, Pi.add_apply, Rat.cast_add,
      add_mul, Finset.sum_add_distrib]
    ring
  | case12 a b left right =>
    obtain ⟨g, g_eq, is⟩ := Option.bind_eq_some_iff.mp is
    obtain ⟨h, h_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [value, BinaryOp.apply, left g_eq, right h_eq, sumOf, Pi.sub_apply, Rat.cast_sub,
      sub_mul, Finset.sum_sub_distrib]
    ring
  | case13 c a step =>
    obtain ⟨g, g_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    rw [sumOf_smul, ← step g_eq]
    rfl
  | case14 a c _ step =>
    obtain ⟨g, g_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    rw [sumOf_smul, ← step g_eq, mul_comm]
    rfl
  | case15 a c step =>
    obtain ⟨g, g_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    rw [sumOf_smul, ← step g_eq, Rat.cast_inv, ← div_eq_inv_mul]
    rfl
  | case16 => exact absurd is (by simp)

/-- What a comparison says holds where the comparison does. -/
theorem holds_of_mem_claimsOfLe {a b : Expression κ ξ π} (le : b.value scope ≤ a.value scope)
    {claim : Claim (κ ⊕ Own ξ π)} (mem : claim ∈ claimsOfLe a b) : claim.Holds scope.levels := by
  simp only [claimsOfLe, Option.mem_toList, Option.map_eq_some_iff] at mem
  obtain ⟨f, is, rfl⟩ := mem
  have same := value_of_linear (scope := scope) is
  simp only [value, BinaryOp.apply, sumOf] at same
  simp only [Claim.Holds, Rat.cast_neg]
  linarith

/-- What has a verdict that is not negative holds. -/
private theorem of_verdict {p : Prop} [Decidable p] (due : 0 ≤ verdict (if p then 1 else 0)) :
    p := by
  by_contra fails
  simp only [verdict, ite_eq_right fails, ne_eq, not_true_eq_false, ite_false] at due
  norm_num at due

/-- **What a condition says holds where the condition is met.** -/
theorem holds_of_mem_claims {e : Expression κ ξ π} (due : 0 ≤ e.margin scope)
    {claim : Claim (κ ⊕ Own ξ π)} (mem : claim ∈ e.claims) : claim.Holds scope.levels := by
  classical
  induction e with
  | binary op a b iha ihb =>
    cases op <;> simp only [claims, List.not_mem_nil, List.mem_append] at mem
    case greater | greaterEqual | less | lessEqual =>
      refine holds_of_mem_claimsOfLe ?_ mem
      unfold margin at due
      split_ifs at due
      · have := of_verdict due
        linarith
      · linarith
    case minimum | multiply =>
      have both := le_min_iff.mp due
      exact mem.elim (iha both.1) (ihb both.2)
  | _ => simp [claims] at mem

end Expression

namespace Model

open Document

variable (model : Model)

/-- **What changes a cell of a strain on a condition**: the strain that it becomes one of, and what
the condition says. -/
def switchesOf (s : Fin model.names.strains) : List (Fin model.names.strains ×
    List (Claim model.names.Level)) :=
  (model.strain s).transitions.filterMap fun change => match change.trigger with
    | .condition condition => some (change.target, condition.claims)
    | .neighbors .. => none

/-- **All ways back to a strain have opposed claims along them**, if they take at most so many
changes from the strain `s` on, and `met` is what the conditions before said. -/
def unwindsFrom (home : Fin model.names.strains) : ℕ → Fin model.names.strains →
    List (Claim model.names.Level) → Bool
  | 0, _, _ => true
  | n + 1, s, met => (model.switchesOf s).all fun change =>
    Claim.areApart (met ++ change.2) ||
      (change.1 ≠ home && unwindsFrom home n change.1 (met ++ change.2))

/-- **No loop of conditions can be gone around at one instant.** -/
def unwinds : Bool :=
  decide (∀ s, model.unwindsFrom s model.names.strains s [])

variable {model}

/-- A way back to a strain has opposed claims along it. -/
private theorem areApart_of_unwindsFrom {home : Fin model.names.strains} {n : ℕ}
    {s : ℕ → Fin model.names.strains}
    {claims : ℕ → List (Claim model.names.Level)}
    {met : List (Claim model.names.Level)}
    (unwinds : model.unwindsFrom home n (s 0) met) {m : ℕ} (m_lt : m < n)
    (steps : ∀ j ≤ m, (s (j + 1), claims j) ∈ model.switchesOf (s j)) (back : s (m + 1) = home) :
    Claim.areApart (met ++ (List.range (m + 1)).flatMap claims) := by
  have grows {some : List (Claim model.names.Level)} (more)
      (apart : Claim.areApart some) : Claim.areApart (some ++ more) := by
    simp only [Claim.areApart, List.any_eq_true] at apart ⊢
    obtain ⟨high, high_mem, low, low_mem, opposed⟩ := apart
    exact ⟨high, List.mem_append_left _ high_mem, low, List.mem_append_left _ low_mem, opposed⟩
  induction m generalizing n s claims met with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have one := List.all_eq_true.mp unwinds _ (steps 0 le_rfl)
    simpa [back] using one
  | succ m step =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have one := List.all_eq_true.mp unwinds _ (steps 0 (Nat.zero_le _))
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ← List.append_assoc]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at one
    rcases one with apart | ⟨_, rest⟩
    · exact grows _ apart
    · exact step (s := fun j => s (j + 1)) (claims := fun j => claims (j + 1)) rest (by omega)
        (fun j j_le => steps (j + 1) (by omega)) back

/-- **Opposed claims are met again and again.** Of as many changes on conditions as there are
strains, two have conditions that are opposed. -/
theorem exists_opposed (unwinds : model.unwinds) {s : ℕ → Fin model.names.strains}
    {claims : ℕ → List (Claim model.names.Level)}
    (steps : ∀ j < model.names.strains, (s (j + 1), claims j) ∈ model.switchesOf (s j)) :
    ∃ i < model.names.strains, ∃ j < model.names.strains, ∃ high ∈ claims i, ∃ low ∈ claims j,
      high.isOpposed low := by
  -- one strain comes twice
  obtain ⟨a, b, less, same⟩ : ∃ a b : Fin (model.names.strains + 1), a < b ∧ s a = s b := by
    obtain ⟨a, b, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun a : Fin (model.names.strains + 1) => s a) (by simp)
    rcases lt_or_gt_of_ne ne with less | more
    exacts [⟨a, b, less, same⟩, ⟨b, a, more, same.symm⟩]
  have less' : (a : ℕ) < b := less
  have b_le := Nat.lt_succ_iff.mp b.2
  have apart := areApart_of_unwindsFrom (s := fun j => s (a + j))
    (claims := fun j => claims (a + j)) (m := b - a - 1) (of_decide_eq_true unwinds (s a))
    (by omega) (fun j j_le => steps (a + j) (by omega))
    (by simp only [show (a : ℕ) + (b - a - 1 + 1) = b by omega, same])
  simp only [Claim.areApart, List.any_eq_true, List.nil_append, List.mem_flatMap,
    List.mem_range] at apart
  obtain ⟨high, ⟨i, i_lt, high_mem⟩, low, ⟨j, j_lt, low_mem⟩, opposed⟩ := apart
  exact ⟨a + i, by omega, a + j, by omega, high, high_mem, low, low_mem, opposed⟩

/-- **Where opposed claims hold some level differs**, by at least a distance that is the same for
all conditions of a model. -/
theorem exists_gap (model : Model) : ∃ δ : ℝ, 0 < δ ∧
    ∀ s s', ∀ change ∈ model.switchesOf s, ∀ change' ∈ model.switchesOf s',
      ∀ a ∈ change.2, ∀ b ∈ change'.2, a.isOpposed b →
        ∀ v w, a.Holds v → b.Holds w → ∃ i, δ ≤ |v i - w i| := by
  let all := (List.finRange model.names.strains).flatMap fun s =>
    (model.switchesOf s).flatMap (·.2)
  have least (list : List (Claim model.names.Level × Claim model.names.Level)) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ pair ∈ list, pair.1.isOpposed pair.2 →
        ∀ v w, pair.1.Holds v → pair.2.Holds w → ∃ i, δ ≤ |v i - w i| := by
    induction list with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons pair rest step =>
      obtain ⟨δ, δ_pos, apart⟩ := step
      by_cases opposed : pair.1.isOpposed pair.2
      · obtain ⟨ε, ε_pos, apart'⟩ := Claim.exists_apart opposed
        refine ⟨min δ ε, lt_min δ_pos ε_pos, fun other mem holds v w first second => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · obtain ⟨i, le⟩ := apart' v w first second
          exact ⟨i, (min_le_right _ _).trans le⟩
        · obtain ⟨i, le⟩ := apart other mem holds v w first second
          exact ⟨i, (min_le_left _ _).trans le⟩
      · refine ⟨δ, δ_pos, fun other mem holds => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        exacts [absurd holds opposed, apart other mem holds]
  obtain ⟨δ, δ_pos, apart⟩ := least (all.product all)
  refine ⟨δ, δ_pos, fun s s' change mem change' mem' a a_mem b b_mem opposed =>
    apart (a, b) (List.mem_product.mpr ⟨?_, ?_⟩) opposed⟩
  exacts [List.mem_flatMap.mpr ⟨s, List.mem_finRange s, List.mem_flatMap.mpr ⟨_, mem, a_mem⟩⟩,
    List.mem_flatMap.mpr ⟨s', List.mem_finRange s', List.mem_flatMap.mpr ⟨_, mem', b_mem⟩⟩]

end Model

end MicroSimulator

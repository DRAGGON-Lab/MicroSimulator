module

public import MicroSimulator.Document.Check.Gradual /- isGradual, AreLevels -/
public import MicroSimulator.Document.Format.Model /- Model, Strain.changeCondition -/

/-!
# Loops of changes of strain

A cell may change its strain where a species is high and change back where it is low. If the two
conditions can hold at one instant, the cell could change back and forth forever at that instant. If
they cannot, the level has to travel from the one to the other in between. That takes time, so only
so many changes fall in any time. A switch that turns on above one level and off below a lower one
is such a loop, as in a colony that senses its density by a signal.

`Expression.claims` reads from a condition what it says of the levels of a cell. A comparison says
that some weighted sum is at least a number, where the terms are any expressions that follow the
levels without a jump, `Expression.isGradual`. So `a b + c > 2` does, and `a < b` says that `b - a`
is at least zero. Two claims are *opposed* where one is about the negative of the sum of the other,
and the two numbers add up to more than zero. That is so where one claim puts a sum above a number
and the other puts it below a lesser one. Terms are taken for the same where they are written alike.
`Model.unwinds` asks that every loop of conditions have two opposed claims along it. It follows all
ways through the strains that come back to where they began, and gives up on a way as soon as two of
its claims are opposed.

`exists_opposed` is what this gives: a cell that has gone through as many changes on conditions as
there are strains has met two opposed claims among them.
-/

@[expose] public section

namespace MicroSimulator

namespace Document

/-- **The names of the levels of a cell**: the signals around it, and its own levels. -/
abbrev _root_.MicroSimulator.Vocabulary.Level (names : Vocabulary) : Type :=
  Fin names.signals ⊕ Own (Fin names.species) (Fin names.properties)

/-- **Weighted sums of gradual expressions.** -/
abbrev WeightedSum (κ ξ π : Type*) := List (ℚ × {e : Expression κ ξ π // e.isGradual})

namespace WeightedSum

variable {κ ξ π : Type*}

/-- The value of a weighted sum. -/
noncomputable def value (sum : WeightedSum κ ξ π) (v : κ ⊕ Own ξ π → ℝ) : ℝ :=
  (sum.map fun part => (part.1 : ℝ) * part.2.1.valueAt v).sum

/-- A multiple of a weighted sum. -/
def scale (c : ℚ) (sum : WeightedSum κ ξ π) : WeightedSum κ ξ π :=
  sum.map fun part => (c * part.1, part.2)

/-- It has the multiple of the value. -/
theorem value_scale (c : ℚ) (sum : WeightedSum κ ξ π) (v : κ ⊕ Own ξ π → ℝ) :
    value (scale c sum) v = c * value sum v := by
  simp [value, scale, Function.comp_def, mul_assoc, List.sum_map_mul_left]

/-- The value of two sums together is that of both. -/
theorem value_append (first second : WeightedSum κ ξ π) (v : κ ⊕ Own ξ π → ℝ) :
    value (first ++ second) v = value first v + value second v := by
  simp [value]

/-- **A weighted sum of gradual expressions has no jump.** -/
theorem continuousOn_value (sum : WeightedSum κ ξ π) :
    ContinuousOn (value sum) {v | AreLevels v} := by
  induction sum with
  | nil => exact continuousOn_const
  | cons part rest step =>
    simp only [funext fun v => show value (part :: rest) v =
      (part.1 : ℝ) * part.2.1.valueAt v + value rest v from List.sum_cons]
    exact (continuousOn_const.mul (Expression.continuousOn_valueAt part.2.2)).add step

variable [DecidableEq κ] [DecidableEq ξ] [DecidableEq π]

/-- **The weight of an expression** in a sum, in which it may come more than once. -/
def weight (sum : WeightedSum κ ξ π) (e : {e : Expression κ ξ π // e.isGradual}) : ℚ :=
  ((sum.filter (·.2 = e)).map (·.1)).sum

/-- **A sum in which every weight is zero is zero**, whatever the levels. -/
theorem value_eq_zero {sum : WeightedSum κ ξ π} (none : ∀ part ∈ sum, weight sum part.2 = 0)
    (v : κ ⊕ Own ξ π → ℝ) : value sum v = 0 := by
  let whole (sum : WeightedSum κ ξ π) : {e : Expression κ ξ π // e.isGradual} →₀ ℚ :=
    (sum.map fun part => Finsupp.single part.2 part.1).sum
  have weights (sum : WeightedSum κ ξ π) (e) : whole sum e = weight sum e := by
    induction sum with
    | nil => rfl
    | cons part rest step =>
      change (Finsupp.single part.2 part.1 + whole rest) e = _
      rw [Finsupp.add_apply, step, Finsupp.single_apply]
      by_cases same : part.2 = e <;> simp [weight, same]
  have values (sum : WeightedSum κ ξ π) :
      value sum v = (whole sum).sum fun e w => (w : ℝ) * e.1.valueAt v := by
    induction sum with
    | nil => rfl
    | cons part rest step =>
      change _ = (Finsupp.single part.2 part.1 + whole rest).sum _
      rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
        Finsupp.sum_single_index (by simp), ← step]
      exact List.sum_cons
  have zero : whole sum = 0 := by
    ext e
    rw [weights]
    by_cases mem : ∃ part ∈ sum, part.2 = e
    · obtain ⟨part, mem, rfl⟩ := mem
      exact none part mem
    · push Not at mem
      rw [weight, List.filter_eq_nil_iff.mpr (by simpa using mem)]
      rfl
  rw [values, zero, Finsupp.sum_zero_index]

end WeightedSum

/-- **A claim about levels**: a weighted sum of expressions of them is at least a number. -/
structure Claim (κ ξ π : Type*) where
  /-- the sum -/
  of : WeightedSum κ ξ π
  /-- the number -/
  value : ℚ

/-- **The claims about the levels of a cell.** -/
abbrev _root_.MicroSimulator.Vocabulary.Claim (names : Vocabulary) : Type :=
  Document.Claim (Fin names.signals) (Fin names.species) (Fin names.properties)

namespace Claim

variable {κ ξ π : Type*}

/-- **What a claim says** of the levels. -/
def Holds (claim : Claim κ ξ π) (v : κ ⊕ Own ξ π → ℝ) : Prop :=
  (claim.value : ℝ) ≤ claim.of.value v

variable [DecidableEq κ] [DecidableEq ξ] [DecidableEq π]

/-- **Two claims are opposed**: what one says to be above a number the other says to be below a
lesser one. -/
def isOpposed (a b : Claim κ ξ π) : Bool :=
  decide (∀ part ∈ a.of ++ b.of, WeightedSum.weight (a.of ++ b.of) part.2 = 0) &&
    decide (0 < a.value + b.value)

/-- **The claims of a list cannot hold together**, since two of them are opposed. -/
def areApart (claims : List (Claim κ ξ π)) : Bool :=
  claims.any fun a => claims.any fun b => a.isOpposed b

/-- **Where opposed claims hold some level differs**, by at least some distance, among levels up to
a size `R`. -/
theorem exists_apart [Finite κ] [Finite ξ] [Finite π] {a b : Claim κ ξ π}
    (opposed : a.isOpposed b) (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧
      ∀ v w, AreLevels v → AreLevels w → (∀ i, |v i| ≤ R) → (∀ i, |w i| ≤ R) →
        a.Holds v → b.Holds w → ∃ i, δ ≤ |v i - w i| := by
  simp only [isOpposed, Bool.and_eq_true, decide_eq_true_eq] at opposed
  obtain ⟨turned, more⟩ := opposed
  have more' : (0 : ℝ) < a.value + b.value := mod_cast more
  obtain ⟨δ, δ_pos, near⟩ := AreLevels.exists_near a.of.continuousOn_value R more'
  refine ⟨δ, δ_pos, fun v w levels levels' small small' holds holds' => ?_⟩
  by_contra! close
  have less := (abs_lt.mp (near v w levels levels' small small' close)).2
  have sum := WeightedSum.value_eq_zero turned w
  rw [WeightedSum.value_append] at sum
  unfold Holds at holds holds'
  linarith

end Claim

end Document

namespace Expression

open Document

variable {κ ξ π : Type*}

/-- **The weighted sum of gradual expressions that an expression is**, with a number to add to it,
if it is one. -/
def linear : Expression κ ξ π → Option (WeightedSum κ ξ π × ℚ)
  | constant value => some ([], value)
  | unary .negate a => a.linear.map fun f => (.scale (-1) f.1, -f.2)
  | binary .add a b => a.linear.bind fun f => b.linear.map fun g => (f.1 ++ g.1, f.2 + g.2)
  | binary .subtract a b =>
    a.linear.bind fun f => b.linear.map fun g => (f.1 ++ .scale (-1) g.1, f.2 - g.2)
  | binary .multiply (constant c) a => a.linear.map fun f => (.scale c f.1, c * f.2)
  | binary .multiply a (constant c) => a.linear.map fun f => (.scale c f.1, c * f.2)
  | binary .divide a (constant c) => a.linear.map fun f => (.scale c⁻¹ f.1, c⁻¹ * f.2)
  | e => if gradual : e.isGradual then some ([(1, ⟨e, gradual⟩)], 0) else none

/-- What `a ≥ b` says of the levels, where both sides are such sums. -/
def claimsOfLe (a b : Expression κ ξ π) : List (Claim κ ξ π) :=
  ((binary .subtract a b).linear.map fun f => ⟨f.1, -f.2⟩).toList

/-- **What a condition says of the levels** where it holds. -/
def claims : Expression κ ξ π → List (Claim κ ξ π)
  | binary .greater a b | binary .greaterEqual a b => claimsOfLe a b
  | binary .less a b | binary .lessEqual a b => claimsOfLe b a
  | binary .minimum a b | binary .multiply a b => a.claims ++ b.claims
  | _ => []

variable {scope : Scope κ ξ π}
  (surface : scope.cell .surfaceArea = surfaceOf (scope.cell .length) (scope.cell .radius))
include surface

/-- **An expression has the value of its weighted sum.** -/
theorem value_of_linear {e : Expression κ ξ π} {f} (is : e.linear = some f) :
    e.value scope = f.1.value scope.levels + f.2 := by
  fun_induction linear e generalizing f with
  | case1 number =>
    obtain rfl := Option.some.inj is
    simp [value, WeightedSum.value]
  | case2 a step =>
    obtain ⟨g, g_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [value, UnaryOp.apply, step g_eq, WeightedSum.value_scale]
    push_cast
    ring
  | case3 a b left right =>
    obtain ⟨g, g_eq, is⟩ := Option.bind_eq_some_iff.mp is
    obtain ⟨h, h_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [value, BinaryOp.apply, left g_eq, right h_eq, WeightedSum.value_append]
    push_cast
    ring
  | case4 a b left right =>
    obtain ⟨g, g_eq, is⟩ := Option.bind_eq_some_iff.mp is
    obtain ⟨h, h_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [value, BinaryOp.apply, left g_eq, right h_eq, WeightedSum.value_append,
      WeightedSum.value_scale]
    push_cast
    ring
  | case5 c a step =>
    obtain ⟨g, g_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [value, BinaryOp.apply, step g_eq, WeightedSum.value_scale]
    push_cast
    ring
  | case6 a c _ step =>
    obtain ⟨g, g_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [value, BinaryOp.apply, step g_eq, WeightedSum.value_scale]
    push_cast
    ring
  | case7 a c step =>
    obtain ⟨g, g_eq, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [value, BinaryOp.apply, step g_eq, WeightedSum.value_scale]
    push_cast
    rw [div_eq_inv_mul, mul_add]
  | case8 e _ _ _ _ _ _ _ gradual =>
    obtain rfl := Option.some.inj is
    simp [WeightedSum.value, valueAt_levels gradual surface]
  | case9 => exact absurd is (by simp)

/-- What a comparison says holds where the comparison does. -/
theorem holds_of_mem_claimsOfLe {a b : Expression κ ξ π} (le : b.value scope ≤ a.value scope)
    {claim : Claim κ ξ π} (mem : claim ∈ claimsOfLe a b) : claim.Holds scope.levels := by
  simp only [claimsOfLe, Option.mem_toList, Option.map_eq_some_iff] at mem
  obtain ⟨f, is, rfl⟩ := mem
  have same := value_of_linear surface is
  simp only [value, BinaryOp.apply] at same
  simp only [Claim.Holds, Rat.cast_neg]
  linarith

omit surface in
/-- What has a verdict that is not negative holds. -/
private theorem of_verdict {p : Prop} [Decidable p] (due : 0 ≤ verdict (if p then 1 else 0)) :
    p := by
  by_contra fails
  simp only [verdict, ite_eq_right fails, ne_eq, not_true_eq_false, ite_false] at due
  norm_num at due

/-- **What a condition says holds where the condition is met.** -/
theorem holds_of_mem_claims {e : Expression κ ξ π} (due : 0 ≤ e.margin scope)
    {claim : Claim κ ξ π} (mem : claim ∈ e.claims) : claim.Holds scope.levels := by
  induction e with
  | binary op a b iha ihb =>
    cases op <;> simp only [claims, List.not_mem_nil, List.mem_append] at mem
    case greater | greaterEqual | less | lessEqual =>
      refine holds_of_mem_claimsOfLe surface ?_ mem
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
    List model.names.Claim) :=
  (model.strain s).transitions.filterMap fun change => match change.trigger with
    | .condition condition => some (change.target, condition.claims)
    | .neighbors .. => none

/-- **All ways back to a strain have opposed claims along them**, if they take at most so many
changes from the strain `s` on, and `met` is what the conditions before said. -/
def unwindsFrom (home : Fin model.names.strains) : ℕ → Fin model.names.strains →
    List model.names.Claim → Bool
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
    {claims : ℕ → List model.names.Claim}
    {met : List model.names.Claim}
    (unwinds : model.unwindsFrom home n (s 0) met) {m : ℕ} (m_lt : m < n)
    (steps : ∀ j ≤ m, (s (j + 1), claims j) ∈ model.switchesOf (s j)) (back : s (m + 1) = home) :
    Claim.areApart (met ++ (List.range (m + 1)).flatMap claims) := by
  have grows {some : List model.names.Claim} (more)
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
    {claims : ℕ → List model.names.Claim}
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
all conditions of a model, among levels up to a size `R`. -/
theorem exists_gap (model : Model) (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ s s', ∀ change ∈ model.switchesOf s, ∀ change' ∈ model.switchesOf s',
      ∀ a ∈ change.2, ∀ b ∈ change'.2, a.isOpposed b →
        ∀ v w, AreLevels v → AreLevels w → (∀ i, |v i| ≤ R) → (∀ i, |w i| ≤ R) →
          a.Holds v → b.Holds w → ∃ i, δ ≤ |v i - w i| := by
  let all := (List.finRange model.names.strains).flatMap fun s =>
    (model.switchesOf s).flatMap (·.2)
  have least (list : List (model.names.Claim × model.names.Claim)) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ pair ∈ list, pair.1.isOpposed pair.2 →
        ∀ v w, AreLevels v → AreLevels w → (∀ i, |v i| ≤ R) → (∀ i, |w i| ≤ R) →
          pair.1.Holds v → pair.2.Holds w → ∃ i, δ ≤ |v i - w i| := by
    induction list with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons pair rest step =>
      obtain ⟨δ, δ_pos, apart⟩ := step
      by_cases opposed : pair.1.isOpposed pair.2
      · obtain ⟨ε, ε_pos, apart'⟩ := Claim.exists_apart opposed R
        refine ⟨min δ ε, lt_min δ_pos ε_pos, fun other mem holds v w levels levels' small small'
          first second => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · obtain ⟨i, le⟩ := apart' v w levels levels' small small' first second
          exact ⟨i, (min_le_right _ _).trans le⟩
        · obtain ⟨i, le⟩ := apart other mem holds v w levels levels' small small' first second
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

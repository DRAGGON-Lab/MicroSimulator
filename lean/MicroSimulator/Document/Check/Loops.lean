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

`Expression.claims` reads from a condition what it says of single quantities: that a signal around
the cell, or a species or a property of it, is at least or at most some number. Two claims are
*opposed* where one puts a quantity above a number and the other puts it below a lesser one.
`Model.unwinds` asks that every loop of conditions have two opposed claims along it. It follows all
ways through the strains that come back to where they began, and gives up on a way as soon as two of
its claims are opposed.

`exists_opposed` is what this gives: a cell that has gone through as many changes on conditions as
there are strains has met two opposed claims among them.
-/

@[expose] public section

namespace MicroSimulator

namespace Document

/-- **The names of the levels of a cell**: the signals around it, its species, and its
properties. -/
abbrev _root_.MicroSimulator.Vocabulary.Level (names : Vocabulary) : Type :=
  Fin names.signals ⊕ Fin names.species ⊕ Fin names.properties

/-- **A claim about a quantity**: it is at least a number, or at most that. -/
structure Claim (ι : Type*) where
  /-- the quantity -/
  of : ι
  /-- the claim puts the quantity above the number, and not below it -/
  above : Bool
  /-- the number -/
  value : ℚ

namespace Claim

variable {ι : Type*}

/-- **What a claim says** of the values of the quantities. -/
def Holds (claim : Claim ι) (v : ι → ℝ) : Prop :=
  if claim.above then (claim.value : ℝ) ≤ v claim.of else v claim.of ≤ claim.value

/-- **Two claims are opposed**: the first puts a quantity above a number, and the second puts it
below a lesser one. -/
def isOpposed [DecidableEq ι] (high low : Claim ι) : Bool :=
  high.of = low.of && high.above && !low.above && decide (low.value < high.value)

/-- **The claims of a list cannot hold together**, since two of them are opposed. -/
def areApart [DecidableEq ι] (claims : List (Claim ι)) : Bool :=
  claims.any fun high => claims.any fun low => high.isOpposed low

end Claim

end Document

namespace Expression

open Document

variable {κ ξ π : Type*}

/-- **The quantity that an expression is**, if it is a signal, a species, or a property. -/
def quantity : Expression κ ξ π → Option (κ ⊕ ξ ⊕ π)
  | signal k => some (.inl k)
  | species s => some (.inr (.inl s))
  | property p => some (.inr (.inr p))
  | _ => none

/-- What `a ≥ b` says of a quantity, where one side is a quantity and the other a number. -/
def claimsOfLe : Expression κ ξ π → Expression κ ξ π → List (Claim (κ ⊕ ξ ⊕ π))
  | a, constant value => (a.quantity.map fun v => ⟨v, true, value⟩).toList
  | constant value, b => (b.quantity.map fun v => ⟨v, false, value⟩).toList
  | _, _ => []

/-- **What a condition says of single quantities** where it holds. -/
def claims : Expression κ ξ π → List (Claim (κ ⊕ ξ ⊕ π))
  | binary .greater a b | binary .greaterEqual a b => claimsOfLe a b
  | binary .less a b | binary .lessEqual a b => claimsOfLe b a
  | binary .minimum a b | binary .multiply a b => a.claims ++ b.claims
  | _ => []

/-- **The quantities that claims are about**: the signals around a cell, and its species and
properties. -/
def _root_.MicroSimulator.Scope.levels (scope : Scope κ ξ π) : κ ⊕ ξ ⊕ π → ℝ :=
  Sum.elim scope.signal (Sum.elim scope.species scope.property)

variable {scope : Scope κ ξ π}

/-- The value of a quantity is its level. -/
theorem value_of_quantity {a : Expression κ ξ π} {v : κ ⊕ ξ ⊕ π} (is : a.quantity = some v) :
    a.value scope = scope.levels v := by
  cases a <;> simp only [quantity, Option.some.injEq, reduceCtorEq] at is <;> subst is <;> rfl

/-- What a comparison says holds where the comparison does. -/
theorem holds_of_mem_claimsOfLe {a b : Expression κ ξ π} (le : b.value scope ≤ a.value scope)
    {claim : Claim (κ ⊕ ξ ⊕ π)} (mem : claim ∈ claimsOfLe a b) : claim.Holds scope.levels := by
  unfold claimsOfLe at mem
  split at mem
  · simp only [Option.mem_toList, Option.map_eq_some_iff] at mem
    obtain ⟨v, is, rfl⟩ := mem
    rw [value_of_quantity is] at le
    exact le
  · simp only [Option.mem_toList, Option.map_eq_some_iff] at mem
    obtain ⟨v, is, rfl⟩ := mem
    rw [value_of_quantity is] at le
    exact le
  · simp at mem

/-- What has a verdict that is not negative holds. -/
private theorem of_verdict {p : Prop} [Decidable p] (due : 0 ≤ verdict (if p then 1 else 0)) :
    p := by
  by_contra fails
  simp only [verdict, ite_eq_right fails, ne_eq, not_true_eq_false, ite_false] at due
  norm_num at due

/-- **What a condition says holds where the condition is met.** -/
theorem holds_of_mem_claims {e : Expression κ ξ π} (due : 0 ≤ e.margin scope)
    {claim : Claim (κ ⊕ ξ ⊕ π)} (mem : claim ∈ e.claims) : claim.Holds scope.levels := by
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

/-- **Opposed claims are apart by some distance**, the same for all conditions of a model. -/
theorem exists_gap (model : Model) : ∃ δ : ℝ, 0 < δ ∧
    ∀ s s', ∀ change ∈ model.switchesOf s, ∀ change' ∈ model.switchesOf s',
      ∀ high ∈ change.2, ∀ low ∈ change'.2, high.isOpposed low →
        (low.value : ℝ) + δ ≤ high.value := by
  let all := (List.finRange model.names.strains).flatMap fun s =>
    (model.switchesOf s).flatMap (·.2)
  have least (list : List (Claim model.names.Level ×
      Claim model.names.Level)) : ∃ δ : ℝ, 0 < δ ∧
        ∀ pair ∈ list, pair.1.isOpposed pair.2 → (pair.2.value : ℝ) + δ ≤ pair.1.value := by
    induction list with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons pair rest step =>
      obtain ⟨δ, δ_pos, apart⟩ := step
      by_cases opposed : pair.1.isOpposed pair.2
      · have less : pair.2.value < pair.1.value := by
          simp only [Claim.isOpposed, Bool.and_eq_true, decide_eq_true_eq] at opposed
          exact opposed.2
        have less' : (pair.2.value : ℝ) < pair.1.value := Rat.cast_lt.mpr less
        refine ⟨min δ (pair.1.value - pair.2.value), lt_min δ_pos (sub_pos.mpr less'),
          fun other mem holds => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · linarith [min_le_right δ ((other.1.value : ℝ) - other.2.value)]
        · linarith [apart other mem holds, min_le_left δ ((pair.1.value : ℝ) - pair.2.value)]
      · refine ⟨δ, δ_pos, fun other mem holds => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        exacts [absurd holds opposed, apart other mem holds]
  obtain ⟨δ, δ_pos, apart⟩ := least (all.product all)
  refine ⟨δ, δ_pos, fun s s' change mem change' mem' high high_mem low low_mem opposed =>
    apart (high, low) (List.mem_product.mpr ⟨?_, ?_⟩) opposed⟩
  exacts [List.mem_flatMap.mpr ⟨s, List.mem_finRange s, List.mem_flatMap.mpr ⟨_, mem, high_mem⟩⟩,
    List.mem_flatMap.mpr ⟨s', List.mem_finRange s', List.mem_flatMap.mpr ⟨_, mem', low_mem⟩⟩]

end Model

end MicroSimulator

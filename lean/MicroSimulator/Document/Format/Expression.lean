module

public import MicroSimulator.Cells.Cell /- Reading -/
public import Mathlib.Analysis.SpecialFunctions.Log.Basic /- log -/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real /- rpow -/

/-!
# Expressions

A model states its rules as *expressions*: arithmetic over signals, species, properties, and what a
cell knows about itself. An expression has a value for each reading, and a rule is that value as a
function of the reading.

## Conditions

An expression is also a *condition*, which holds where its value is not zero. The value of a
condition such as `l > 4` jumps from zero to one and does not say how close a cell is to the
boundary. Its *margin* does,

  `margin (a > b) = a - b`,

and the event of a condition happens as the margin reaches zero. The operations that join conditions
join margins: the lesser of two values is the lesser margin, as is their product, and the greater of
two values is the greater margin. `value_ne_zero_of_margin_pos` and `value_eq_zero_of_margin_neg`
say that the margin has the sign of the condition, for every expression that is built from
comparisons in these ways, `IsCondition`. On the boundary itself, where the margin is zero, `<` and
`≤` differ and the margin does not tell them apart, so a model cannot either.

## What is steady

Some of what a cell knows changes only in an event: its strain, and its properties, which are often
whole counts. An expression that reads nothing else is *steady*. A comparison of steady things never
reaches its boundary between events. It holds or it does not, and its margin is one or minus one. A
cell that dies when it has `n < 1` copies of a plasmid must not die at `n = 1`, although `1 - n` is
zero there.

Equality has no margin that is positive where it holds, unless both sides are steady, so its margin
is one or minus one as well.
-/

@[expose] public section

namespace MicroSimulator

/-- **What a cell knows about itself.** -/
inductive Terminal where
  /-- the first coordinate of the center -/
  | x
  /-- the second coordinate of the center -/
  | y
  /-- the third coordinate of the center -/
  | z
  /-- the length of the cylinder -/
  | length
  /-- the radius -/
  | radius
  /-- the rate of growth with no load -/
  | growthRate
  /-- the number of the strain -/
  | strain
  /-- the biomass -/
  | volume
  /-- the area of the surface -/
  | surfaceArea
  /-- the rate at which the cell gains biomass -/
  | volumeChangeRate
  /-- the length at which the cell will divide -/
  | divisionLength
  /-- a coordinate of the place where the cell's lineage was first fixed -/
  | anchor (axis : Fin 3)
  deriving DecidableEq

/-- **Operations on one value.** -/
inductive UnaryOp where
  /-- `-a` -/
  | negate
  /-- `exp a` -/
  | exponential
  /-- `log a` -/
  | logarithm
  deriving DecidableEq

/-- **Operations on two values.** A comparison is one where it holds and zero elsewhere. -/
inductive BinaryOp where
  /-- `a + b` -/
  | add
  /-- `a - b` -/
  | subtract
  /-- `a b` -/
  | multiply
  /-- `a / b` -/
  | divide
  /-- `a ^ b` -/
  | power
  /-- the lesser of `a` and `b` -/
  | minimum
  /-- the greater of `a` and `b` -/
  | maximum
  /-- `a < b` -/
  | less
  /-- `a ≤ b` -/
  | lessEqual
  /-- `a > b` -/
  | greater
  /-- `a ≥ b` -/
  | greaterEqual
  /-- `a = b` -/
  | equal
  deriving DecidableEq

/-- **Expressions** over signals indexed by `κ`, species by `ξ`, and properties by `π`. -/
inductive Expression (κ ξ π : Type*) where
  /-- a number -/
  | constant (value : ℚ)
  /-- the level of a signal around the cell -/
  | signal (k : κ)
  /-- the level of a species in the cell -/
  | species (s : ξ)
  /-- the value of a property of the cell -/
  | property (p : π)
  /-- what the cell knows about itself -/
  | cell (terminal : Terminal)
  /-- an operation on one value -/
  | unary (op : UnaryOp) (a : Expression κ ξ π)
  /-- an operation on two values -/
  | binary (op : BinaryOp) (a b : Expression κ ξ π)
  /-- the first value where the condition is not zero, and the second elsewhere -/
  | select (condition a b : Expression κ ξ π)
  deriving DecidableEq

/-- **What an expression is evaluated on.** -/
structure Scope (κ ξ π : Type*) where
  /-- the level of each signal -/
  signal : κ → ℝ
  /-- the level of each species -/
  species : ξ → ℝ
  /-- the value of each property -/
  property : π → ℝ
  /-- what the cell knows about itself -/
  cell : Terminal → ℝ

/-- The value of an operation on one value. -/
noncomputable def UnaryOp.apply : UnaryOp → ℝ → ℝ
  | .negate, a => -a
  | .exponential, a => Real.exp a
  | .logarithm, a => Real.log a

open Classical in
/-- The value of an operation on two values. -/
noncomputable def BinaryOp.apply : BinaryOp → ℝ → ℝ → ℝ
  | .add, a, b => a + b
  | .subtract, a, b => a - b
  | .multiply, a, b => a * b
  | .divide, a, b => a / b
  | .power, a, b => a ^ b
  | .minimum, a, b => min a b
  | .maximum, a, b => max a b
  | .less, a, b => if a < b then 1 else 0
  | .lessEqual, a, b => if a ≤ b then 1 else 0
  | .greater, a, b => if b < a then 1 else 0
  | .greaterEqual, a, b => if b ≤ a then 1 else 0
  | .equal, a, b => if a = b then 1 else 0

namespace Expression

variable {κ ξ π : Type*}

open Classical in
/-- **The value of an expression.** -/
noncomputable def value (scope : Scope κ ξ π) : Expression κ ξ π → ℝ
  | constant value => (value : ℝ)
  | signal k => scope.signal k
  | species s => scope.species s
  | property p => scope.property p
  | cell terminal => scope.cell terminal
  | unary op a => op.apply (a.value scope)
  | binary op a b => op.apply (a.value scope) (b.value scope)
  | select condition a b => if condition.value scope ≠ 0 then a.value scope else b.value scope

/-- **Steady expressions** read a cell's strain and properties, which only events change. -/
def isSteady : Expression κ ξ π → Bool
  | constant _ | property _ | cell .strain => true
  | signal _ | species _ | cell _ => false
  | unary _ a => a.isSteady
  | binary _ a b => a.isSteady && b.isSteady
  | select condition a b => condition.isSteady && a.isSteady && b.isSteady

/-- **Expressions that may follow a signal**: they read one, or how fast the cell grows, which may
follow one in turn. -/
def followsSignals : Expression κ ξ π → Bool
  | signal _ | cell .growthRate => true
  | constant _ | species _ | property _ | cell _ => false
  | unary _ a => a.followsSignals
  | binary _ a b => a.followsSignals || b.followsSignals
  | select condition a b => condition.followsSignals || a.followsSignals || b.followsSignals

/-- An expression that follows no signal has one value, whatever the signals and the growth. -/
theorem value_eq_of_followsSignals {scope scope' : Scope κ ξ π} {e : Expression κ ξ π}
    (alone : e.followsSignals = false) (species : scope.species = scope'.species)
    (property : scope.property = scope'.property)
    (cell : ∀ terminal, terminal ≠ .growthRate → scope.cell terminal = scope'.cell terminal) :
    e.value scope = e.value scope' := by
  induction e with
  | constant => rfl
  | signal => simp [followsSignals] at alone
  | species s => exact congrFun species s
  | property p => exact congrFun property p
  | cell terminal =>
    refine cell terminal ?_
    rintro rfl
    simp [followsSignals] at alone
  | unary _ _ a => simp only [value, a alone]
  | binary _ _ _ a b =>
    simp only [followsSignals, Bool.or_eq_false_iff] at alone
    simp only [value, a alone.1, b alone.2]
  | select _ _ _ c a b =>
    simp only [followsSignals, Bool.or_eq_false_iff] at alone
    simp only [value, c alone.1.1, a alone.1.2, b alone.2]

open Classical in
/-- The margin of what holds or does not and has no boundary: one where the value `v` is not
zero, and minus one elsewhere. -/
noncomputable def verdict (v : ℝ) : ℝ :=
  if v ≠ 0 then 1 else -1

/-- **The margin of a condition**: how far its boundary is behind, negative before it. A comparison
of steady expressions, and an expression that compares nothing, has a verdict for its margin. -/
noncomputable def margin (scope : Scope κ ξ π) : Expression κ ξ π → ℝ
  | binary .less a b => if a.isSteady && b.isSteady then
      verdict ((binary .less a b).value scope) else b.value scope - a.value scope
  | binary .lessEqual a b => if a.isSteady && b.isSteady then
      verdict ((binary .lessEqual a b).value scope) else b.value scope - a.value scope
  | binary .greater a b => if a.isSteady && b.isSteady then
      verdict ((binary .greater a b).value scope) else a.value scope - b.value scope
  | binary .greaterEqual a b => if a.isSteady && b.isSteady then
      verdict ((binary .greaterEqual a b).value scope) else a.value scope - b.value scope
  | binary .minimum a b => min (a.margin scope) (b.margin scope)
  | binary .multiply a b => min (a.margin scope) (b.margin scope)
  | binary .maximum a b => max (a.margin scope) (b.margin scope)
  | select condition a b =>
    max (min (condition.margin scope) (a.margin scope))
      (min (-condition.margin scope) (b.margin scope))
  | other => verdict (other.value scope)

/-- **Conditions**: what is built from comparisons and the numbers zero and one. -/
inductive IsCondition : Expression κ ξ π → Prop
  /-- `a < b` -/
  | less (a b) : IsCondition (binary .less a b)
  /-- `a ≤ b` -/
  | lessEqual (a b) : IsCondition (binary .lessEqual a b)
  /-- `a > b` -/
  | greater (a b) : IsCondition (binary .greater a b)
  /-- `a ≥ b` -/
  | greaterEqual (a b) : IsCondition (binary .greaterEqual a b)
  /-- `a = b` -/
  | equal (a b) : IsCondition (binary .equal a b)
  /-- what never holds -/
  | zero : IsCondition (constant 0)
  /-- what always holds -/
  | one : IsCondition (constant 1)
  /-- both of two conditions -/
  | minimum {a b} : IsCondition a → IsCondition b → IsCondition (binary .minimum a b)
  /-- both of two conditions, as a product -/
  | multiply {a b} : IsCondition a → IsCondition b → IsCondition (binary .multiply a b)
  /-- either of two conditions -/
  | maximum {a b} : IsCondition a → IsCondition b → IsCondition (binary .maximum a b)
  /-- one condition where another holds, and a third elsewhere -/
  | select {c a b} : IsCondition c → IsCondition a → IsCondition b → IsCondition (select c a b)

variable {scope : Scope κ ξ π} {e : Expression κ ξ π}

/-- **A condition is zero or one.** -/
theorem IsCondition.value_eq (condition : IsCondition e) :
    e.value scope = 0 ∨ e.value scope = 1 := by
  induction condition with
  | less | lessEqual | greater | greaterEqual | equal =>
    simp only [value, BinaryOp.apply]
    split_ifs <;> simp
  | zero => exact .inl (by simp [value])
  | one => exact .inr (by simp [value])
  | minimum _ _ a b | multiply _ _ a b | maximum _ _ a b =>
    rcases a with a | a <;> rcases b with b | b <;> simp [value, BinaryOp.apply, a, b]
  | select _ _ _ c a b =>
    simp only [value]
    split_ifs
    · exact a
    · exact b

/-- A verdict on what is zero or one has the sign of it. -/
private theorem verdict_sign {v : ℝ} (either : v = 0 ∨ v = 1) :
    (0 < verdict v → v = 1) ∧ (verdict v < 0 → v = 0) := by
  rcases either with rfl | rfl <;> norm_num [verdict]

/-- **The margin has the sign of its condition.** -/
private theorem IsCondition.margin_sign (condition : IsCondition e) :
    (0 < e.margin scope → e.value scope = 1) ∧ (e.margin scope < 0 → e.value scope = 0) := by
  induction condition with
  | less a b | lessEqual a b | greater a b | greaterEqual a b =>
    simp only [margin]
    split_ifs
    · exact verdict_sign (IsCondition.value_eq (by constructor))
    · simp only [value, BinaryOp.apply]
      constructor <;> intro sign
      · rw [ite_eq_left (by linarith)]
      · rw [ite_eq_right (by linarith)]
  | equal => exact verdict_sign (IsCondition.value_eq (by constructor))
  | zero | one => exact verdict_sign (IsCondition.value_eq (by constructor))
  | @minimum a b _ _ iha ihb | @multiply a b _ _ iha ihb =>
    simp only [margin, value, BinaryOp.apply, lt_min_iff, min_lt_iff]
    refine ⟨fun sign => by simp [iha.1 sign.1, ihb.1 sign.2], fun sign => ?_⟩
    rename_i ca cb
    rcases sign with sign | sign
    · rcases cb.value_eq (scope := scope) with h | h <;> simp [iha.2 sign, h]
    · rcases ca.value_eq (scope := scope) with h | h <;> simp [ihb.2 sign, h]
  | @maximum a b ca cb iha ihb =>
    simp only [margin, value, BinaryOp.apply, lt_max_iff, max_lt_iff]
    refine ⟨fun sign => ?_, fun sign => by simp [iha.2 sign.1, ihb.2 sign.2]⟩
    rcases sign with sign | sign
    · rcases cb.value_eq (scope := scope) with h | h <;> simp [iha.1 sign, h]
    · rcases ca.value_eq (scope := scope) with h | h <;> simp [ihb.1 sign, h]
  | @select c a b cc ca cb ihc iha ihb =>
    simp only [margin, value, lt_max_iff, max_lt_iff, lt_min_iff, min_lt_iff]
    constructor
    · rintro (⟨sign, sign'⟩ | ⟨sign, sign'⟩)
      · rw [ite_eq_left (by simp [ihc.1 sign]), iha.1 sign']
      · rw [ite_eq_right (by simp [ihc.2 (by linarith)]), ihb.1 sign']
    · rintro ⟨first, second⟩
      rcases lt_trichotomy (c.margin scope) 0 with sign | sign | sign
      · rw [ite_eq_right (by simp [ihc.2 sign])]
        exact ihb.2 (second.resolve_left (by linarith))
      · split_ifs
        · exact iha.2 (first.resolve_left (by linarith))
        · exact ihb.2 (second.resolve_left (by linarith))
      · rw [ite_eq_left (by simp [ihc.1 sign])]
        exact iha.2 (first.resolve_left (by linarith))

/-- **Past its boundary, a condition holds.** -/
theorem value_ne_zero_of_margin_pos (condition : IsCondition e) (past : 0 < e.margin scope) :
    e.value scope ≠ 0 := by
  rw [condition.margin_sign.1 past]
  exact one_ne_zero

/-- **Before its boundary, a condition does not hold.** -/
theorem value_eq_zero_of_margin_neg (condition : IsCondition e) (before : e.margin scope < 0) :
    e.value scope = 0 :=
  condition.margin_sign.2 before

end Expression

end MicroSimulator

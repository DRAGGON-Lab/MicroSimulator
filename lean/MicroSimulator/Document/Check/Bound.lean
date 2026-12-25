module

public import MicroSimulator.Document.Format.Distribution /- Distribution, least, greatest -/
public import MicroSimulator.Document.Format.Expression /- Expression, isSteady -/
public import Mathlib.Algebra.Order.Ring.Rat /- order of the rationals -/
public import Mathlib.Algebra.Order.Ring.WithTop /- products with infinity -/
public import Mathlib.Data.Fintype.Pi /- equality of functions on a finite type -/
public import Mathlib.Data.Fintype.Sum /- finitely many quantities -/
public import Mathlib.Data.Rat.Floor /- ⌈a⌉₊ of a rational -/

/-!
# What an expression can reach

Whether a model has a solution depends on three things about each of its rules: whether it varies
continuously, whether it can be negative, and how fast it can grow. `Expression.bound` works them
out from the parts of the rule. It is an *analysis* that a computer carries out, and it errs on one
side. What it says of a rule is meant to be true, and it gives up on some rules that are harmless.

## The range

A `Bound` holds two numbers that the value stays between, where there are such numbers. They come
from interval arithmetic. The exponential and the logarithm of a rational are not rational, so
theirs are taken from `eᵃ ≤ 3^⌈a⌉` and `1 - 1/a ≤ log a ≤ a - 1`.

## The growth

A rate that can be arbitrarily large is harmful or not by what makes it large. A *monomial* gives
each quantity an exponent. A bound lists monomials for the positive part of a value and for the
negative part, and means that a multiple of the sum of the monomials bounds that part. So `k a b`
has the monomial `a b`, and the Hill function `a² / (K + a²)` has the monomial `1`. A part with no
monomials is zero.

A count of molecules can be arbitrarily large too, where reactions make it so. So a property is one
of the quantities, though it is a number that only events change. A rule may do more with what only
events change than with the rest. It may ask whether two genes are on, or divide by a count that is
nowhere zero without the analysis seeing that. What it then states has no bound that the analysis
knows of, but it has one for as long as the properties that it reads have: these take only finitely
many values below any number. A monomial with an infinite power of those properties says so.

The place of a cell is not so harmless. Cells push each other outward, and even where nothing
pushes, the daughters of a cell lie farther out than it did. Let growth rise with the place as
`exp x`. The cells at the edge then divide ever faster, each time a step farther out, and the edge
is infinitely far away in finite time. So a place grows with the colony.

To see that a Hill function is bounded, the analysis has to know that the divisor grows as fast as
what is divided. A bound of a value that is not negative therefore also lists monomials of its
*floor*, each of which has a multiple that stays below the value.

## Giving up

The analysis gives up, and the rule is refused, where a rule compares things that are not steady
outside a condition, divides by what can be zero, takes a logarithm of what can be zero, or takes a
power below one of what can be zero. Nothing is wrong with these where all that is read is steady,
since the value then changes only in events.
-/

@[expose] public section

namespace MicroSimulator

/-- **What a rate can grow with**, for signals indexed by `κ`, species by `ξ`, and
properties by `π`. -/
inductive Document.Quantity (κ ξ π : Type*) where
  /-- the level of a signal -/
  | signal (k : κ)
  /-- the level of a species -/
  | species (s : ξ)
  /-- the length of a cell -/
  | length
  /-- the biomass of the colony, and with it how many cells it has -/
  | biomass
  /-- how far the colony reaches -/
  | colony
  /-- the size of a property, which may count molecules -/
  | count (i : π)
  deriving DecidableEq, Fintype

/-- **Monomials**: an exponent for each quantity, which may be infinite. -/
abbrev Monomial (κ ξ π : Type*) := Document.Quantity κ ξ π → WithTop ℚ≥0

namespace Monomial

variable {κ ξ π : Type*} [DecidableEq κ] [DecidableEq ξ] [DecidableEq π]

/-- The monomial of one quantity. -/
def of (v : Document.Quantity κ ξ π) : Monomial κ ξ π :=
  fun w => if w = v then 1 else 0

/-- Everything that a monomial has, to an infinite power. -/
def unbounded (t : Monomial κ ξ π) : Monomial κ ξ π :=
  fun v => if t v = 0 then 0 else ⊤

/-- What a monomial has besides counts. -/
def uncounted (t : Monomial κ ξ π) : Monomial κ ξ π
  | .count _ => 0
  | v => t v

/-- A monomial to a power. -/
def pow (t : Monomial κ ξ π) (p : ℚ≥0) : Monomial κ ξ π :=
  fun v => t v * p

variable [Fintype κ] [Fintype ξ] [Fintype π]

/-- **What is left of a monomial over a floor.** A monomial of the floor that divides it is taken
from it, unless it has an infinite power of what the floor has. One that is a higher power of the
same single quantity leaves nothing to grow. -/
def over (t : Monomial κ ξ π) (floor : List (Monomial κ ξ π)) : Monomial κ ξ π :=
  if floor.any fun f => decide (∃ v, (∀ w, w ≠ v → f w = 0) ∧ ∀ w, t w ≤ f w) then 0 else
    match floor.find? fun f => decide (f ≠ 0 ∧ ∀ w, f w ≤ t w ∧ (f w = 0 ∨ t w ≠ ⊤)) with
    | some f => fun w => t w - f w
    | none => t

end Monomial

/-- **What is known of a value**: a range, and what each of its parts grows with. -/
structure Bound (κ ξ π : Type*) where
  /-- a number that the value is never below -/
  least : Option ℚ
  /-- a number that the value is never above -/
  greatest : Option ℚ
  /-- what bounds the positive part -/
  rise : List (Monomial κ ξ π)
  /-- what bounds the negative part -/
  fall : List (Monomial κ ξ π)
  /-- what the value is above, each times some positive number -/
  floor : List (Monomial κ ξ π) := []

namespace Bound

variable {κ ξ π : Type*}

/-- The value is not negative. -/
def isNonneg (x : Bound κ ξ π) : Bool :=
  x.least.any (0 ≤ ·)

/-- The value is above a positive number. -/
def isPositive (x : Bound κ ξ π) : Bool :=
  x.least.any (0 < ·)

/-- The most that the positive part can be. -/
def positivePart (x : Bound κ ξ π) : WithTop ℚ≥0 :=
  x.greatest.elim ⊤ fun a => (a.toNNRat : WithTop ℚ≥0)

/-- The most that the negative part can be. -/
def negativePart (x : Bound κ ξ π) : WithTop ℚ≥0 :=
  x.least.elim ⊤ fun a => ((-a).toNNRat : WithTop ℚ≥0)

/-- A number that may be infinite, as one that may be absent. -/
def finite (a : WithTop ℚ≥0) : Option ℚ :=
  WithTop.recTopCoe none (fun b => some (b : ℚ)) a

/-- **What a constant grows with**: a number that does not change. -/
def constant (a : ℚ) : Bound κ ξ π :=
  ⟨some a, some a, [0], [0], []⟩

/-- A value that only events change, of which no range is known. It has a bound where what the
monomial `t` hides has one. -/
def ofSteady (t : Monomial κ ξ π) : Bound κ ξ π :=
  ⟨none, none, [t], [t], []⟩

/-- A value between zero and one. -/
def share : Bound κ ξ π :=
  ⟨some 0, some 1, [0], [], []⟩

/-- **The bound of a value that a load may lessen**, where `pressed` says that there are loads: of
all that lies between zero and the value. It has no floor. -/
def under (pressed : Bool) (x : Bound κ ξ π) : Bound κ ξ π :=
  if pressed then ⟨x.least.map (min 0), x.greatest.map (max 0), x.rise, x.fall, []⟩ else x

/-- **The range tells what grows.** A part that is bounded grows with nothing, and one that is
absent is left out. Only a value that is not negative has a floor. -/
def tidy (x : Bound κ ξ π) : Bound κ ξ π where
  least := x.least
  greatest := x.greatest
  rise := x.greatest.elim x.rise fun a => if a ≤ 0 then [] else [0]
  fall := x.least.elim x.fall fun a => if 0 ≤ a then [] else [0]
  floor := if x.isPositive then 0 :: x.floor else if x.isNonneg then x.floor else []

/-- The bound of an opposite. -/
def neg (x : Bound κ ξ π) : Bound κ ξ π :=
  ⟨x.greatest.map (-·), x.least.map (-·), x.fall, x.rise, []⟩

variable [DecidableEq κ] [DecidableEq ξ] [DecidableEq π] [Fintype κ] [Fintype ξ] [Fintype π]

/-- A place, or a length at which a cell divides, which is as large as the colony at most. -/
def reach : Bound κ ξ π :=
  ⟨none, none, [.of .colony], [.of .colony], []⟩

/-- Each product of a monomial of one list with one of another. -/
def products (a b : List (Monomial κ ξ π)) : List (Monomial κ ξ π) :=
  (a.flatMap fun s => b.map fun t => s + t).dedup

/-- The bound of a sum. A negative term may use up the floor of the other unless the sum stays above
a positive number. -/
def add (x y : Bound κ ξ π) : Bound κ ξ π :=
  let least := x.least.bind fun a => y.least.map (a + ·)
  ⟨least, x.greatest.bind fun a => y.greatest.map (a + ·), x.rise ∪ y.rise, x.fall ∪ y.fall,
    if (x.isNonneg && y.isNonneg) || least.any (0 < ·) then x.floor ∪ y.floor else []⟩

/-- The bound of a product. -/
def mul (x y : Bound κ ξ π) : Bound κ ξ π :=
  ⟨match x.least, y.least with
    | some a, some b => if 0 ≤ a ∧ 0 ≤ b then some (a * b) else below
    | _, _ => below,
    finite (max (x.positivePart * y.positivePart) (x.negativePart * y.negativePart)),
    products x.rise y.rise ∪ products x.fall y.fall,
    products x.rise y.fall ∪ products x.fall y.rise,
    products x.floor y.floor⟩
where
  /-- the least of a product whose factors may be negative -/
  below : Option ℚ :=
    (finite (max (x.positivePart * y.negativePart) (x.negativePart * y.positivePart))).map (-·)

/-- The bound of a quotient by a value above a positive number. -/
def div (x y : Bound κ ξ π) : Option (Bound κ ξ π) :=
  match y.least with
  | none => none
  | some b => if b ≤ 0 then none else
      let quotient := x.mul ⟨some (y.greatest.elim 0 (·⁻¹)), some b⁻¹, [0], [], []⟩
      some { quotient with
        rise := (x.rise.map (·.over y.floor)).dedup
        fall := (x.fall.map (·.over y.floor)).dedup }

/-- The bound of the lesser of two values. -/
def min (x y : Bound κ ξ π) : Bound κ ξ π :=
  ⟨x.least.bind fun a => y.least.map (Min.min a),
    match x.greatest, y.greatest with
      | some a, some b => some (Min.min a b)
      | a, none => a
      | none, b => b,
    if x.greatest.isSome then x.rise else y.rise, x.fall ∪ y.fall, x.floor ∩ y.floor⟩

/-- The bound of the greater of two values. -/
def max (x y : Bound κ ξ π) : Bound κ ξ π :=
  { (x.neg.min y.neg).neg with floor := x.floor ∪ y.floor }

/-- The bound of one of two values. -/
def either (x y : Bound κ ξ π) : Bound κ ξ π :=
  ⟨x.least.bind fun a => y.least.map (Min.min a),
    x.greatest.bind fun a => y.greatest.map (Max.max a),
    x.rise ∪ y.rise, x.fall ∪ y.fall, x.floor ∩ y.floor⟩

/-- The bound of a value that is known not to be negative, whatever its bound says. -/
def atLeastZero (x : Bound κ ξ π) : Bound κ ξ π :=
  { x with least := some (x.least.elim 0 (Max.max 0)), fall := [] }

/-- The bound of an exponential. -/
def exp (x : Bound κ ξ π) : Bound κ ξ π :=
  ⟨some (x.least.elim 0 fun a => if 0 ≤ a then 1 else (3 ^ ⌈-a⌉₊)⁻¹),
    x.greatest.map fun a => 3 ^ ⌈a⌉₊, (0 :: x.rise.map (·.unbounded)).dedup, [], []⟩

/-- The bound of a logarithm of a value above a positive number. -/
def log (x : Bound κ ξ π) : Option (Bound κ ξ π) :=
  match x.least with
  | none => none
  | some a => if a ≤ 0 then none else some ⟨some (1 - a⁻¹), x.greatest.map (· - 1), x.rise, [0], []⟩

/-- **The bound of a power** with the exponent `p`. A whole power may be taken of anything, another
of what is not negative, and one below one only of what is above a positive number. -/
def pow (x : Bound κ ξ π) (p : ℚ) : Option (Bound κ ξ π) :=
  let whole := p.den = 1
  let raise := fun list : List (Monomial κ ξ π) => (list.map (·.pow p.toNNRat)).dedup
  if p = 0 then some (constant 1) else
  if p < 0 then
    if x.isPositive then
      some ⟨some (x.greatest.elim 0 fun a => Min.min 1 (a⁻¹ ^ ⌈-p⌉₊)),
        x.least.map fun a => Max.max 1 (a⁻¹ ^ ⌈-p⌉₊), [0], [], []⟩
    else none
  else if x.isNonneg then
    if p < 1 ∧ ¬ x.isPositive then none else
      some ⟨x.least.map fun a => Min.min (a ^ ⌊p⌋₊) (a ^ ⌈p⌉₊),
        x.greatest.map fun a => Max.max (a ^ ⌊p⌋₊) (a ^ ⌈p⌉₊), raise x.rise, [], raise x.floor⟩
  else if whole then
    if p.num % 2 = 0 then some ⟨some 0, none, raise (x.rise ∪ x.fall), [], []⟩
    else some ⟨none, none, raise x.rise, raise x.fall, []⟩
  else none

end Bound

/-- **What is known of all that a rule can read.** A rule may not read what has no bound. -/
structure Known (κ ξ π : Type*) where
  /-- each signal -/
  signal : κ → Bound κ ξ π
  /-- each species -/
  species : ξ → Bound κ ξ π
  /-- each property -/
  property : π → Bound κ ξ π
  /-- what the cell knows about itself -/
  cell : Terminal → Option (Bound κ ξ π)

namespace Expression

variable {κ ξ π : Type*} [DecidableEq κ] [DecidableEq ξ] [DecidableEq π]
  [Fintype κ] [Fintype ξ] [Fintype π]

/-- The number that an expression states, if it is one. -/
def number : Expression κ ξ π → Option ℚ
  | constant a => some a
  | unary .negate a => a.number.map (-·)
  | _ => none

/-- The expression reads a property. -/
def readsProperty (i : π) : Expression κ ξ π → Bool
  | property j => i = j
  | unary _ a => a.readsProperty i
  | binary _ a b => a.readsProperty i || b.readsProperty i
  | select condition a b => condition.readsProperty i || a.readsProperty i || b.readsProperty i
  | _ => false

/-- **The monomial that hides all properties that an expression reads**, for one that only events
change. -/
def hidden (e : Expression κ ξ π) : Option (Monomial κ ξ π) :=
  if e.isSteady then some fun
    | .count i => if e.readsProperty i then ⊤ else 0
    | _ => 0
  else none

/-- **One expression is the other with its sign changed**, as it is written. -/
def isOpposite (a b : Expression κ ξ π) : Bool :=
  b = unary .negate a || a = unary .negate b || match a, b with
    | binary .subtract x y, binary .subtract y' x' => x = x' && y = y'
    | _, _ => false

/-- **An operation gives nothing negative**, whatever the bounds of its values are: the greater of a
value and its opposite, which is its size, a power of what is not negative, and a quotient of two
such values. -/
def isNeverNegative (op : BinaryOp) (a b : Expression κ ξ π) (x y : Bound κ ξ π) : Bool :=
  match op with
  | .maximum => a.isOpposite b
  | .power => x.isNonneg
  | .divide => x.isNonneg && y.isNonneg
  | _ => false

/-- What is steady may do anything. -/
def _root_.MicroSimulator.Bound.orSteady (hidden : Option (Monomial κ ξ π))
    (x : Option (Bound κ ξ π)) : Option (Bound κ ξ π) :=
  x <|> hidden.map .ofSteady

/-- The bound of an operation on one value. -/
def _root_.MicroSimulator.UnaryOp.bound (hidden : Option (Monomial κ ξ π)) (x : Bound κ ξ π) :
    UnaryOp → Option (Bound κ ξ π)
  | .negate => some x.neg
  | .exponential => some x.exp
  | .logarithm => Bound.orSteady hidden x.log

/-- The bound of an operation on two values, the second of which may be the number `exponent`. -/
def _root_.MicroSimulator.BinaryOp.bound (hidden : Option (Monomial κ ξ π)) (exponent : Option ℚ)
    (x y : Bound κ ξ π) : BinaryOp → Option (Bound κ ξ π)
  | .add => some (x.add y)
  | .subtract => some (x.add y.neg)
  | .multiply => some (x.mul y)
  | .divide => Bound.orSteady hidden (x.div y)
  | .power => Bound.orSteady hidden (exponent.bind x.pow)
  | .minimum => some (x.min y)
  | .maximum => some (x.max y)
  | .less | .lessEqual | .greater | .greaterEqual | .equal =>
    if hidden.isSome then some .share else none

/-- **What an expression can reach**, or nothing where the analysis gives up. -/
def bound (known : Known κ ξ π) : Expression κ ξ π → Option (Bound κ ξ π)
  | constant a => some (Bound.constant a).tidy
  | signal k => some (known.signal k).tidy
  | species s => some (known.species s).tidy
  | property p => some (known.property p).tidy
  | cell terminal => (known.cell terminal).map Bound.tidy
  | unary op a => (a.bound known).bind fun x => (op.bound a.hidden x).map Bound.tidy
  | binary op a b => (a.bound known).bind fun x => (b.bound known).bind fun y =>
    (op.bound (binary op a b).hidden b.number x y).map fun z =>
      (if isNeverNegative op a b x y then z.atLeastZero else z).tidy
  | select condition a b => if condition.isSteady && (condition.bound known).isSome then
      (a.bound known).bind fun x => (b.bound known).map fun y => (x.either y).tidy
    else none

/-- **A condition is sound** where it is built from comparisons and the numbers zero and one, each
comparison is of things that vary continuously, and equality is asked only of what is steady. -/
def isSoundCondition (known : Known κ ξ π) : Expression κ ξ π → Bool
  | constant a => a = 0 ∨ a = 1
  | binary .equal a b => a.isSteady && b.isSteady
  | binary .less a b | binary .lessEqual a b | binary .greater a b | binary .greaterEqual a b =>
    (a.bound known).isSome && (b.bound known).isSome
  | binary .minimum a b | binary .multiply a b | binary .maximum a b =>
    a.isSoundCondition known && b.isSoundCondition known
  | select condition a b => condition.isSoundCondition known && a.isSoundCondition known &&
    b.isSoundCondition known
  | _ => false

/-- **A sound condition is a condition**, so its margin has its sign. -/
theorem isCondition_of_isSoundCondition {known : Known κ ξ π} {e : Expression κ ξ π}
    (sound : e.isSoundCondition known) : IsCondition e := by
  induction e with
  | constant a =>
    simp only [isSoundCondition, decide_eq_true_eq] at sound
    rcases sound with rfl | rfl
    · exact .zero
    · exact .one
  | binary op a b iha ihb =>
    cases op <;> simp only [isSoundCondition, Bool.and_eq_true, Bool.false_eq_true] at sound
    · exact .multiply (iha sound.1) (ihb sound.2)
    · exact .minimum (iha sound.1) (ihb sound.2)
    · exact .maximum (iha sound.1) (ihb sound.2)
    · exact .less a b
    · exact .lessEqual a b
    · exact .greater a b
    · exact .greaterEqual a b
    · exact .equal a b
  | select c a b ihc iha ihb =>
    simp only [isSoundCondition, Bool.and_eq_true] at sound
    exact .select (ihc sound.1.1) (iha sound.1.2) (ihb sound.2)
  | _ => simp [isSoundCondition] at sound

end Expression

end MicroSimulator

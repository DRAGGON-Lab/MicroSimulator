module

public import MicroSimulator.Grid.Faces /- Shape, Face -/
public import Mathlib.Algebra.Order.Ring.Rat /- |·| on ℚ -/
public import Mathlib.Data.Matrix.Mul /- Matrix.mulVec -/
public import Mathlib.Data.Rat.Sqrt /- Rat.sqrt -/

/-!
# Worked examples

A definition that takes any field is proved about over `ℝ` and evaluated over `ℚ`, so a *worked
example* is the theorem's own object at particular numbers: a grid, its inputs, and the exact
answer. The engine computes the same quantity in floating point and is tested against that answer.

Rounding makes a computed sum miss the exact one by an amount in proportion to the sizes of its
terms, however much they cancel. An example therefore carries beside each answer its *scale*, the
sum of those sizes. For a product `A x` in which `A` is a sum of parts it is

  `Σ_parts Σ_j |A_ij| |x_j|`.

For a quantity that is no such product the definition is evaluated in the arithmetic of `Rounded`
numbers. Each carries beside its exact value a bound on the error that rounding has given it so
far, in units of the rounding of one operation: the errors of the operands, carried through the
operation to first order, and one more rounding of the result.

Where the scale is zero there is nothing to round, and a computed answer has to be exact.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-- **A quantity on a grid**: a number, a value at each site, or a value on each face. -/
inductive Quantity (s : Shape) where
  /-- one number -/
  | number (a : ℚ)
  /-- a value at each site -/
  | sites (f : s.Sites → ℚ)
  /-- a value on each face -/
  | faces (f : s.Face → ℚ)
  /-- a list of numbers -/
  | list (a : List ℚ)

/-- **An exact answer**, with the scale of the rounding in a computed one. -/
structure Answer (s : Shape) where
  /-- the exact values -/
  exact : Quantity s
  /-- the sum of the sizes of the terms that make each value -/
  scale : Quantity s

/-- **A linear equation** for the velocity on the faces and the pressure at the sites. -/
structure Equation (s : Shape) where
  /-- the coefficients that are not zero, each with the face or the site it multiplies -/
  terms : List (ℚ × (s.Face ⊕ s.Sites))
  /-- the right side -/
  right : ℚ

/-- **A worked example.** -/
structure Example where
  /-- what the example is of -/
  name : String
  /-- the number of sites along each axis -/
  shape : Shape
  /-- the spacing of each axis -/
  h : Fin 3 → ℚ
  /-- each input, by name -/
  inputs : List (String × Quantity shape)
  /-- each answer, by name -/
  answers : List (String × Answer shape)
  /-- equations that the answer satisfies, where it is not given itself -/
  equations : List (Equation shape) := []

/-- **The scale of a product** `A x`, for a matrix `A` that is the sum of `parts`. -/
def productScale {m n : Type*} [Fintype n] (parts : List (Matrix m n ℚ)) (x : n → ℚ) (i : m) : ℚ :=
  (parts.map fun A => ∑ j, |A i j| * |x j|).sum

/-- **A number with a bound on its rounding error**, in units of the rounding of one operation. -/
structure Rounded where
  /-- the exact value -/
  value : ℚ
  /-- the bound on the error of a computed one -/
  error : ℚ := 0
deriving DecidableEq

namespace Rounded

/-- A result whose operands bring it the error `carried`, rounded once more. -/
def rounded (value carried : ℚ) : Rounded := ⟨value, carried + |value|⟩

instance : Coe ℚ Rounded := ⟨(⟨·, 0⟩)⟩
instance : Zero Rounded := ⟨⟨0, 0⟩⟩
instance : One Rounded := ⟨⟨1, 0⟩⟩
instance : NatCast Rounded := ⟨fun n => ⟨n, 0⟩⟩
instance : Neg Rounded := ⟨fun a => ⟨-a.value, a.error⟩⟩
instance : Add Rounded := ⟨fun a b => rounded (a.value + b.value) (a.error + b.error)⟩
instance : Sub Rounded := ⟨fun a b => rounded (a.value - b.value) (a.error + b.error)⟩
instance : Mul Rounded := ⟨fun a b =>
  rounded (a.value * b.value) (|a.value| * b.error + |b.value| * a.error)⟩
instance : Div Rounded := ⟨fun a b =>
  rounded (a.value / b.value) ((a.error + |a.value / b.value| * b.error) / |b.value|)⟩
instance : LT Rounded := ⟨fun a b => a.value < b.value⟩
instance : LE Rounded := ⟨fun a b => a.value ≤ b.value⟩
instance : DecidableLT Rounded := fun a b => inferInstanceAs (Decidable (a.value < b.value))
instance : DecidableLE Rounded := fun a b => inferInstanceAs (Decidable (a.value ≤ b.value))
instance : Max Rounded := ⟨fun a b =>
  ⟨max a.value b.value, max a.error b.error⟩⟩
instance : Min Rounded := ⟨fun a b =>
  ⟨min a.value b.value, max a.error b.error⟩⟩

/-- The square root of a number that is the square of a rational. -/
def sqrt (a : Rounded) : Rounded :=
  let root := Rat.sqrt a.value
  rounded root (if root = 0 then 0 else a.error / (2 * root))

end Rounded

/-- **An answer with nothing to round.** -/
def Answer.known {s : Shape} : Quantity s → Answer s
  | .number a => ⟨.number a, .number 0⟩
  | .sites f => ⟨.sites f, .sites 0⟩
  | .faces f => ⟨.faces f, .faces 0⟩
  | .list a => ⟨.list a, .list (a.map fun _ => 0)⟩

/-- **An answer of one number**, from a definition evaluated on rounded numbers. -/
def Answer.ofNumber {s : Shape} (a : Rounded) : Answer s := ⟨.number a.value, .number a.error⟩

/-- **An answer of a list of numbers**, from a definition evaluated on rounded numbers. -/
def Answer.ofList {s : Shape} (a : List Rounded) : Answer s :=
  ⟨.list (a.map (·.value)), .list (a.map (·.error))⟩

/-- **The answer at each site**, from a definition evaluated on rounded numbers. -/
def Answer.ofSites {s : Shape} (f : s.Sites → Rounded) : Answer s :=
  ⟨.sites fun t => (f t).value, .sites fun t => (f t).error⟩

/-- **The answer on each face**, from a definition evaluated on rounded numbers. -/
def Answer.ofFaces {s : Shape} (f : s.Face → Rounded) : Answer s :=
  ⟨.faces fun x => (f x).value, .faces fun x => (f x).error⟩

/-- **A field of truth values as numbers**, one where it holds. -/
def indicator {ι : Type*} (f : ι → Bool) (i : ι) : ℚ :=
  if f i then 1 else 0

end MicroSimulator

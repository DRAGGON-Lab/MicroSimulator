module

public import MicroSimulator.Contract.Flow.InertialStep
public import Oracle.Fixture
/-!
# The fixture of the inertial step

`inertial_step_length` on cases that take each of its branches: a fluid without density, whose
stated step and speed the function must not read; a stated step, kept and cut; the duration
halved to a limit it meets exactly, to a rounded limit, and over ten halvings; a fluid at rest,
whose whole duration is cut to the remainder; and a step that passes the remainder by less than
one part in `10⁵`, which is not cut.

The oracle refuses a case that fails the conditions `IsInertialStepInput` of
`Theory.Flow.InertialStep`, or the conditions the engine validates, or whose decisions are
within `2⁻⁴⁰` of their thresholds, where the engine's rounding could take the other branch.
-/

@[expose] public section

open Lean MicroSimulator MicroSimulator.Spec.Flow MicroSimulator.Contract

namespace Oracle

/-- Whether a rational is exact in binary64, for the magnitudes of the fixtures: a dyadic with
a numerator of at most 53 bits. -/
def exactBinary64 (q : ℚ) : Bool :=
  q.den == 2 ^ (Nat.log2 q.den) && q.num.natAbs < 2 ^ 53

/-- The margin of a decision: the least distance from its threshold, relative to the
threshold, at which the engine's rounding cannot change it. -/
def decisionMargin : ℚ := 1 / 2 ^ 40

/-- Whether `x` is clear of the threshold `t` by more than the margin. -/
def clearOf (x t : ℚ) : Bool := decide (decisionMargin * |t| < |x - t|)

/-- The steps the halving loop visits from the duration, while they exceed the limit, and the
step it ends on. -/
def halvings (limit : ℚ) : ℕ → ℚ → List ℚ
  | 0, step => [step]
  | fuel + 1, step => if limit < step then step :: halvings limit fuel (step * (1 / 2)) else [step]

/-- What a case of the inertial step fails, if anything. -/
def inertialStepViolations (b : InertialStepBuffers ℚ) : List String :=
  let limit := inertialStepLimit b.courant b.spacing b.speed b.duration
  let visited := halvings limit halvingFuel b.duration
  let last := visited.getLast?.getD b.duration
  let uncut := if 0 < b.stated then b.stated else last
  let threshold := b.remaining * (1 + 1 / 100000)
  let halving := 0 < b.density && b.stated ≤ 0
  [ if 0 < b.courant then none else some "the Courant number is not positive",
    if 0 < b.spacing then none else some "the spacing is not positive",
    if 0 < b.duration then none else some "the duration is not positive",
    if b.duration / 2 ^ halvingFuel ≤ limit then none
      else some "the halving does not reach the limit",
    if 0 ≤ b.density && 0 ≤ b.stated && 0 ≤ b.speed && 0 ≤ b.remaining then none
      else some "an input the engine validates is negative",
    if !halving || (visited.dropLast.all fun step => clearOf step limit) then none
      else some "a halving is within rounding of the limit",
    if !halving || clearOf last limit || (last == limit && exactBinary64 limit) then none
      else some "the step is within rounding of the limit",
    if !(0 < b.density) || clearOf uncut threshold then none
      else some "the step is within rounding of the cut" ].filterMap id

/-- A case of the inertial step, or what it fails. -/
def inertialStepCase (name : String) (b : InertialStepBuffers ℚ) : Except String Case := do
  let violations := inertialStepViolations b
  unless violations.isEmpty do
    throw s!"case '{name}' fails: {violations}"
  return {
    name := name
    shape := ⟨1, 1, 1⟩
    spacing := fun _ => 1
    inputs := [("density", rational b.density), ("time_step", rational b.stated),
      ("courant", rational b.courant), ("spacing", rational b.spacing),
      ("speed", rational b.speed), ("duration", rational b.duration),
      ("remaining", rational b.remaining)]
    outputs := [("step", inertialStepBuffer b, inertialStepBoundBuffer b)] }

/-- The cases of the inertial step: density, stated step, Courant number, spacing, speed,
duration, and remainder. -/
def inertialStepCases : List (String × InertialStepBuffers ℚ) := [
  ("without density", ⟨0, 1 / 4, 1 / 2, 1 / 4, 3, 1, 1 / 8⟩),
  ("a stated step", ⟨1, 1 / 8, 1 / 2, 1 / 4, 3, 1, 1⟩),
  ("a stated step cut to the remainder", ⟨1, 1 / 2, 1 / 2, 1 / 4, 3, 1, 1 / 4⟩),
  ("halved to a limit it meets", ⟨1, 0, 1 / 2, 1 / 4, 1, 1, 1⟩),
  ("halved to a rounded limit", ⟨3 / 2, 0, 1 / 2, 1, 3, 1, 1⟩),
  ("halved ten times", ⟨1, 0, 1 / 2, 1 / 64, 5 / 2, 3, 3⟩),
  ("at rest and cut to the remainder", ⟨1, 0, 1 / 2, 1 / 4, 0, 1, 3 / 8⟩),
  ("past the remainder by rounding", ⟨1, 0, 1 / 2, 1 / 4, 1, 1, 1 / 8 - 1 / 2 ^ 30⟩)]

/-- The fixture of the inertial step. -/
def inertialStepFixture : Fixture where
  path := "flow/inertial_step.json"
  contract := inertialStepContract
  cases := inertialStepCases.mapM fun (name, b) => inertialStepCase name b

end Oracle

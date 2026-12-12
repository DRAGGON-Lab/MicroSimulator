module

public import MicroSimulator.Grid.Examples /- channelWithPosts -/
public import Mathlib.Basic.Real.Basic /- ℝ -/
public import Mathlib.Tactic.FieldSimp /- field_simp -/
public import Mathlib.Tactic.Ring /- ring -/

/-!
# One step in time

A fluid with a density `ρ` and a viscosity `μ` is advanced in steps. Each takes every term of the
momentum balance at the new time except the divergence `c` of the flux of momentum, which the
velocity itself carries. The balance is divided by `μ`, so the density enters by the *rate*
`ρ / (μ Δt)` of a step of length `Δt` and the *ratio* `ρ / μ`.

The first step differences time backward over one step. A later step of the same length does so over
two, and extrapolates the momentum flux to the new time,

  `du/dt ≈ (3/2 uⁿ - 2 uⁿ⁻¹ + 1/2 uⁿ⁻²) / Δt`,   `cⁿ ≈ 2 cⁿ⁻¹ - cⁿ⁻²`.

The difference is exact on a velocity that is quadratic in time, and the extrapolation on a flux
that is linear, which is what makes the steps second order.

A step therefore solves the equations of a steady flow with two additions. The weight of the new
velocity in the difference, times the rate, is an *inertia* that resists it on every face as a drag
does. Everything older is what the step *inherits*, and it is known, so it goes to the right side.
The two `stepInertia_mul_sub_inherited` theorems show that inertia less inheritance is the
difference and the extrapolation. A fluid without density has neither, and its step is a steady
flow.
-/

@[expose] public section

namespace MicroSimulator

/-- **The backward difference over two steps**, `(3/2 uⁿ - 2 uⁿ⁻¹ + 1/2 uⁿ⁻²) / Δt`. -/
noncomputable def backwardDifference (Δt before last new : ℝ) : ℝ :=
  (3 / 2 * new - 2 * last + 1 / 2 * before) / Δt

/-- **The extrapolation to the new time**, `2 uⁿ⁻¹ - uⁿ⁻²`. -/
def extrapolation (before last : ℝ) : ℝ := 2 * last - before

section Definitions

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [One K] [OfNat K 2]

/-- **Whether a step may difference time over two steps**: there is a step before it, of the same
length to one part in ten thousand. -/
def isLaterStep [OfNat K 10000] [LE K] [DecidableLE K] (previous : Option K) (Δt : K) : Bool :=
  previous.any fun previous =>
    previous - Δt ≤ Δt / 10000 && Δt - previous ≤ Δt / 10000

/-- **The rate of a step**, `ρ / (μ Δt)`. -/
def stepRate (ρ μ Δt : K) : K := ρ / (μ * Δt)

/-- **The inertia of a step**: the weight `3/2` or `1` of the new velocity, times the rate. -/
def stepInertia [OfNat K 3] (later : Bool) (rate : K) : K :=
  if later then 3 / 2 * rate else rate

/-- **What a step inherits** on a face, from the velocities `last` and `before` and the divergence
of the momentum flux that each carried. -/
def inherited (later : Bool) (rate ratio last before carried carriedBefore : K) : K :=
  if later then rate * (2 * last - 1 / 2 * before) - ratio * (2 * carried - carriedBefore)
  else rate * last - ratio * carried

end Definitions

variable {Δt t a b c rate ratio new last before carried carriedBefore : ℝ}

/-- **The difference is exact on quadratics in time.** -/
theorem backwardDifference_quadratic (Δt_ne_zero : Δt ≠ 0) :
    backwardDifference Δt (a + b * (t - 2 * Δt) + c * (t - 2 * Δt) ^ 2)
      (a + b * (t - Δt) + c * (t - Δt) ^ 2) (a + b * t + c * t ^ 2) = b + 2 * c * t := by
  unfold backwardDifference
  field_simp
  ring

/-- **The extrapolation is exact on linear functions of time.** -/
theorem extrapolation_linear :
    extrapolation (a + b * (t - 2 * Δt)) (a + b * (t - Δt)) = a + b * t := by
  unfold extrapolation
  ring

/-- **A later step differences time over two steps and extrapolates the flux.** -/
theorem stepInertia_mul_sub_inherited_later (Δt_ne_zero : Δt ≠ 0) :
    stepInertia true rate * new - inherited true rate ratio last before carried carriedBefore =
      rate * (Δt * backwardDifference Δt before last new) +
        ratio * extrapolation carriedBefore carried := by
  simp only [stepInertia, inherited, backwardDifference, extrapolation, ↓reduceIte]
  field_simp
  ring

/-- **A first step differences time over one step**, with the flux of the velocity it starts from.
-/
theorem stepInertia_mul_sub_inherited_first :
    stepInertia false rate * new - inherited false rate ratio last before carried carriedBefore =
      rate * (new - last) + ratio * carried := by
  simp only [stepInertia, inherited, Bool.false_eq_true, ↓reduceIte]
  ring

/-- **A fluid without density has no inertia.** -/
theorem stepInertia_of_no_density (later : Bool) (μ : ℝ) :
    stepInertia later (stepRate 0 μ Δt) = 0 := by
  simp [stepInertia, stepRate]

/-- **A fluid without density inherits nothing.** -/
theorem inherited_of_no_density (later : Bool) (μ : ℝ) :
    inherited later (stepRate 0 μ Δt) (0 / μ) last before carried carriedBefore = 0 := by
  simp [inherited, stepRate]

namespace FluidGrid

/-- **What a step adds and inherits**, worked out on a grid. The step before it is zero where there
is none. -/
def twoStepOf (g : FluidGrid ℚ) (name : String) (ρ μ Δt previous : ℚ) : Example :=
  let last := g.velocity
  let before (x : g.shape.Face) : ℚ := scatter 37 x.1 x.2 / 8 - 2
  let carried (x : g.shape.Face) : ℚ := scatter 29 (x.1 + 4) x.2 / 4 - 3
  let carriedBefore (x : g.shape.Face) : ℚ := scatter 23 (x.1 + 8) x.2 / 4 - 3
  let later := isLaterStep (if previous = 0 then none else some previous) Δt
  let rate : Rounded := stepRate (ρ : Rounded) μ Δt
  { name := name, shape := g.shape, h := g.h
    inputs := [("density", .number ρ), ("viscosity", .number μ), ("step", .number Δt),
      ("has a step before", .number (if previous = 0 then 0 else 1)),
      ("step before", .number previous), ("last velocity", .faces last),
      ("velocity before", .faces before), ("last carried", .faces carried),
      ("carried before", .faces carriedBefore)]
    answers := [("differences over two", .known (.number (if later then 1 else 0))),
      ("inertia", .ofNumber (stepInertia later rate)),
      ("inherited", .ofFaces fun x => inherited later rate ((ρ : Rounded) / (μ : Rounded))
        (last x) (before x) (carried x) (carriedBefore x))] }

/-- **The worked examples of a step in time.** Two have a step before them whose length differs by a
little less and a little more than the part in ten thousand. -/
def twoStepExamples : List Example := [
  channelWithPosts.twoStepOf "a first step" (3 / 4) (5 / 8) (1 / 16) 0,
  channelWithPosts.twoStepOf "a step after one of its length" (3 / 4) (5 / 8) (1 / 16) (1 / 16),
  openCube.twoStepOf "a step after one hardly longer" (5 / 4) 3 (3 / 8) (3 / 8 + 1 / 32768),
  openCube.twoStepOf "a step after one a little longer" (5 / 4) 3 (3 / 8) (3 / 8 + 1 / 8192),
  openCube.twoStepOf "a step after one a little shorter" (5 / 4) 3 (3 / 8) (3 / 8 - 1 / 8192),
  oneSiteDeep.twoStepOf "a fluid without density" 0 (5 / 8) (1 / 16) 0]

end FluidGrid

end MicroSimulator

module

public import MicroSimulator.Flow.Kernels.Inertial.TwoStep.Contract
public import Oracle.Flow.Inertial.Step
public import Oracle.Flow.Cases
/-!
# The fixture of the time difference of an inertial step

`inertial_weight` and `inertial_inherited` on every flow case, under six settings of the step:
two steps of one length, with an exact rate and with a rounded one whose steps differ by less
than one part in `10⁴`; one step after a change of length, after steps that differ by just more
than one part in `10⁴`, and from a state with no step before; and a fluid without density. The
velocities and the momentum flux two steps back are given on every face in every setting, so a
step over one step is tested on values it must not read.

The oracle refuses a case that fails the conditions the engine validates, a positive viscosity,
a positive step, and a density that is not negative, or in which the difference of the two steps
is within `2⁻⁴⁰` of the tolerance `10⁻⁴ Δt`, relative to the tolerance, where the engine's
rounding could take the other branch.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine

namespace Oracle

/-- **A setting of the time difference**: its name, the density, the viscosity, the step,
whether a step comes before it, and that step's length. -/
structure TwoStepSetting where
  /-- the name of the setting -/
  name : String
  /-- the density -/
  density : ℚ
  /-- the viscosity -/
  viscosity : ℚ
  /-- the step -/
  step : ℚ
  /-- whether a step comes before -/
  hasPrevious : Bool
  /-- the length of the step before -/
  previousStep : ℚ

/-- The settings of the time difference. -/
def twoStepSettings : List TwoStepSetting := [
  ⟨"two steps", 1, 1 / 2, 1 / 8, true, 1 / 8⟩,
  ⟨"two steps with a rounded rate", 1, 3, 1 / 8, true, 1 / 8 + 1 / 2 ^ 17⟩,
  ⟨"one step after a change of length", 5 / 4, 1 / 2, 1 / 8, true, 1 / 4⟩,
  ⟨"one step past the tolerance", 1, 1 / 2, 1 / 8, true, 1 / 8 + 1 / 2 ^ 16⟩,
  ⟨"one step from a state", 1, 3 / 4, 1 / 4, false, 1 / 4⟩,
  ⟨"without density", 0, 1 / 2, 1 / 8, true, 1 / 8⟩]

namespace FlowCase

variable (flowCase : FlowCase)

/-- The buffers of the time difference for the case and a setting. -/
def twoStepBuffers (setting : TwoStepSetting) : TwoStepBuffers ℚ where
  density := setting.density
  viscosity := setting.viscosity
  step := setting.step
  hasPrevious := setting.hasPrevious
  previousStep := setting.previousStep
  moving := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 0 (flowCase.grid.shape.faceIndex component i)
  before := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 1 (flowCase.grid.shape.faceIndex component i)
  carried := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 2 (flowCase.grid.shape.faceIndex component i)
  previousCarried := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 3 (flowCase.grid.shape.faceIndex component i)

/-- What a setting fails, if anything. -/
def twoStepViolations (setting : TwoStepSetting) : List String :=
  let gap := |setting.previousStep - setting.step|
  [ if 0 < setting.viscosity then none else some "the viscosity is not positive",
    if 0 < setting.step then none else some "the step is not positive",
    if 0 ≤ setting.density then none else some "the density is negative",
    if !(0 < setting.density && setting.hasPrevious) ||
        clearOf gap (1 / 10000 * setting.step) then none
      else some "the steps' difference is within rounding of the tolerance" ].filterMap id

/-- The case of the time difference for a setting, or what it fails. -/
def twoStepCase (setting : TwoStepSetting) : Except String Case := do
  let name := s!"{flowCase.name}, {setting.name}"
  let violations := twoStepViolations setting
  unless violations.isEmpty do
    throw s!"case '{name}' fails: {violations}"
  let buffers := flowCase.twoStepBuffers setting
  let inertia := twoStepInertiaBuffer buffers
  return {
    name := name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    inputs := [("density", rational buffers.density),
      ("viscosity", rational buffers.viscosity), ("step", rational buffers.step),
      ("has_previous", flag buffers.hasPrevious),
      ("previous_step", rational buffers.previousStep),
      ("moving", rationals buffers.moving), ("before", rationals buffers.before),
      ("carried", rationals buffers.carried),
      ("previous_carried", rationals buffers.previousCarried)]
    outputs := [
      ("second_order", #[if buffers.secondOrder then 1 else 0], #[0]),
      ("inertia", inertia, inertia.map (|·|)),
      ("inherited", twoStepInheritedBuffer buffers flowCase.grid.shape,
        twoStepInheritedBoundBuffer buffers flowCase.grid.shape)] }

end FlowCase

/-- The fixture of the time difference. -/
def twoStepFixture : Fixture where
  path := "flow/inertial_two_step.json"
  contract := twoStepContract
  cases := (flowCases.flatMap fun flowCase => twoStepSettings.map (flowCase, ·)).mapM
    fun (flowCase, setting) => flowCase.twoStepCase setting

end Oracle

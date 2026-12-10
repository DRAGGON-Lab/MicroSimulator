module

public import MicroSimulator.Contract.Flow.PortSchedule
public import Oracle.Fixture
/-!
# The fixture of a port's schedule

`port_schedule` on four schedules, each evaluated at a list of times: a ramp of a pressure port,
a held schedule of a speed port, a port with no schedule, and a ramp of one listed time. The
times queried fall before the first listed time, on listed times, between them, and after the
last, and include times that binary32 cannot hold. Each port states the value it does not read,
the speed of a pressure port or the pressure of a speed port, so the case tests that it is not
read. The oracle refuses a schedule whose times are not strictly increasing or whose lists differ
in length, which the engine refuses too.

The function reads no grid; each case has the grid of one site.
-/

@[expose] public section

open Lean MicroSimulator MicroSimulator.Spec.Flow MicroSimulator.Contract

namespace Oracle

/-- A case of a port's schedule: its name and its buffers. -/
structure ScheduleCase where
  /-- the name of the case -/
  name : String
  /-- the buffers -/
  buffers : PortScheduleBuffers ℚ

/-- A scalar flag as JSON, `1` where it holds. -/
def scheduleFlag (held : Bool) : Json := Json.num (if held then 1 else 0)

/-- Whether a list of times is strictly increasing. -/
def strictlyIncreasing (times : Array ℚ) : Bool :=
  (List.range (times.size - 1)).all fun i => decide (times[i]! < times[i + 1]!)

/-- The case of a port's schedule, or the reason the engine refuses its schedule. -/
def ScheduleCase.fixtureCase (scheduleCase : ScheduleCase) : Except String Case := do
  let buffers := scheduleCase.buffers
  unless buffers.times.size == buffers.values.size do
    throw s!"case '{scheduleCase.name}' lists {buffers.times.size} times and \
      {buffers.values.size} values"
  unless strictlyIncreasing buffers.times do
    throw s!"case '{scheduleCase.name}' lists times that do not increase"
  return {
    name := scheduleCase.name
    shape := ⟨1, 1, 1⟩
    spacing := fun _ => 1
    inputs := [("speed", rational buffers.speed), ("has_speed", scheduleFlag buffers.hasSpeed),
      ("pressure", rational buffers.pressure), ("times", rationals buffers.times),
      ("values", rationals buffers.values), ("ramp", scheduleFlag buffers.ramp),
      ("time", rationals buffers.queries)]
    outputs := [("value", portScheduleBuffer buffers, portScheduleBoundBuffer buffers)] }

/-- The cases of a port's schedule. -/
def scheduleCases : List ScheduleCase := [
  { name := "ramp of a pressure port"
    buffers := {
      speed := 3, hasSpeed := false, pressure := 5 / 4
      times := #[1 / 4, 1, 5 / 2, 4], values := #[3 / 2, -1 / 2, 7 / 4, 0], ramp := true
      queries := #[-1, 0, 1 / 4, 3 / 8, 1 / 2, 1, 1 + 1 / 2 ^ 40, 3 / 2, 5 / 2, 3, 15 / 4,
        4 - 1 / 2 ^ 36, 4, 9] } },
  { name := "held schedule of a speed port"
    buffers := {
      speed := 5 / 8, hasSpeed := true, pressure := 9
      times := #[-2, 1 / 2, 3], values := #[1, -3 / 4, 2], ramp := false
      queries := #[-3, -2 - 1 / 2 ^ 30, -2, -1, 1 / 2 - 1 / 2 ^ 30, 1 / 2, 2, 3, 7] } },
  { name := "no schedule"
    buffers := {
      speed := -3 / 2, hasSpeed := true, pressure := 2
      times := #[], values := #[], ramp := true
      queries := #[-1, 0, 5] } },
  { name := "ramp of one listed time"
    buffers := {
      speed := 7, hasSpeed := false, pressure := 1 / 2
      times := #[2], values := #[3 / 4], ramp := true
      queries := #[1, 2, 3] } }]

/-- The fixture of a port's schedule. -/
def portScheduleFixture : Fixture where
  path := "flow/port_schedule.json"
  contract := portScheduleContract
  cases := scheduleCases.mapM ScheduleCase.fixtureCase

end Oracle

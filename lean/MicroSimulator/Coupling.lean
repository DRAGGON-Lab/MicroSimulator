module

public import MicroSimulator.Coupling.Exchange.MixtureVelocity
public import MicroSimulator.Coupling.Exchange.Basic
public import MicroSimulator.Coupling.Exchange.Uptake
public import MicroSimulator.Coupling.Exchange.Convergence
public import MicroSimulator.Coupling.Exchange.SideVelocity
public import MicroSimulator.Coupling.Exchange.Deposition
public import MicroSimulator.Coupling.Exchange.FlowReading
public import MicroSimulator.Coupling.Exchange.Lag
public import MicroSimulator.Coupling.Exchange.LaggedFlow
public import MicroSimulator.Coupling.Exchange.ShallowLag
public import MicroSimulator.Coupling.Exchange.EitherFlow
public import MicroSimulator.Coupling.Exchange.KeptSolve
public import MicroSimulator.Coupling.Exchange.TestedSolve
public import MicroSimulator.Coupling.Exchange.SolvedTest
public import MicroSimulator.Coupling.Exchange.TestedVelocity
public import MicroSimulator.Coupling.Exchange.MadeBy
public import MicroSimulator.Coupling.Exchange.Spread
public import MicroSimulator.Coupling.Exchange.SpreadMeans
public import MicroSimulator.Coupling.Exchange.SiteWeights
public import MicroSimulator.Coupling.Exchange.Interpolation
public import MicroSimulator.Coupling.Exchange.VolumeFraction
public import MicroSimulator.Coupling.Exchange.CrowdAround
public import MicroSimulator.Coupling.Exchange.ShallowForce
public import MicroSimulator.Coupling.Exchange.PressureRise
public import MicroSimulator.Coupling.Exchange.MomentumExchange
public import MicroSimulator.Coupling.Model.State
public import MicroSimulator.Coupling.Model.CoupledModel
public import MicroSimulator.Coupling.Model.SeenSignals
public import MicroSimulator.Coupling.Model.Solution
public import MicroSimulator.Coupling.Model.NearState
public import MicroSimulator.Coupling.Model.RandomState
public import MicroSimulator.Coupling.Model.Restart
public import MicroSimulator.Coupling.Model.Classical
public import MicroSimulator.Coupling.History.History
public import MicroSimulator.Coupling.History.Lines
public import MicroSimulator.Coupling.History.Waits
public import MicroSimulator.Coupling.History.OneHistory
public import MicroSimulator.Coupling.History.Ruled
public import MicroSimulator.Coupling.History.Change
public import MicroSimulator.Coupling.History.Division
public import MicroSimulator.Coupling.Corners.Burst
public import MicroSimulator.Coupling.Corners.Companion
public import MicroSimulator.Coupling.Corners.CourseMean
public import MicroSimulator.Coupling.Corners.CoursePassing
public import MicroSimulator.Coupling.Corners.CourseStep
public import MicroSimulator.Coupling.Corners.DrawnIn
public import MicroSimulator.Coupling.Corners.FaceDefect
public import MicroSimulator.Coupling.Corners.FineCourse
public import MicroSimulator.Coupling.Corners.LatticeSides
public import MicroSimulator.Coupling.Corners.Stairs
public import MicroSimulator.Coupling.Corners.Mismatch
public import MicroSimulator.Coupling.Corners.Passing
public import MicroSimulator.Coupling.Corners.SignalError
public import MicroSimulator.Coupling.Corners.Driven
public import MicroSimulator.Coupling.Corners.SmoothCourse
public import MicroSimulator.Coupling.Corners.SmoothFlux
public import MicroSimulator.Coupling.Corners.StepError
public import MicroSimulator.Coupling.Corners.Tight
public import MicroSimulator.Coupling.Colony.MovingColony
public import MicroSimulator.Coupling.Colony.MovingCourse
public import MicroSimulator.Coupling.Colony.Convergence
public import MicroSimulator.Coupling.Colony.SettledFlow
public import MicroSimulator.Coupling.Colony.SolvedFlow
public import MicroSimulator.Coupling.Colony.StirredFlow
public import MicroSimulator.Coupling.Colony.Hearing
public import MicroSimulator.Coupling.Colony.HeardRun
public import MicroSimulator.Coupling.Colony.HeardConvergence
public import MicroSimulator.Coupling.Colony.AboveLevels
public import MicroSimulator.Coupling.Colony.BelowBound
public import MicroSimulator.Coupling.Colony.AnsweringLevels
public import MicroSimulator.Coupling.Colony.AnsweringFlow
public import MicroSimulator.Coupling.Colony.NearColony
public import MicroSimulator.Coupling.Colony.NearCourse
public import MicroSimulator.Coupling.Colony.NearAnswer
public import MicroSimulator.Coupling.Colony.JoinedCourse
public import MicroSimulator.Coupling.Colony.SharedBound

/-!
# Coupling

What the calculations pass to each other. `State` is what a colony and its signals are at an
instant, `CoupledModel` the laws a model puts together, `Solution` a motion that obeys them until an
event, and `History` such motions joined by events, of which `Change` and `Division` hold four.
`Waits` proves that a cell has only finitely many random events within a finite time, and `Lines`
that only finitely many lines of descent have events in quick succession. `OneHistory` proves that a
model with one motion between events and boundedly many events has one history, and `Ruled` that two
models have the same histories if they differ only where none goes. `MovingColony` is a colony whose
cells move and share signals, and `MovingCourse` proves that it has one course, along which, by
`AboveLevels`, a signal above the levels of the ports grows by no more than what the cells release.
`AnsweringLevels` lets what stands outside the ports, and how fast a signal diffuses, follow the
cells. `AnsweringFlow` proves that a colony has one course also where the flow depends on its cells.
`NearColony` and `NearCourse` prove that the course depends continuously on its start and on the
colony in a given flow, `NearAnswer` that it does so in a flow that depends on its cells, and
`SharedBound` that near colonies share a bound on uptake. `Restart` proves that a solution goes on
from each of its states, `NearState` says when two states are near, and `RandomState` when a state
that chance decides has a distribution. `Classical` is the model for smooth fields.
`Exchange.Convergence` proves that the scheme approaches signals that cells release and take up, and
`Colony.Convergence` that the cells and the signals of a run approach those of the model together
between events. `Exchange.SideVelocity` proves that the velocities the flow solver finds are near
those of the flow at the sites, and `Colony.SolvedFlow` that a colony, its signals, and its flow
converge together. `Exchange.FlowReading` proves that what the cells of a run read of a flow around
corners approaches what those of the model read, and `Exchange.SiteWeights` that the weights by
which they do are near those of the model. `Exchange.Lag` bounds the work of what the cells do by a
velocity of the solve before, and `Exchange.LaggedFlow` proves that a solve forgets a share of that
error. `Exchange.ShallowLag` proves the same of the shallow solver, and `Exchange.EitherFlow` states
the two as one. `Exchange.KeptSolve` bounds a solve that has the drag of other cells, and
`Exchange.TestedSolve` shows that a tolerance on each solve of a flow keeps all of its errors small.
`Exchange.SolvedTest` proves that on every grid some velocities pass that test, and
`Exchange.TestedVelocity` that on one grid all that do have a bound. By these, `Colony.StirredFlow`
proves that a colony converges together with a flow that it stirs around corners, and
`Colony.SettledFlow` how soon the solves of such a run find what enters through each port.
`Exchange.MadeBy` proves that what cells make of a signal and take up of it changes little in its
amount with what decides it, and `Exchange.Spread` compares by amount what a grid holds with a
field, whose means come back near it, `Exchange.SpreadMeans`. `Corners.Tight` proves that a field
with a weak gradient is one of a signal's differences in a device whose fluid can be drawn off the
walls, `Corners.DrawnIn`, and `Corners.SmoothFlux` that smooth fluxes come near every flux that
balances there. By these, `Corners.SmoothCourse` finds a smooth course as near as desired to a
signal at corners. `Corners.FaceDefect` bounds by how much the scheme misses such a course at the
sides of the sites, `Corners.LatticeSides` finds what lies behind those sides, `Corners.Stairs` lays
a fine grid over any device whose fluid is in a box, and `Corners.CourseStep` the errors of one of
its steps against the course. One grid is fine for the course at all times, `Corners.FineCourse`.
`Corners.Passing` compares what crosses the ports of a reservoir on a grid with what does so in the
model, and `Corners.CoursePassing` does this for the course. The mean over a step of what drives the
course, `Corners.CourseMean`, leaves a part of the balance that is small only in the sum over all
steps, `Corners.Mismatch`. By these, `Corners.StepError` bounds the error of a step and
`Corners.SignalError` that of a run. `Corners.Driven` finds in the weak equation of a signal the
field that drives it. A run has a companion that is fed exactly what the signal is,
`Corners.Companion`. The rest is the exchange of momentum and solute between cells and grid, the
force of the cells on the flow, and, in `CrowdAround`, how crowded each cell is. `Colony.Hearing` is
a colony that stirs a flow, with the signals that it makes and hears, and `Colony.HeardRun` bounds
what a step of a run adds to their errors. `Colony.HeardConvergence` proves that the colony, its
flow, and its signals converge together around corners, also where the levels at the ports are wrong
in a few steps, by `Corners.Burst`.
-/

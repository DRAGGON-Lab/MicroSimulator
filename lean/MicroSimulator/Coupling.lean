module

public import MicroSimulator.Coupling.MixtureVelocity
public import MicroSimulator.Coupling.State
public import MicroSimulator.Coupling.CoupledModel
public import MicroSimulator.Coupling.Solution
public import MicroSimulator.Coupling.History
public import MicroSimulator.Coupling.Waits
public import MicroSimulator.Coupling.OneHistory
public import MicroSimulator.Coupling.Change
public import MicroSimulator.Coupling.Division
public import MicroSimulator.Coupling.MovingColony
public import MicroSimulator.Coupling.MovingCourse
public import MicroSimulator.Coupling.AboveLevels
public import MicroSimulator.Coupling.NearColony
public import MicroSimulator.Coupling.NearCourse
public import MicroSimulator.Coupling.NearState
public import MicroSimulator.Coupling.RandomState
public import MicroSimulator.Coupling.Restart
public import MicroSimulator.Coupling.SharedBound
public import MicroSimulator.Coupling.Classical
public import MicroSimulator.Coupling.Exchange
public import MicroSimulator.Coupling.Uptake
public import MicroSimulator.Coupling.Deposition
public import MicroSimulator.Coupling.Interpolation
public import MicroSimulator.Coupling.VolumeFraction
public import MicroSimulator.Coupling.ShallowForce
public import MicroSimulator.Coupling.PressureRise
public import MicroSimulator.Coupling.MomentumExchange

/-!
# Coupling

What the calculations pass to each other. `State` is what a colony and its signals are at an
instant, `CoupledModel` the laws a model puts together, `Solution` a motion that obeys them until an
event, and `History` such motions joined by events, of which `Change` and `Division` hold four.
`Waits` proves that a cell has only finitely many random events within a finite time.
`OneHistory` proves that a model with one motion between events and boundedly many events has one
history. `MovingColony` is a colony whose cells move and share signals, and
`MovingCourse` proves that it has one course, along which, by `AboveLevels`, a signal above the
levels of the ports grows by no more than what the cells release. `NearColony` and `NearCourse`
prove that the course depends continuously on its start and on the colony, and `SharedBound` that
near colonies share a bound on uptake. `Restart` proves that a solution goes on from each of its
states, `NearState` says when two states are near, and `RandomState` when a state that chance
decides has a distribution. `Classical` is the model for smooth fields. The rest is the exchange of
momentum and solute between cells and grid, and the force of the cells on the flow.
-/

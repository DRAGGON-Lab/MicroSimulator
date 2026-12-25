module

public import MicroSimulator.Flow.Drag
public import MicroSimulator.Flow.Law
public import MicroSimulator.Flow.Stokes.ChannelFields
public import MicroSimulator.Flow.Stokes.Equation
public import MicroSimulator.Flow.Stokes.PipePoiseuille
public import MicroSimulator.Flow.Resolved.DiscretePoiseuille
public import MicroSimulator.Flow.Resolved.Divergence
public import MicroSimulator.Flow.Resolved.Forcing
public import MicroSimulator.Flow.Resolved.Momentum
public import MicroSimulator.Flow.Resolved.PressureOperator
public import MicroSimulator.Flow.Resolved.SolveError
public import MicroSimulator.Flow.Resolved.StaggeredGrid
public import MicroSimulator.Flow.Resolved.System
public import MicroSimulator.Flow.Resolved.WallShear
public import MicroSimulator.Flow.Resolved.Walls
public import MicroSimulator.Flow.Resolved.WeightedContinuity
public import MicroSimulator.Flow.Shallow.AmongBodies
public import MicroSimulator.Flow.Shallow.BrinkmanChannel
public import MicroSimulator.Flow.Shallow.BrinkmanClosure
public import MicroSimulator.Flow.Shallow.Crowded
public import MicroSimulator.Flow.Shallow.Drawn
public import MicroSimulator.Flow.Shallow.Driven
public import MicroSimulator.Flow.Shallow.Equation
public import MicroSimulator.Flow.Shallow.FaceFlux
public import MicroSimulator.Flow.Shallow.Lubrication
public import MicroSimulator.Flow.Shallow.Passage
public import MicroSimulator.Flow.Shallow.PlanePoiseuille
public import MicroSimulator.Flow.Shallow.Resistance
public import MicroSimulator.Flow.Shallow.Steady
public import MicroSimulator.Flow.Shallow.Straight
public import MicroSimulator.Flow.Shallow.System
public import MicroSimulator.Flow.Ports.Combination
public import MicroSimulator.Flow.Ports.Schedule
public import MicroSimulator.Flow.Ports.Superposition
public import MicroSimulator.Flow.Drift.Jeffery
public import MicroSimulator.Flow.Drift.Rates
public import MicroSimulator.Flow.Drift.Sampling

/-!
# Flow

The flow of fluid through a device. `Stokes` states the equations of slow flow and its exact
solutions in channels, and `Resolved` the same balance on a grid of faces and sites. `Shallow` is
the flow of a thin gap, averaged over its height. Its `Resistance` is what the floor and the ceiling
hold back at each place, by the height there, and the flow that a force drives against it. `Steady`
proves that there is one such flow for the pressures at the ports, whatever walls stand in the gap
and however its height steps. `Passage` proves that fluid gets from one port to another where boxes
of fluid lead there, and `Driven` that any ports may then state their speeds while the others hold
pressures. `Drawn` says what the ports draw from the reservoirs behind them. `Crowded` proves that
fluid which cells hold back has one flow, and `AmongBodies` states the law of that flow by what each
cell does to the fluid. `Ports` holds the pressures and fluxes at the ends of a device, and `Drift`
how a cell is carried and turned. `Drag` is the force of the fluid on a cell.
-/

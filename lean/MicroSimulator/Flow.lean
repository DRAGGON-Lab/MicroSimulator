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
public import MicroSimulator.Flow.Shallow.BrinkmanChannel
public import MicroSimulator.Flow.Shallow.BrinkmanClosure
public import MicroSimulator.Flow.Shallow.Crowded
public import MicroSimulator.Flow.Shallow.Equation
public import MicroSimulator.Flow.Shallow.FaceFlux
public import MicroSimulator.Flow.Shallow.Layers
public import MicroSimulator.Flow.Shallow.Lubrication
public import MicroSimulator.Flow.Shallow.Passage
public import MicroSimulator.Flow.Shallow.PlanePoiseuille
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
the flow of a thin gap, averaged over its height, and its `Steady` proves that a gap of one height
has one such flow for the pressures at its ports, whatever walls stand in it. Its `Passage` proves
that fluid gets through where boxes of fluid lead from one end to the other, and `Crowded` that
fluid which cells hold back has one flow. `Ports` holds the
pressures and fluxes at the ends of a device, and `Drift` how a cell is carried and turned. `Drag`
is the force of the fluid on a cell.
-/

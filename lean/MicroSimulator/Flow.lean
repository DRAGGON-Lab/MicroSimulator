module

public import MicroSimulator.Flow.Resolved.Convection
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
public import MicroSimulator.Flow.Shallow.Equation
public import MicroSimulator.Flow.Shallow.FaceFlux
public import MicroSimulator.Flow.Shallow.Layers
public import MicroSimulator.Flow.Shallow.Lubrication
public import MicroSimulator.Flow.Shallow.PlanePoiseuille
public import MicroSimulator.Flow.Shallow.System

/-!
# Flow

The flow of fluid through a device. `Resolved` is the balance of viscosity, drag, and pressure on a
grid of faces and sites. `Shallow` is the flow of a thin gap, averaged over its height.
-/

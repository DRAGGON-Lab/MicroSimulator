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

/-!
# Flow

The flow of fluid through a device. `Resolved` is the balance of viscosity, drag, and pressure on a
grid of faces and sites.
-/

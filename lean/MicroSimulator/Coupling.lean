module

public import MicroSimulator.Coupling.MixtureVelocity
public import MicroSimulator.Coupling.CoupledModel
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

What the calculations pass to each other: the coupled model, the exchange of momentum and solute
between cells and grid, and the force of the cells on the flow.
-/

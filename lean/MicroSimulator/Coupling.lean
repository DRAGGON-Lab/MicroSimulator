module

public import MicroSimulator.Coupling.Model.MixtureVelocity
public import MicroSimulator.Coupling.Model.CoupledModel
public import MicroSimulator.Coupling.Scheme.Exchange
public import MicroSimulator.Coupling.Scheme.Uptake
public import MicroSimulator.Coupling.Scheme.Deposition
public import MicroSimulator.Coupling.Scheme.Interpolation
public import MicroSimulator.Coupling.Scheme.VolumeFraction
public import MicroSimulator.Coupling.Scheme.ShallowForce
public import MicroSimulator.Coupling.Scheme.PressureRise
public import MicroSimulator.Coupling.Scheme.MomentumExchange

/-!
# Coupling

What the calculations pass to each other: the coupled model, the exchange of momentum and solute
between cells and grid, and the force of the cells on the flow.
-/

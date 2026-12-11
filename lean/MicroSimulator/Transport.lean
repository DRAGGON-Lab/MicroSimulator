module

public import MicroSimulator.Transport.Model.Equation
public import MicroSimulator.Transport.Scheme.FaceFlux
public import MicroSimulator.Transport.Scheme.Lattice
public import MicroSimulator.Transport.Scheme.TimeStep
public import MicroSimulator.Transport.Scheme.Jacobi
public import MicroSimulator.Transport.Scheme.Limited
public import MicroSimulator.Transport.Scheme.Reservoir
public import MicroSimulator.Transport.Scheme.Occupancy

/-!
# Transport

The transport of solutes: the advection-diffusion-reaction equation, and the scheme on the grid that
conserves and keeps concentrations from going negative.
-/

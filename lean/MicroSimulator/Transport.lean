module

public import MicroSimulator.Transport.Equation
public import MicroSimulator.Transport.Limiter
public import MicroSimulator.Transport.FaceFlux
public import MicroSimulator.Transport.Crowding
public import MicroSimulator.Transport.Lattice
public import MicroSimulator.Transport.TimeStep
public import MicroSimulator.Transport.Jacobi
public import MicroSimulator.Transport.Limited
public import MicroSimulator.Transport.LatticeStep
public import MicroSimulator.Transport.Reservoir
public import MicroSimulator.Transport.HeatKernel

/-!
# Transport

The transport of solutes: the advection-diffusion-reaction equation, how fast a solute diffuses
among cells, and the scheme on the grid that conserves and keeps concentrations from going negative.
`HeatKernel` is diffusion between two walls, which conserves and does so too.
-/

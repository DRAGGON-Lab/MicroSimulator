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
public import MicroSimulator.Transport.BoxModes
public import MicroSimulator.Transport.BoxBasis
public import MicroSimulator.Transport.Spreading
public import MicroSimulator.Transport.BoxGradient
public import MicroSimulator.Transport.Reacting
public import MicroSimulator.Transport.Signal
public import MicroSimulator.Transport.Amounts
public import MicroSimulator.Transport.Diffusing
public import MicroSimulator.Transport.Uptake
public import MicroSimulator.Transport.Positive
public import MicroSimulator.Transport.Cutoff
public import MicroSimulator.Transport.Nearby

/-!
# Transport

The transport of solutes: the advection-diffusion-reaction equation, how fast a solute diffuses
among cells, and the scheme on the grid that conserves and keeps concentrations from going negative.
`HeatKernel` is diffusion between two walls. `BoxModes` and `BoxBasis` write a field in a box as a
sum of modes that diffusion does not mix, and `Spreading` proves that diffusion in a box conserves
the amount of a solute and makes no concentration negative. `BoxGradient` says which fields have a
gradient. `Reacting` proves that what spreads and reacts has one course from each start.
`Signal` proves that the weak equation of a signal is such a law, and `Amounts` measures signals by
their amount, which is what cells read. `Diffusing` collects what a device must have for signals to
diffuse in it. `Uptake` proves that what cells take up varies smoothly even where a signal runs out,
`Positive` holds the facts about fields that are not negative, `Cutoff` proves that a bound on
solutions makes them last, and `Nearby` that near starts and near rates give near solutions.
-/

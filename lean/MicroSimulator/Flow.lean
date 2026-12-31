module

public import MicroSimulator.Flow.Drag
public import MicroSimulator.Flow.Drift.Jeffery
public import MicroSimulator.Flow.Drift.Rates
public import MicroSimulator.Flow.Drift.Sampling
public import MicroSimulator.Flow.Law
public import MicroSimulator.Flow.Ports.Combination
public import MicroSimulator.Flow.Ports.Pressures
public import MicroSimulator.Flow.Ports.Schedule
public import MicroSimulator.Flow.Ports.Solvable
public import MicroSimulator.Flow.Ports.Superposition
public import MicroSimulator.Flow.Resolved.Combined
public import MicroSimulator.Flow.Resolved.Convergence
public import MicroSimulator.Flow.Resolved.Corners
public import MicroSimulator.Flow.Resolved.DiscretePoiseuille
public import MicroSimulator.Flow.Resolved.Divergence
public import MicroSimulator.Flow.Resolved.Extend
public import MicroSimulator.Flow.Resolved.FaceMean
public import MicroSimulator.Flow.Resolved.Fills
public import MicroSimulator.Flow.Resolved.Forcing
public import MicroSimulator.Flow.Resolved.Inflow
public import MicroSimulator.Flow.Resolved.Momentum
public import MicroSimulator.Flow.Resolved.Poincare
public import MicroSimulator.Flow.Resolved.PressureOperator
public import MicroSimulator.Flow.Resolved.SiteMean
public import MicroSimulator.Flow.Resolved.SolveError
public import MicroSimulator.Flow.Resolved.StaggeredGrid
public import MicroSimulator.Flow.Resolved.Stress
public import MicroSimulator.Flow.Resolved.System
public import MicroSimulator.Flow.Resolved.Tiles
public import MicroSimulator.Flow.Resolved.WallShear
public import MicroSimulator.Flow.Resolved.Walls
public import MicroSimulator.Flow.Resolved.WeakConvergence
public import MicroSimulator.Flow.Resolved.WeightedContinuity
public import MicroSimulator.Flow.Shallow.BrinkmanChannel
public import MicroSimulator.Flow.Shallow.BrinkmanClosure
public import MicroSimulator.Flow.Shallow.Convergence
public import MicroSimulator.Flow.Shallow.Equation
public import MicroSimulator.Flow.Shallow.FaceFlux
public import MicroSimulator.Flow.Shallow.Forces
public import MicroSimulator.Flow.Shallow.Lubrication
public import MicroSimulator.Flow.Shallow.PlanePoiseuille
public import MicroSimulator.Flow.Shallow.Pressure
public import MicroSimulator.Flow.Shallow.System
public import MicroSimulator.Flow.Shallow.WeakFlow
public import MicroSimulator.Flow.Steady.AmongBodies
public import MicroSimulator.Flow.Steady.Balance
public import MicroSimulator.Flow.Steady.Crowded
public import MicroSimulator.Flow.Steady.Drawn
public import MicroSimulator.Flow.Steady.Driven
public import MicroSimulator.Flow.Steady.InFluid
public import MicroSimulator.Flow.Steady.Resistance
public import MicroSimulator.Flow.Steady.Slab
public import MicroSimulator.Flow.Steady.Straight
public import MicroSimulator.Flow.Stokes.Blend
public import MicroSimulator.Flow.Stokes.Blocks
public import MicroSimulator.Flow.Stokes.Carriers
public import MicroSimulator.Flow.Stokes.ChannelFields
public import MicroSimulator.Flow.Stokes.Displaced
public import MicroSimulator.Flow.Stokes.Equation
public import MicroSimulator.Flow.Stokes.Mirror
public import MicroSimulator.Flow.Stokes.PipePoiseuille
public import MicroSimulator.Flow.Stokes.Sheltered
public import MicroSimulator.Flow.Stokes.Directions
public import MicroSimulator.Flow.Stokes.Sides
public import MicroSimulator.Flow.Stokes.Smear
public import MicroSimulator.Flow.Stokes.Smoothed
public import MicroSimulator.Flow.Stokes.Snug
public import MicroSimulator.Flow.Stokes.Squeeze
public import MicroSimulator.Flow.Stokes.Carried
public import MicroSimulator.Flow.Stokes.Inside
public import MicroSimulator.Flow.Stokes.Frame
public import MicroSimulator.Flow.Stokes.Plates
public import MicroSimulator.Flow.Stokes.Pushed
public import MicroSimulator.Flow.Stokes.Tube
public import MicroSimulator.Flow.Stokes.Viscous
public import MicroSimulator.Flow.Stokes.WeakFlow

/-!
# Flow

The flow of fluid through a device. `Stokes` states the equations of slow flow and its exact
solutions in channels, and `Resolved` the same balance on a grid of faces and sites. `Shallow` is
the flow of a thin gap, averaged over its height. `Resolved.Convergence` proves that the velocities
on the grid approach a smooth flow as the grid is refined. It rests on Poincaré's inequality on the
grid, `Poincare`, and on the means of a flow over the faces, which have no divergence, `FaceMean`.
Where two walls meet at an edge that points into the fluid the flow is not smooth, and
`Resolved.Corners` compares the solver with smooth fields near the flow instead, `Stokes.Smoothed`.
Its error is a stress between the faces, `Stress`, whose squares add up to integrals over the
device, `Tiles`. The means of a rough field over the sites have squares that add up to no more than
its own, `SiteMean`. `Stokes.Snug` proves that such fields come near every weak flow,
`Stokes.WeakFlow`, if one property of the device holds, and `Resolved.WeakConvergence` concludes
that the solver converges to it. Where a port states a speed, the smooth fields are blended so that
they bring in the same, `Stokes.Blend` and `Stokes.Carriers`, and `Resolved.Inflow` proves that
their means over the faces do too. What a combination of solves loses is bounded by what each does,
`Resolved.Combined`, and `Ports.Pressures` proves that the pressures by which ports carry what they
state have one bound on every fine grid. `Ports.Solvable` proves that the equations of a solve have
an answer on every grid. A device has the property if its walls can be drawn off the
fluid, `Stokes.Squeeze`: a motion is continued through the ports, `Mirror`, read at places that are
moved a little, `Displaced`, and smoothed, `Smear`. The walls can be drawn off if at each of their
places some direction leads out of the fluid, `Stokes.Directions` and `Stokes.Sides`. That is so
wherever each wall is entered from one side at most along every axis, and `Stokes.Blocks` reduces
that, for a region made of boxes, to its corners.
A device also has it if a motion of the device can be carried,
`Stokes.Carried`, into one inside it that has it, `Stokes.Inside`. So a port may be narrower than
its wall: it has a frame, `Stokes.Frame`, a plate around the frame leaves a device in which the port
is a whole end of the fluid, `Stokes.Plates`, and two nudges carry the motions there,
`Stokes.Pushed`.

`Shallow.Convergence` proves the same of the shallow solver. The velocities on the faces are
extended linearly over the sites, `Resolved.Extend`, of any device that the grid fills,
`Resolved.Fills`. The weak law of the shallow flow, `Shallow.WeakFlow`, gives it a pressure,
`Shallow.Pressure`, whose slope is compared with the error of the solver itself. So the depth may
jump, and the solver may lose some volume. One rate serves for all times of a run, since what is
left of the forces follows the time, `Shallow.Forces`.

`Steady` proves that ports drive one steady flow through any device. `Resistance` is what holds the
fluid back, with the motions that it admits, and `Balance` the flow that a force drives against it.
There are two. In a shallow flow the floor and the ceiling resist at each place by the height there.
In one that is resolved over the height the fluid clings to every wall and viscosity resists its
shear: `Stokes.Viscous`, which rests on Poincaré's inequality, `Stokes.Sheltered`. `Stokes.Tube`
builds a smooth flow in a tube along a way through the fluid. So a port can carry the speed that it
states wherever there is such a way, and `Driven` lets any ports state theirs while the others hold
pressures. `Drawn` says what the ports draw from the reservoirs behind them, and `InFluid` cuts a
flow to the fluid. `Crowded` proves that fluid which cells hold back has one flow, and `AmongBodies`
states the law of that flow by what each cell does to the fluid.

`Ports` holds the pressures and fluxes at the ends of a device, and `Drift` how a cell is carried
and turned. `Drag` is the force of the fluid on a cell.
-/

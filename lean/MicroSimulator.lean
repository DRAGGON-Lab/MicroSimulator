module

public import MicroSimulator.Notation
public import MicroSimulator.Core.Layout
public import MicroSimulator.Model.Calculus
public import MicroSimulator.Model.Cells.Rod
public import MicroSimulator.Model.Cells.Division
public import MicroSimulator.Model.Growth.Monod
public import MicroSimulator.Model.Growth.LoadResponse
public import MicroSimulator.Model.Growth.YieldingLength
public import MicroSimulator.Model.Growth.Species
public import MicroSimulator.Model.Contact.Complementarity
public import MicroSimulator.Model.Contact.Examples.TwoWalls
public import MicroSimulator.Model.Contact.Links
public import MicroSimulator.Model.Flow.Device
public import MicroSimulator.Model.Flow.Box
public import MicroSimulator.Model.Flow.Glue
public import MicroSimulator.Model.Flow.StokesBrinkman
public import MicroSimulator.Model.Flow.Shallow
public import MicroSimulator.Model.Flow.Examples.PlanePoiseuille
public import MicroSimulator.Model.Flow.Examples.PipePoiseuille
public import MicroSimulator.Model.Flow.Examples.BrinkmanChannel
public import MicroSimulator.Model.Flow.Examples.BrinkmanClosure
public import MicroSimulator.Model.Flow.Lubrication
public import MicroSimulator.Model.Flow.Examples.ChannelFields
public import MicroSimulator.Model.Flow.Inertial
public import MicroSimulator.Model.Flow.MixtureVelocity
public import MicroSimulator.Model.Flow.Jeffery
public import MicroSimulator.Model.Flow.Drag
public import MicroSimulator.Model.Transport
public import MicroSimulator.Model.Coupling
public import MicroSimulator.Scheme.Contact.ProjectedStep
public import MicroSimulator.Scheme.Contact.ClosestPoints
public import MicroSimulator.Scheme.Contact.SurfaceDistance
public import MicroSimulator.Scheme.Contact.ParallelContacts
public import MicroSimulator.Scheme.Contact.ContactNormal
public import MicroSimulator.Scheme.Contact.Rows
public import MicroSimulator.Scheme.Contact.ContainerFaces
public import MicroSimulator.Scheme.Contact.AssembledProblem
public import MicroSimulator.Scheme.Contact.Drag
public import MicroSimulator.Scheme.Contact.SpheroidDrag
public import MicroSimulator.Scheme.Contact.SpheroidSeries
public import MicroSimulator.Scheme.Contact.DragOrdering
public import MicroSimulator.Scheme.Contact.ResistedMotion
public import MicroSimulator.Scheme.Contact.GrowthUnderLoad
public import MicroSimulator.Scheme.Contact.LinkBreaking
public import MicroSimulator.Scheme.Transport.FaceFlux
public import MicroSimulator.Scheme.Transport.TimeStep
public import MicroSimulator.Scheme.Transport.Jacobi
public import MicroSimulator.Scheme.Transport.Limited
public import MicroSimulator.Scheme.Transport.VanLeer
public import MicroSimulator.Scheme.Transport.Reservoir
public import MicroSimulator.Scheme.Exchange
public import MicroSimulator.Scheme.Uptake
public import MicroSimulator.Scheme.Deposition
public import MicroSimulator.Scheme.GrowthStep
public import MicroSimulator.Scheme.Interpolation
public import MicroSimulator.Scheme.Drift
public import MicroSimulator.Scheme.Scan
public import MicroSimulator.Scheme.Occupancy
public import MicroSimulator.Scheme.Solve.Descent
public import MicroSimulator.Scheme.Solve.ProjectedDescent
public import MicroSimulator.Scheme.Solve.PreconditionedGradients
public import MicroSimulator.Scheme.Flow.WallWeight
public import MicroSimulator.Scheme.Flow.StaggeredGrid
public import MicroSimulator.Scheme.Flow.Solvability
public import MicroSimulator.Scheme.Flow.WeightedContinuity
public import MicroSimulator.Scheme.Flow.DivergenceGradient
public import MicroSimulator.Scheme.Flow.Ports
public import MicroSimulator.Scheme.Flow.Stepping
public import MicroSimulator.Scheme.Flow.PressureGrid
public import MicroSimulator.Scheme.Flow.DiscretePoiseuille
public import MicroSimulator.Scheme.Flow.Stencil
public import MicroSimulator.Scheme.Lattice
public import MicroSimulator.Scheme.Flow.MomentumKernel
public import MicroSimulator.Spec.Arithmetic
public import MicroSimulator.Spec.Flow.Grid
public import MicroSimulator.Spec.Flow.Momentum
public import MicroSimulator.Theory.Flow.Momentum
public import MicroSimulator.Contract.Kernel
public import MicroSimulator.Contract.Binary
public import MicroSimulator.Contract.Buffer
public import MicroSimulator.Contract.Flow.Momentum
public import MicroSimulator.Spec.Flow.Gradient
public import MicroSimulator.Theory.Flow.Gradient
public import MicroSimulator.Contract.Flow.Gradient
public import MicroSimulator.Spec.Flow.Divergence
public import MicroSimulator.Theory.Flow.Divergence
public import MicroSimulator.Contract.Flow.Divergence
public import MicroSimulator.Spec.Flow.BlockOperator
public import MicroSimulator.Theory.Flow.BlockOperator
public import MicroSimulator.Contract.Flow.BlockOperator
public import MicroSimulator.Scheme.Flow.MomentumFlux
public import MicroSimulator.Spec.Flow.Convection
public import MicroSimulator.Theory.Flow.Convection
public import MicroSimulator.Contract.Flow.Convection
public import MicroSimulator.Spec.Flow.WallShear
public import MicroSimulator.Theory.Flow.WallShear
public import MicroSimulator.Contract.Flow.WallShear
public import MicroSimulator.Scheme.Flow.SteppingStability
public import MicroSimulator.Scheme.Flow.InertialAdvance
public import MicroSimulator.Scheme.Flow.PortSchedule
public import MicroSimulator.Scheme.VolumeFraction
public import MicroSimulator.Scheme.Flow.ShallowForce
public import MicroSimulator.Scheme.Flow.PressureRise
public import MicroSimulator.Scheme.MomentumExchange
public import MicroSimulator.Spec.Flow.InertialStep
public import MicroSimulator.Theory.Flow.InertialStep
public import MicroSimulator.Contract.Flow.InertialStep
public import MicroSimulator.Spec.Flow.TwoStep
public import MicroSimulator.Theory.Flow.TwoStep
public import MicroSimulator.Contract.Flow.TwoStep
public import MicroSimulator.Spec.Flow.PortSchedule
public import MicroSimulator.Theory.Flow.PortSchedule
public import MicroSimulator.Contract.Flow.PortSchedule
public import MicroSimulator.Spec.Flow.Ports
public import MicroSimulator.Theory.Flow.Ports
public import MicroSimulator.Contract.Flow.Ports
public import MicroSimulator.Spec.Flow.DepthOperator
public import MicroSimulator.Theory.Flow.DepthOperator
public import MicroSimulator.Contract.Flow.DepthOperator
public import MicroSimulator.Spec.Flow.DepthVelocity
public import MicroSimulator.Theory.Flow.DepthVelocity
public import MicroSimulator.Contract.Flow.DepthVelocity
public import MicroSimulator.Spec.Flow.DepthScatter
public import MicroSimulator.Theory.Flow.DepthScatter
public import MicroSimulator.Contract.Flow.DepthScatter
public import MicroSimulator.Spec.Drift.Rates
public import MicroSimulator.Theory.Drift.Rates
public import MicroSimulator.Contract.Drift.Rates

/-!
# MicroSimulator

The mathematics of the engine, imported in reading order: the notation, then rods and their
division, growth and its response to load, the contact problem that joins the two, the device and
the flow through it, the motion of a rod in that flow, the transport of solutes, and the coupled
model. The modules under `Model` state what is modeled. The modules under `Scheme` state what a
kernel computes. The modules under `Core` state the layout of the engine's buffers, those under
`Spec` specify a kernel as a definition that can be evaluated, those under `Theory` prove that a
specification has the properties the `Scheme` modules prove, and those under `Contract` bind a
specification to the kernels of the three backends.
-/

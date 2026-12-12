module

public import MicroSimulator.Flow.Model.StokesBrinkman
public import MicroSimulator.Flow.Model.Shallow
public import MicroSimulator.Flow.Model.Examples.PlanePoiseuille
public import MicroSimulator.Flow.Model.Examples.PipePoiseuille
public import MicroSimulator.Flow.Model.Examples.BrinkmanChannel
public import MicroSimulator.Flow.Model.Examples.BrinkmanClosure
public import MicroSimulator.Flow.Model.Lubrication
public import MicroSimulator.Flow.Model.Examples.ChannelFields
public import MicroSimulator.Flow.Model.Inertial
public import MicroSimulator.Flow.Model.Jeffery
public import MicroSimulator.Flow.Model.Drag
public import MicroSimulator.Flow.Scheme.Drift
public import MicroSimulator.Flow.Scheme.Resolved.WallWeight
public import MicroSimulator.Flow.Scheme.Resolved.StaggeredGrid
public import MicroSimulator.Flow.Scheme.Resolved.Solvability
public import MicroSimulator.Flow.Scheme.Resolved.WeightedContinuity
public import MicroSimulator.Flow.Scheme.Resolved.DivergenceGradient
public import MicroSimulator.Flow.Scheme.Ports.Ports
public import MicroSimulator.Flow.Scheme.PressureGrid
public import MicroSimulator.Flow.Scheme.Depth.Lattice
public import MicroSimulator.Flow.Scheme.Depth.FaceFlux
public import MicroSimulator.Flow.Scheme.Resolved.DiscretePoiseuille
public import MicroSimulator.Flow.Scheme.Resolved.Stencil
public import MicroSimulator.Flow.Scheme.Resolved.MomentumKernel
public import MicroSimulator.Flow.Kernels.Resolved.Momentum.Spec
public import MicroSimulator.Flow.Kernels.Resolved.Momentum.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.Momentum.Contract
public import MicroSimulator.Flow.Kernels.Resolved.Gradient.Spec
public import MicroSimulator.Flow.Kernels.Resolved.Gradient.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.Gradient.Contract
public import MicroSimulator.Flow.Kernels.Resolved.Divergence.Spec
public import MicroSimulator.Flow.Kernels.Resolved.Divergence.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.Divergence.Contract
public import MicroSimulator.Flow.Kernels.Resolved.BlockOperator.Spec
public import MicroSimulator.Flow.Kernels.Resolved.BlockOperator.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.BlockOperator.Contract
public import MicroSimulator.Flow.Kernels.Resolved.BlockSystem.Spec
public import MicroSimulator.Flow.Kernels.Resolved.BlockSystem.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.BlockSystem.Contract
public import MicroSimulator.Flow.Kernels.Resolved.Solve.Spec
public import MicroSimulator.Flow.Kernels.Resolved.Solve.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.Solve.Contract
public import MicroSimulator.Flow.Kernels.Resolved.PressureOperator.Spec
public import MicroSimulator.Flow.Kernels.Resolved.PressureOperator.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.PressureOperator.Contract
public import MicroSimulator.Flow.Kernels.Resolved.Assembly.Spec
public import MicroSimulator.Flow.Kernels.Resolved.Assembly.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.Assembly.Contract
public import MicroSimulator.Flow.Scheme.Resolved.MomentumFlux
public import MicroSimulator.Flow.Kernels.Resolved.Convection.Spec
public import MicroSimulator.Flow.Kernels.Resolved.Convection.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.Convection.Contract
public import MicroSimulator.Flow.Kernels.Resolved.WallShear.Spec
public import MicroSimulator.Flow.Kernels.Resolved.WallShear.Bridge
public import MicroSimulator.Flow.Kernels.Resolved.WallShear.Contract
public import MicroSimulator.Flow.Scheme.Inertial.SteppingStability
public import MicroSimulator.Flow.Scheme.Inertial.InertialAdvance
public import MicroSimulator.Flow.Scheme.Ports.PortSchedule
public import MicroSimulator.Flow.Kernels.Inertial.Step.Spec
public import MicroSimulator.Flow.Kernels.Inertial.Step.Bridge
public import MicroSimulator.Flow.Kernels.Inertial.Step.Contract
public import MicroSimulator.Flow.Kernels.Inertial.TwoStep.Spec
public import MicroSimulator.Flow.Kernels.Inertial.TwoStep.Bridge
public import MicroSimulator.Flow.Kernels.Inertial.TwoStep.Contract
public import MicroSimulator.Flow.Kernels.Ports.Schedule.Spec
public import MicroSimulator.Flow.Kernels.Ports.Schedule.Bridge
public import MicroSimulator.Flow.Kernels.Ports.Schedule.Contract
public import MicroSimulator.Flow.Kernels.Ports.Combination.Spec
public import MicroSimulator.Flow.Kernels.Ports.Combination.Bridge
public import MicroSimulator.Flow.Kernels.Ports.Combination.Contract
public import MicroSimulator.Flow.Kernels.Ports.Elimination.Spec
public import MicroSimulator.Flow.Kernels.Ports.Elimination.Bridge
public import MicroSimulator.Flow.Kernels.Ports.Elimination.Contract
public import MicroSimulator.Flow.Kernels.Ports.Superposition.Spec
public import MicroSimulator.Flow.Kernels.Ports.Superposition.Bridge
public import MicroSimulator.Flow.Kernels.Ports.Superposition.Contract
public import MicroSimulator.Flow.Kernels.Depth.Operator.Spec
public import MicroSimulator.Flow.Kernels.Depth.Operator.Bridge
public import MicroSimulator.Flow.Kernels.Depth.Operator.Contract
public import MicroSimulator.Flow.Kernels.Depth.Velocity.Spec
public import MicroSimulator.Flow.Kernels.Depth.Velocity.Bridge
public import MicroSimulator.Flow.Kernels.Depth.Velocity.Contract
public import MicroSimulator.Flow.Kernels.Depth.Scatter.Spec
public import MicroSimulator.Flow.Kernels.Depth.Scatter.Bridge
public import MicroSimulator.Flow.Kernels.Depth.Scatter.Contract
public import MicroSimulator.Flow.Kernels.Drift.Rates.Spec
public import MicroSimulator.Flow.Kernels.Drift.Rates.Bridge
public import MicroSimulator.Flow.Kernels.Drift.Rates.Contract
public import MicroSimulator.Flow.Kernels.Drift.Advance.Spec
public import MicroSimulator.Flow.Kernels.Drift.Advance.Bridge
public import MicroSimulator.Flow.Kernels.Drift.Advance.Contract

/-!
# Flow

The flow through a device: the resolved, shallow, and inertial models with their exact solutions,
the schemes of the resolved and depth-averaged solvers, and the kernels of those solvers with their
specifications, bridges, and contracts.
-/

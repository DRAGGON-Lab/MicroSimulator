# The mathematics of MicroSimulator in Lean

A Lean 4 library that states the mathematics of the engine: the flow through a device, the transport of solutes, the growth of rod-shaped cells, the contact between them, and what each of these passes to the others. It is built on [Mathlib](https://github.com/leanprover-community/mathlib4).

The engine's chapters on [flow](../docs/engine/flow.md), [transport](../docs/engine/transport.md), [mechanics](../docs/engine/mechanics.md), and [growth](../docs/engine/growth.md) explain the model in prose. This library states the same model as definitions and proves properties the engine relies on, so that each has one exact statement to refer to.

## An excerpt

The engine measures a cell by its biomass, the volume of a cylinder as long as the whole rod, and not by the volume the rod displaces.

```lean
/-- **Biomass**, `B = πr²(l + 2r)`: the volume of a cylinder as long as the whole rod. -/
noncomputable def B : ℝ :=
  π * rod.r ^ 2 * (rod.l + 2 * rod.r)
```

The reason is division. Two daughters keep their parent's outer tips, and their two new caps take `2r` from its centerline, which a fraction `α` then shares:

```lean
/-- **The first daughter**, with `l₁ = α(l - 2r)`, whose lower tip is the parent's. -/
noncomputable def first : Rod where
  x := parent.lowerTip + ((division.α * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p
  p := parent.p
  l := division.α * (parent.l - 2 * parent.r)
  r := parent.r
  ...
```

With that definition, biomass is conserved for every fraction, and the capsule volume is not:

```lean
/-- **Division conserves biomass**, `B₁ + B₂ = B`, for every fraction `α`. -/
theorem B_first_add_B_second : division.first.B + division.second.B = parent.B

/-- **Division does not conserve capsule volume.** The daughters displace `(2/3)πr³` less than
their parent. -/
theorem capsuleVolume_first_add_second :
    division.first.capsuleVolume + division.second.capsuleVolume =
      parent.capsuleVolume - 2 / 3 * π * parent.r ^ 3
```

This is why the balance of nutrient against growth closes through any number of divisions.

## Contents

The root module [`MicroSimulator.lean`](MicroSimulator.lean) imports every module in reading order. Each module starts with a docstring that explains its mathematics, so the modules can be read in order as a short set of notes.

Modules under [`Model/`](MicroSimulator/Model/) state what is modeled.

**Cells.** A [rod](MicroSimulator/Model/Cells/Rod.lean) is a cylinder closed by two hemispheres, with a full length, a biomass, and two tips. [Division](MicroSimulator/Model/Cells/Division.lean) replaces a rod with two daughters end to end.

**Growth.** The [Monod rate](MicroSimulator/Model/Growth/Monod.lean) is the nominal growth rate at a nutrient concentration. A [load response](MicroSimulator/Model/Growth/LoadResponse.lean) is the factor by which an axial load lowers it, with the linear response that stalls and the exponential response that never does. A cell's [length yields](MicroSimulator/Model/Growth/YieldingLength.lean) to its load. [Species](MicroSimulator/Model/Growth/Species.lean) are diluted by growth and shared at division with their amounts kept.

**Contact.** The [contact problem](MicroSimulator/Model/Contact/Complementarity.lean) of one substep joins growth and contact: multipliers within bounds, the gap they predict, the conditions that make a multiplier a solution, and the convex energy whose minimizers are the solutions. [A rod between two walls](MicroSimulator/Model/Contact/Examples/TwoWalls.lean) is the problem in closed form: at rest it carries its stall load. [Links](MicroSimulator/Model/Contact/Links.lean) hold the poles of cells to surfaces: Bell's law for letting go, the probability of an event within a step, and a pole's links as one bounded spring.

**Flow.** A [device](MicroSimulator/Model/Flow/Device.lean) is a region with walls and ports, the outward normal of its boundary, and its area measure. The divergence theorem [passes from pieces to a glued whole](MicroSimulator/Model/Flow/Glue.lean) and is [proved for a box](MicroSimulator/Model/Flow/Box.lean), from Mathlib's theorem for a box of `ℝⁿ`. Its flow is [Stokes-Brinkman](MicroSimulator/Model/Flow/StokesBrinkman.lean) where the depth is resolved, [shallow](MicroSimulator/Model/Flow/Shallow.lean) where it is averaged, and [Navier-Stokes](MicroSimulator/Model/Flow/Inertial.lean) where the fluid has density. The [velocity by volume](MicroSimulator/Model/Flow/MixtureVelocity.lean) of fluid and cells together has no divergence. A rod turns in the flow by [Jeffery's equation](MicroSimulator/Model/Flow/Jeffery.lean) and moves at the velocity that [balances drag, friction, and contact](MicroSimulator/Model/Flow/Drag.lean). The [shallow equation is derived](MicroSimulator/Model/Flow/Lubrication.lean) from the Stokes equations as the condition that the roof of a thin gap is closed. Three exact solutions are the answers the flow benchmarks are held to: flow [between two plates](MicroSimulator/Model/Flow/Examples/PlanePoiseuille.lean), whose flux is where the shallow mobility comes from, flow [in a round pipe](MicroSimulator/Model/Flow/Examples/PipePoiseuille.lean), and flow between plates [through a bed of cells](MicroSimulator/Model/Flow/Examples/BrinkmanChannel.lean). The plate profiles are shown to solve the equations [as fields in space](MicroSimulator/Model/Flow/Examples/ChannelFields.lean), and the shallow solver's drag closure is [compared with the exact profile](MicroSimulator/Model/Flow/Examples/BrinkmanClosure.lean). The [calculus of fields](MicroSimulator/Model/Calculus.lean) these rest on, including that the divergence of a gradient is the Laplacian, has its own module.

**Transport and coupling.** A solute obeys an [advection-diffusion-reaction equation](MicroSimulator/Model/Transport.lean). The [coupled model](MicroSimulator/Model/Coupling.lean) joins the calculations: the flow carries the solute, the solute sets the nominal growth, the load sets the growth that happens, that growth sets the uptake, and the cells drag on the flow.

Modules under [`Scheme/`](MicroSimulator/Scheme/) state what the engine computes on its grid, as the three backends compute it.

**Transport.** A [transport grid](MicroSimulator/Scheme/Transport/FaceFlux.lean) gives each face between two sites one flux, so transport conserves the solute. The [time steps](MicroSimulator/Scheme/Transport/TimeStep.lean) keep a concentration from going negative: forward Euler under its stability bound, and backward Euler at any step length. The [sweeps](MicroSimulator/Scheme/Transport/Jacobi.lean) that solve an implicit step converge to it. The [van Leer increment](MicroSimulator/Scheme/Transport/VanLeer.lean) is the limited correction to an upwind face. A [reservoir](MicroSimulator/Scheme/Transport/Reservoir.lean) takes what the ports carried and keeps the balance. The [limited scheme](MicroSimulator/Scheme/Transport/Limited.lean) on the grid conserves and, under a doubled step condition, keeps concentrations from going negative.

**Exchange.** Cells [read and spread](MicroSimulator/Scheme/Exchange.lean) through the same weights, so the two are transposes and an exchange conserves. The [uptake](MicroSimulator/Scheme/Uptake.lean) that sets growth credits the cells with exactly what the grid lost. The cells' [volume fraction](MicroSimulator/Scheme/VolumeFraction.lean) is what they deposit over the volume of a site, capped, and the cap bounds the crowded drag. The [momentum the cells and the fluid exchange](MicroSimulator/Scheme/MomentumExchange.lean) balances exactly when no cell's velocity lags the one it reads; with the whole drag implicit an exchange never expands the error, and with the drag explicit it can. In the shallow solver the force the cells return is a [body force on each column](MicroSimulator/Scheme/Flow/ShallowForce.lean), which acts as a fall of pressure and enters the right-hand side only. Over a slab of channel the [rise in pressure](MicroSimulator/Scheme/Flow/PressureRise.lean) is the force on the cells plus what they add to the wall shear, and it is the force alone in the shallow solver over a uniform gap.

**Flow.** The resolved solver's [block system](MicroSimulator/Scheme/Flow/StaggeredGrid.lean) on a staggered grid has one velocity for every forcing, which minimizes the dissipation, and its ports are reciprocal; that it [has a solution](MicroSimulator/Scheme/Flow/Solvability.lean) is proved through its Schur complement. The engine's kind of [momentum stencil](MicroSimulator/Scheme/Flow/Stencil.lean), viscous differences plus what walls, drag, and inertia add to each face, is positive definite, so those theorems hold for it, and the [momentum kernel](MicroSimulator/Scheme/Flow/MomentumKernel.lean) the solver runs on every face is shown to be that stencil. Where a grid places its walls between sites the continuity equation is [weighted](MicroSimulator/Scheme/Flow/WeightedContinuity.lean), and that module states what the weighted system needs for one velocity. The [divergence and gradient kernels](MicroSimulator/Scheme/Flow/DivergenceGradient.lean) are stated as computed, and the gradient is the negative transpose of the divergence on the lattice. The [port solve](MicroSimulator/Scheme/Flow/Ports.lean) superposes unit flows, and its small dense system has exactly one solution. [Steps in time and passes of refinement](MicroSimulator/Scheme/Flow/Stepping.lean) state the order of the time difference and the contraction of a refined solve. Velocities stepped with that difference [stay bounded](MicroSimulator/Scheme/Flow/SteppingStability.lean): an energy of the last two velocities never increases under viscosity, drag, and pressure, where no wall stands between sites. The [momentum flux](MicroSimulator/Scheme/Flow/MomentumFlux.lean) a fluid with density carries is stated as its kernel computes it, with one flux for each side that two control volumes share and none through a wall. The [length of a step](MicroSimulator/Scheme/Flow/InertialAdvance.lean) is the largest that halves the duration and keeps the fastest fluid within a stated share of a spacing, and the test that stops an advance is stated with what it bounds. A port's [schedule](MicroSimulator/Scheme/Flow/PortSchedule.lean), held or ramped, is a function of time, and the flow at every time is the flow the cells drive plus the stored unit flows with that time's weights, with and without inertia. The shallow solver's [pressure system](MicroSimulator/Scheme/Flow/PressureGrid.lean) is symmetric, positive, and obeys a maximum principle, with harmonic conductances and a reconstruction that closes the roof. [Flow between plates on the grid](MicroSimulator/Scheme/Flow/DiscretePoiseuille.lean) is solved in closed form. A face beside a wall between sites carries its velocity times a [weight](MicroSimulator/Scheme/Flow/WallWeight.lean), the volume of a linear or parabolic profile.

**The lattice.** The engine's [lattice](MicroSimulator/Scheme/Lattice.lean) of sites, with a mask of solid sites, is an instance of the transport grid and the pressure grid.

**Contact.** The [rows the contact step assembles](MicroSimulator/Scheme/Contact/Rows.lean), for contacts, walls, and links, are stated with their bounds, gaps, and compliances, and the operator the solve applies through the bodies is shown symmetric and positive semidefinite. The [problem those rows make](MicroSimulator/Scheme/Contact/AssembledProblem.lean) is a contact problem of `Complementarity`, with exactly one solution. The [projected step and row residual](MicroSimulator/Scheme/Contact/ProjectedStep.lean) are the two functions of a row that carry the contact solve. The [closest points of two segments](MicroSimulator/Scheme/Contact/ClosestPoints.lean), which the narrow phase finds for every pair of rods, are proved to be the closest. The [two contacts](MicroSimulator/Scheme/Contact/ParallelContacts.lean) placed on rods that lie side by side are closest pairs, and the last fallback of a [contact normal](MicroSimulator/Scheme/Contact/ContactNormal.lean) never vanishes. A cell held inside a box or a cylinder is confined by the [faces](MicroSimulator/Scheme/Contact/ContainerFaces.lean) its two ends are near, and testing the ends is shown to suffice for the whole centerline. The [distances to planes, spheres, boxes, and cylinders](MicroSimulator/Scheme/Contact/SurfaceDistance.lean) that confine the cells are shown to be distances, and the [drag](MicroSimulator/Scheme/Contact/Drag.lean) the step gives each cell, in a crowd and free, is stated as computed, with the [resistances of a spheroid](MicroSimulator/Scheme/Contact/SpheroidDrag.lean) in open fluid shown positive and the [series](MicroSimulator/Scheme/Contact/SpheroidSeries.lean) the kernel uses close to a sphere shown to be within `e⁶` of them. The [motion those drags and the friction of surfaces give a cell](MicroSimulator/Scheme/Contact/ResistedMotion.lean) is shown to be the one solution of the balance of forces and of torques, slowed by friction and never reversed. The [ordering of the drags](MicroSimulator/Scheme/Contact/DragOrdering.lean), along at most across and spin at most tumble, is proved for the open, crowded, and rubbed cell, so the operator of the solve is positive semidefinite for an axis of any length. The [growth the solve applies](MicroSimulator/Scheme/Contact/GrowthUnderLoad.lean), under each of its three laws, is a load response, and the length the step writes back splits exactly into growth and elastic change. The [release and binding of links](MicroSimulator/Scheme/Contact/LinkBreaking.lean) is stated as the step draws it, with the count of survivors of independent trials, its mean and variance, and a force beyond which the mean count has no steady value.

**Cells and the grid.** A cell reads and writes the grid through a [tent kernel](MicroSimulator/Scheme/Deposition.lean) whose voxel weights are exact integrals and sum to one at any spacing. A drifting cell [samples the flow](MicroSimulator/Scheme/Interpolation.lean) as an average of the sites around it and is [carried by midpoint substeps](MicroSimulator/Scheme/Drift.lean) that turn it at Jeffery's rate, and the [growth step](MicroSimulator/Scheme/GrowthStep.lean) lies between two exponentials.

**Occupancy and scans.** The standalone [occupancy](MicroSimulator/Scheme/Occupancy.lean) solver's kernels are stated: the porosity of a voxel by quadrature, the aperture of a face, the remap of solute out of voxels that close, and the residual and Jacobi step of its transport. The [prefix sums](MicroSimulator/Scheme/Scan.lean) that index and compact the engine's lists are stated in their three forms, in order, by doubling, and by blocks, and each is shown to be the prefix sum.

**Solves.** The [steps of the linear solves](MicroSimulator/Scheme/Solve/Descent.lean) descend: an exact step never raises the energy, and a plain damped step contracts the error. [Preconditioned conjugate gradients](MicroSimulator/Scheme/Solve/PreconditionedGradients.lean), as the kernels run them, take that exact step at every iteration, with any preconditioner. The diagonally scaled smoother the engine runs is on the roadmap. The [projected step](MicroSimulator/Scheme/Solve/ProjectedDescent.lean) of the contact solve contracts at a fixed length; the engine varies the length and extrapolates, which is not covered.

Modules under [`Core/`](MicroSimulator/Core/), [`Spec/`](MicroSimulator/Spec/), [`Theory/`](MicroSimulator/Theory/), and [`Contract/`](MicroSimulator/Contract/) make the library a specification the kernels are tested against.

**The specification.** The [layout](MicroSimulator/Core/Layout.lean) of the engine's buffers is stated as the kernels index them, and the flat index of a face or a site is shown to name it alone. The kernels of the flow solvers are specified over any arithmetic, in the kernels' order of operations, on [the grid as the kernels are handed it](MicroSimulator/Spec/Flow/Grid.lean) and with the [quantities the kernels name](MicroSimulator/Spec/Arithmetic.lean): of the resolved solver, the [momentum operator](MicroSimulator/Spec/Flow/Momentum.lean), the [pressure gradient](MicroSimulator/Spec/Flow/Gradient.lean), the [divergence](MicroSimulator/Spec/Flow/Divergence.lean), the [block operator](MicroSimulator/Spec/Flow/BlockOperator.lean) built from those three, the [convective term](MicroSimulator/Spec/Flow/Convection.lean), and the [wall shear stress](MicroSimulator/Spec/Flow/WallShear.lean); of a flow with inertia, the [length of a step](MicroSimulator/Spec/Flow/InertialStep.lean) and its [time difference](MicroSimulator/Spec/Flow/TwoStep.lean); of the ports, a [port's schedule](MicroSimulator/Spec/Flow/PortSchedule.lean) and the [combination of port flows](MicroSimulator/Spec/Flow/Ports.lean); and of the depth-averaged solver, its [operator](MicroSimulator/Spec/Flow/DepthOperator.lean), the [velocity](MicroSimulator/Spec/Flow/DepthVelocity.lean) it reconstructs, and the [scatter](MicroSimulator/Spec/Flow/DepthScatter.lean) of its pressure onto the grid. The resolved solver's [block system](MicroSimulator/Spec/Flow/BlockSystem.lean) and its forcing, its [solve](MicroSimulator/Spec/Flow/SolveContract.lean) to the stopping test, the [pressure operator](MicroSimulator/Spec/Flow/PressureOperator.lean) of its preconditioner, the host's [assembly](MicroSimulator/Spec/Flow/Assembly.lean) of masks, drag, and wall weights, and the [elimination](MicroSimulator/Spec/Flow/PortElimination.lean) for several speed ports are specified too. The drift subsystem's [rates](MicroSimulator/Spec/Drift/Rates.lean), the velocity and angular velocity of each cell, and its [advance](MicroSimulator/Spec/Drift/DriftAdvance.lean) are specified the same way. Over `ℝ` each is the object of the `Scheme` module that proves things about its kernel, or has the properties its kernel is relied on for proved of it: the momentum operator is [the stencil of `MomentumKernel`](MicroSimulator/Theory/Flow/Momentum.lean), so the theorems of `Stencil`, `StaggeredGrid`, and `Solvability` are about it; the [gradient](MicroSimulator/Theory/Flow/Gradient.lean) and the [divergence](MicroSimulator/Theory/Flow/Divergence.lean) are those of `DivergenceGradient`; the [block operator](MicroSimulator/Theory/Flow/BlockOperator.lean) is the stencil plus the gradient on the faces, and its gradient the negative transpose of its divergence; the [convective term](MicroSimulator/Theory/Flow/Convection.lean) is the divergence of the flux of `MomentumFlux`; the [wall shear stress](MicroSimulator/Theory/Flow/WallShear.lean) is the largest stress of a wall beside a site; the [step](MicroSimulator/Theory/Flow/InertialStep.lean) is that of `InertialAdvance` and the [time difference](MicroSimulator/Theory/Flow/TwoStep.lean) that of `InertialAdvance` and `SteppingStability`; the [schedule](MicroSimulator/Theory/Flow/PortSchedule.lean) is that of `PortSchedule` and the [combination](MicroSimulator/Theory/Flow/Ports.lean) the superposition of `Ports`; the depth-averaged [operator](MicroSimulator/Theory/Flow/DepthOperator.lean) is the stencil of a `PressureGrid`, the [velocity](MicroSimulator/Theory/Flow/DepthVelocity.lean) conserves what the operator balances, and the [scatter](MicroSimulator/Theory/Flow/DepthScatter.lean) puts each pressure at its site; and the [drift rates](MicroSimulator/Theory/Drift/Rates.lean) are the drift of `Drift`. Each kernel's contract, under [`Contract/Flow/`](MicroSimulator/Contract/Flow/) and [`Contract/Drift/`](MicroSimulator/Contract/Drift/), on [buffers](MicroSimulator/Contract/Buffer.lean) of faces, of sites, of active sites, of cells, or of lists, names the kernel on each backend and the bound its tolerance scales, under the [contracts' rule](MicroSimulator/Contract/Kernel.lean) `|computed - exact| ≤ γ_k B`, with inputs that the [binary formats](MicroSimulator/Contract/Binary.lean) hold exactly. The [oracle](Oracle/Main.lean), a library of its own, evaluates the specifications exactly over `ℚ` and writes a fixture for each kernel to `tests/spec/flow/` and `tests/spec/drift/`, and `tests/conformance/spec_conformance_test.cpp` holds the CPU, Metal, and CUDA kernels to them:

```sh
cd lean
lake build Oracle && lake env lean --run Oracle/Main.lean ../tests/spec   # rewrite the fixtures
```

## What is proved

| Statement | Module |
| --- | --- |
| The flat index of a face or a site names it alone, and lies below the number of faces or sites | `Layout` |
| Over `ℝ`, the specified momentum operator is the stencil of `MomentumKernel`, positive definite where every face is held | `Theory.Flow.Momentum` |
| On flat buffers, the momentum operator's contract is the specification at the index of every face | `Contract.Flow.Momentum` |
| Over `ℝ`, the specified pressure gradient is `axisGradient` of `DivergenceGradient` along each axis, and the negative transpose of `latticeDivergence` | `Theory.Flow.Gradient` |
| On flat buffers, the pressure gradient's contract is the specification at the index of every face | `Contract.Flow.Gradient` |
| Over `ℝ`, the specified divergence is `latticeDivergence` of what the faces carry, and the gradient is its negative transpose | `Theory.Flow.Divergence` |
| On flat buffers, the divergence's contract is the specification at the index of every site | `Contract.Flow.Divergence` |
| Over `ℝ`, the specified block operator is the momentum stencil plus the gradient on the faces; its gradient is the negative transpose of its weighted divergence, so where its continuity rows vanish the pressure does no work | `Theory.Flow.BlockOperator` |
| On flat buffers, the block operator's contract is the specification at the index of every face and, after the faces, of every site | `Contract.Flow.BlockOperator` |
| Over `ℝ`, the momentum and divergence the kernels apply make a `StaggeredGrid`; the engine's solutions are its flows where no wall stands between sites, with exactly one velocity where every face is held, and its weighted flows otherwise; the host's forcing vanishes where no flow is carried | `Theory.Flow.BlockSystem` |
| On flat buffers, the block system's forcing's contract is the specification at the index of every face | `Contract.Flow.BlockSystem` |
| An answer at which the solve's stopping test passes lies within `τ‖f‖/σ` of the solution, for a lower bound `σ` of the block matrix | `Theory.Flow.SolveContract` |
| On flat buffers, the solve's contract holds its velocity and pressure to the discrete Poiseuille flow within the rounding of the kernels and the allowance of its stopping test | `Contract.Flow.SolveContract` |
| Over `ℝ`, the specified pressure operator of the preconditioner is the stencil of a `PressureGrid` with its boundary on the diagonal, so its dot is never negative and its extremes lie at ports | `Theory.Flow.PressureOperator` |
| On flat buffers, the pressure operator's contract is the specification at every site, and its dot | `Contract.Flow.PressureOperator` |
| Over `ℝ`, the specified assembly gives the kernels the inputs their theorems assume: consistent masks, reaches in `[1/10, 3/2]`, drag not negative, and the wall weights of `WallWeight` | `Theory.Flow.Assembly` |
| On flat buffers, the assembly's contract is the specification at every face and site | `Contract.Flow.Assembly` |
| Over `ℝ`, the specified convective term is the divergence of the momentum flux of `MomentumFlux`; its fluxes telescope along a row, and a uniform stream in the interior of a flow with no divergence is not accelerated | `Theory.Flow.Convection` |
| On flat buffers, the convective term's contract is the specification at the index of every face | `Contract.Flow.Convection` |
| The specified wall shear stress is the largest stress of a wall beside a site, or zero; it is not negative, scales as `|c|` with the velocity, is unchanged by reversing the flow, is linear in a viscosity that is not negative, and over `ℚ` with `Rat.sqrt` is its value over `ℝ` wherever the sums of squares it takes roots of are squares | `Theory.Flow.WallShear` |
| On flat buffers, the wall shear stress's contract is the specification at the index of every site | `Contract.Flow.WallShear` |
| Over `ℝ`, wherever the halving reaches its limit, the specified step of a flow with inertia is the step of `InertialAdvance`, so it moves the fastest fluid at most `c h`, passes the end of the duration by at most one part in `10⁵`, and takes the whole duration without density | `Theory.Flow.InertialStep` |
| On a buffer of one value, the inertial step's contract is the specification | `Contract.Flow.InertialStep` |
| Over `ℝ`, the specified time difference is the inertia and right-hand side of `InertialAdvance` and `SteppingStability`, differencing over two steps only where the fluid has density and the steps agree to one part in `10⁴`, so a run of steps of one length keeps the energy of two steps at or below its first value | `Theory.Flow.TwoStep` |
| On flat buffers, the time difference's contract is the specification at the index of every face | `Contract.Flow.TwoStep` |
| On an increasing list of times, the specified schedule is `scheduled` of `PortSchedule`: it holds the stated value before its first time, takes each listed value, ramps without overshoot, and holds its last value | `Theory.Flow.PortSchedule` |
| On flat buffers, a port schedule's contract is the specification at every time queried | `Contract.Flow.PortSchedule` |
| Over `ℝ`, the specified combination of port flows is the superposition of the basis, a flow of the grid where the basis is; a pressure port reports its value, and a single speed port delivers its stated mean speed exactly | `Theory.Flow.Ports` |
| On flat buffers, the combination's contract is the specification at every face, site, and port | `Contract.Flow.Ports` |
| Over a field, Gauss-Jordan elimination along any nonzero pivots solves the port system, the pivots the engine chooses are any that agree with its search, and every speed port then carries its stated flux | `Theory.Flow.PortElimination` |
| On flat buffers, the elimination's contract is the specification at every port, with pivots that rounding cannot change | `Contract.Flow.PortElimination` |
| Over `ℝ`, the specified depth-averaged operator is the stencil of a `PressureGrid` plus the boundary conductances, symmetric, and positive definite with exactly one solution where every active site is joined to a boundary | `Theory.Flow.DepthOperator` |
| On flat buffers, the depth-averaged operator's contract is the specification at the place of every active site | `Contract.Flow.DepthOperator` |
| Over `ℝ`, the specified depth-averaged velocity is the shallow flux between two sites, and what it carries out of each active site is the operator less the boundary's part of the right side | `Theory.Flow.DepthVelocity` |
| On flat buffers, the depth-averaged velocity's contract is the specification at the index of every face | `Contract.Flow.DepthVelocity` |
| Where the active sites name distinct sites, the specified scatter puts each one's pressure at its site and zero at every other | `Theory.Flow.DepthScatter` |
| On flat buffers, the scatter's contract is the specification at the index of every site | `Contract.Flow.DepthScatter` |
| Over `ℝ`, the specified drift rates are the drift of `Drift`: Jeffery's turning rate with the rod's shape factor, a midpoint substep of the sampled velocity, and the angular velocity of the axis at the midpoint | `Theory.Drift.Rates` |
| On flat buffers, the drift rates' contract is the specification at six times every cell plus each component | `Contract.Drift.Rates` |
| Over `ℝ`, each substep of the specified drift advance is a midpoint substep turning at Jeffery's rate, a kept substep is within its limits, and substeps that follow the kernel's limits cover the step | `Theory.Drift.DriftAdvance` |
| On flat buffers, the drift advance's contract is the specification at every cell, with the kernel's schedule clear of its decisions | `Contract.Drift.DriftAdvance` |
| Division conserves biomass, moves no outer tip, and leaves the daughters touching | `Division` |
| The Monod rate is increasing, below its maximum, and half of it at `K` | `Monod` |
| The linear response is zero exactly at and beyond the stall load; the exponential response is never zero; the potential of a response is concave | `LoadResponse` |
| For contact rows, a solution is `g ≥ 0`, `gap ≥ 0`, `g · gap = 0` | `Complementarity` |
| The contact energy is convex, and its minimizers over the bounds are exactly the solutions | `Complementarity` |
| Where every row is a spring, the contact problem has exactly one solution | `Complementarity` |
| A rod at rest between two walls carries its stall load, and no other state solves its problem | `TwoWalls` |
| A link under more force lets go faster; steps compose; within a group's bounds no link exceeds its strength; fewer links let go faster; Hooke's force closes a group's gap | `Links` |
| A multiplier solves the contact problem exactly when every row's residual is zero, and exactly when the projected step leaves it in place | `ProjectedStep` |
| The divergence theorem holds for a box: `∫_Ω div F = ∫_{∂Ω} ⟪F, n⟫ dA` | `Box` |
| Stokes-Brinkman flows of one device superpose, and their inflows through a port add; in a regular device no net volume crosses the boundary | `StokesBrinkman` |
| The divergence of a gradient is the Laplacian, and the divergence obeys a product rule | `Calculus` |
| Dilution by growth and division both keep the amount of a species | `Species` |
| Plane Poiseuille flow and the Brinkman profile solve the Stokes-Brinkman equations as fields on `ℝ³` | `ChannelFields` |
| The roof of a thin gap is closed exactly when `(H³p')' = 0` along a channel, and `div (H³∇p) = 0` over the plane | `Lubrication` |
| The shallow solver's series closure never carries less than the exact Brinkman profile, and exceeds it by at most `a⁵ (1 + 2a²) / (15 (3 + a²))` for `a = kH/2` | `BrinkmanClosure` |
| Regular pieces that share their interface make a regular whole | `Glue` |
| `n` growth steps multiply a length by `(1 + gΔt)ⁿ`, between `exp(gnΔt / (1 + gΔt))` and `exp(gnΔt)` | `GrowthStep` |
| The doubling scan and the blocked scan both compute the inclusive prefix sum; the slots a scan assigns are disjoint and below the total | `Scan` |
| The porosity lies in `[0, 1]` and is zero or at least the cutoff; a remap conserves the amount of a region; the occupancy residual is the diagonal times the unknown less the right side, and equals the ledger | `Occupancy` |
| The drift kernel's turning rate is Jeffery's, its shape factor lies in `[0, 1)`, and a midpoint substep is exact to second order in a flow that varies linearly | `Drift` |
| The eight interpolation weights are not negative and sum to one, so a sampled value lies between the least and greatest of its sites | `Interpolation` |
| In a regular device the amount of a solute changes only through the boundary, reactions, and cells | `Transport` |
| Conductance goes as the cube of the gap, and drag only lowers the mobility | `Shallow` |
| Plane Poiseuille flow balances momentum, its flux is `H m G` for the shallow mobility `m`, its peak is 3/2 of its mean, and its wall shear is `6μū/H` | `PlanePoiseuille` |
| Hagen-Poiseuille flow balances momentum and carries `πGR⁴/(8μ)` | `PipePoiseuille` |
| The Brinkman profile between plates balances momentum, lies between zero and the Darcy plug, and has a closed-form flux | `BrinkmanChannel` |
| A fluid of zero density takes the Stokes-Brinkman flow | `Inertial` |
| The velocity by volume has no divergence | `MixtureVelocity` |
| Jeffery's rate is perpendicular to a unit axis, and a solution that starts as a unit vector stays one | `Jeffery` |
| The balance of forces on a cell has exactly one velocity; a free cell moves with the fluid | `Drag` |
| The nutrient removed is the biomass gained over the yield; a stalled cell removes none | `Coupling` |
| An antisymmetric flux sums to zero, so transport changes the total only by reactions and sources | `FaceFlux` |
| Forward Euler keeps a concentration non-negative while no site loses more than it holds; backward Euler does at any step length; a matrix with non-positive off-diagonal entries and positive column sums keeps signs | `TimeStep` |
| A reservoir that is not overdrawn stays non-negative, and without overflow gains exactly what the grid lost | `Reservoir` |
| Reading and spreading are transposes, and normalized weights conserve what is spread | `Exchange` |
| Site volume times volume fraction sums to the volume of the cells in the grid; the capped fraction lies in `[0, cap]`, and the crowded drag is at most its value at the cap | `VolumeFraction` |
| Force received plus force exerted is the drag-weighted lag of the cells; an exchange with the whole drag implicit satisfies `(1+α) E(e′) ≤ θ² E(e)`, and its fixed points are the coupled solutions | `MomentumExchange` |
| A body force along a channel through a bed acts as a fall of pressure; the forced pressure system has exactly one solution, and along a run of columns the flux has the sign of the force | `ShallowForce` |
| The pressure difference across a slab is the force on the cells plus wall shear plus the exchange through its ends; in the channel through a bed the extra rise times the gap is at least the drag | `PressureRise` |
| The wall weights are what a linear and a parabolic profile carry, and the one-wall weight is least, at one, for a wall half a spacing away | `WallWeight` |
| The block system of the resolved solver has exactly one velocity for every forcing; its pressure is unique up to what the gradient annihilates; the flow is the one minimizer of the dissipation among fields with no divergence | `StaggeredGrid`, `Solvability` |
| Port conductances are symmetric and positive semidefinite; inertia keeps the momentum operator positive definite | `StaggeredGrid` |
| The two-step time difference is exact on quadratics; `n` passes of refinement leave at most `ρⁿ` of the residual | `Stepping` |
| Under the two-step difference with no momentum flux, `|uⁿ|² + |2uⁿ − uⁿ⁻¹|²` never increases, and after a first backward Euler step `|uⁿ|² ≤ 2|u⁰|²`; the scalar test equation stays within `√10` of its first two values | `SteppingStability` |
| The momentum-flux kernel's side value is the van Leer face value and lies between its two face velocities; flux differences along a row sum to the two bounding sides; a wall side carries nothing | `MomentumFlux` |
| `2ᵏ` steps of the chosen length sum to the duration, the fastest fluid moves at most the stated share of a spacing in one, and the step twice as long does not keep that bound | `InertialAdvance` |
| A ramped schedule is the linear interpolant between its times and is continuous; the flow at a time is the cells' flow plus the weighted unit flows; reversing the drive switches the medium of every port with a flux | `PortSchedule` |
| The pressure operator of the shallow solver conserves volume, is symmetric and positive, vanishes only on uniform pressures of a connected grid, and puts its greatest and least pressures at ports | `PressureGrid` |
| The roof of a rebuilt column is closed exactly when the column balances | `PressureGrid` |
| The momentum stencil is positive definite where every face is joined to one with a wall, drag, or inertia | `Stencil` |
| The momentum kernel, on fields that vanish where no flow is carried, is that stencil, on grids one site deep along an axis and on grids that state wall distances, where the drag the kernel is handed plus what its reflected walls add is `base + Σ 1 / (reach h²)` | `MomentumKernel` |
| With weighted continuity a flow exists and its velocity is unique where `y · W A⁻¹ y > 0` on gradients, which holds for unit weights | `WeightedContinuity` |
| A face's separation is the distance to its plane less the radius; a point is inside a container exactly when every face's separation plus the radius is not negative; the least over a segment is at an end | `ContainerFaces` |
| The rows and bodies the contact step builds make a contact problem whose gap is the kernel's, and it has exactly one solution | `AssembledProblem` |
| The engine's rows have bounds in order and positive compliance; its gap splits into an offset, a symmetric positive semidefinite separation, a drift, the growth of the cells, and the compliance | `Rows` |
| The closest-points algorithm returns parameters on the segments at which no two points are closer | `ClosestPoints` |
| The gradient kernel is the negative transpose of the divergence kernel, along an axis and on the lattice, with no boundary term | `DivergenceGradient` |
| No point of a plane, sphere, or box is nearer than the signed distance the contact kernels compute | `SurfaceDistance` |
| The sphere a crowded rod is dragged as has the rod's volume; an uncrowded cell keeps its open drag exactly; a free cell moves at shares of the fluid's velocity | `Drag` |
| The tent's voxel weights are its integrals, are not negative, and sum to one over a row that covers it | `Deposition` |
| No point of a capped cylinder is nearer than its signed distance; a sphere's outward direction is a unit vector whose foot is on the sphere | `SurfaceDistance` |
| The clamped projection is the nearest point of a segment; each of the two contacts of parallel rods is a closest pair of their lines | `ParallelContacts` |
| The cross product of a unit axis with the coordinate axis least aligned with it has squared length at least 2/3 | `ContactNormal` |
| The four resistances of a prolate spheroid are positive for every eccentricity, and across is at least along | `SpheroidDrag` |
| For `e² ≤ 1/20`, where the kernel uses them, the four rational series are within `e⁶` of the closed forms | `SpheroidSeries` |
| The velocity and spin the step gives a cell solve the balance of forces and torques, and are the only ones; each mobility is positive and falls as friction grows; a pressed cell in a flow moves at `Z u / (s + Z)`, which goes to zero as the load grows | `ResistedMotion` |
| The friction of a cell is `f · (L/2) · ΣN`, not negative, zero when nothing presses, and rising with each load; an appended row beside a wall's own, at the same offset and compliance, counts the wall again | `ResistedMotion` |
| A form `c‖F‖² + d⟨p,F⟩²` is not negative for an axis of every length exactly when `c` and `d` are not; a spheroid's spin resistance is at most its tumble; the order holds in a crowd and with friction; the separation matrix is positive semidefinite with no condition on the axis | `DragOrdering` |
| Each coded growth law lies in `[0, 1]`, is one without load, does not rise with load, and is continuous; the length at rest never falls and gains at most the nominal growth; the change of length is the growth plus the elastic change exactly; a rod at rest between two walls bears the stall load | `GrowthUnderLoad` |
| The survivors of independent trials are binomial, with mean `np` and variance `np(1−p)`; two steps at one rate are one step of their sum; fewer links under one force each survive less; the unbinding flux is at least `e k₀ F / f°`, so beyond that force the mean count has no steady value | `LinkBreaking` |
| The limited flux conserves for any face values; van Leer's keep an explicit step from going negative under the doubled condition | `Limited` |
| Unit port flows superpose, and independent ones give exactly one set of pressures for every set of fluxes | `Ports` |
| Wall weights within `α / β` of one give the weighted system exactly one velocity | `WeightedContinuity` |
| Jeffery's equation keeps a unit axis in a gradient that changes continuously in time | `Jeffery` |
| A projected step of fixed length against a strongly monotone, Lipschitz gap multiplies squared distances by at most `1 - 2am + a²L²`, so its iterates converge and its rest point is unique | `ProjectedDescent` |
| In preconditioned conjugate gradients the carried `ρ = r · z` equals `p · r` at every step, so each step has the exact length and no step raises the energy, whatever the preconditioner | `PreconditionedGradients` |
| An exact step lowers the energy by `(p · r)² / (2 p · A p)` and no other length does better; a damped step contracts the squared error by `1 - 2ωα + ω²β²` | `Descent` |
| A sweep of the implicit solve rests exactly at the step and contracts by `ΔtL/(1 + ΔtL)`; a Crank-Nicolson step keeps the balance | `Jacobi`, `TimeStep` |
| The uptake coefficient is the Monod rate in disguise, and the uptake summed over cells is what the field loss removed | `Uptake` |
| Between plates on `N` sites the solver's field is the exact profile plus `Gh²/(8μ)`, its wall stress is exact, and its mean is `GH²/(12μ)·(1 + 2h²/H²)` | `DiscretePoiseuille` |
| A fixed boundary is a loss and a source, so a grid with boundaries keeps every theorem of the closed grid, with a ledger of what crossed | `FaceFlux` |
| The van Leer increment is the limited slope, is zero at an extremum, and gives a face value between its two sites and at most twice the upwind one | `VanLeer` |

Every theorem in the library is proved, and none rests on an assumption that is not itself proved for a box. The balances over a whole device are stated for any device for which the divergence theorem holds, and a box is shown to be one. A device made of regular pieces is regular when each interface is a shared part of both pieces' areas with opposite normals; that two boxes which meet along a rectangle share it so is not yet proved, and a chamber with a round pillar is not covered.

The contact theorems hold of the problem the engine assembles. `Complementarity` states the problem over a symmetric positive semidefinite operator with a yield of each cell's length, and `AssembledProblem` builds that problem from the engine's rows and bodies and proves it has exactly one solution. Three of its hypotheses the engine's validation does not check: that a body's axis is no longer than a unit vector, which holds of the step's own bodies to rounding; that a body's rate of yield is not negative, which holds of the bodies the step builds and of a body a caller hands the solve, which has none; and that every row has a positive compliance, which holds of the rows the step builds and not of a rigid row a caller hands the solve. The theorem is about the exact problem. The solve stops at multipliers whose row residuals are within a tolerance, and nothing here bounds how far those are from the solution.

One result is conditional and says so. The uniqueness and existence of the discrete flow are proved for the system whose gradient is the negative transpose of its divergence, which is a grid with walls on the faces between sites. With walls between sites the engine weights the divergence and not the gradient, and existence and uniqueness are then proved under a stated condition on the weights, which holds for weights within the reciprocal of the momentum operator's condition number of one. That bound is sufficient and not sharp, and the engine's weights are not shown to meet it.

## What is not yet proved

[ROADMAP.md](ROADMAP.md) lists what the library does not yet state or prove, as packages of work, and [CONTRIBUTING.md](CONTRIBUTING.md) is how one is taken.

## Building

```console
cd lean
lake exe cache get
lake build
lake lint
lake test
```

`lake exe cache get` fetches Mathlib's build. The library is pinned to the Lean and Mathlib versions in [`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml). [`STYLE.md`](STYLE.md) gives the conventions every module follows.

## Sources

- G. I. Bell, *Models for the specific adhesion of cells to cells*, 1978. The rate at which a link lets go under force.
- H. C. Brinkman, *A calculation of the viscous force exerted by a flowing fluid on a dense swarm of particles*, 1949. The drag term of the flow.
- D. A. Hammer and S. M. Apte, *Simulation of cell rolling and adhesion on surfaces in shear flow*, 1992. Links that bind and let go at random.
- G. B. Jeffery, *The motion of ellipsoidal particles immersed in a viscous fluid*, 1922. The rotation of a rod in a flow.
- S. Kim and S. J. Karrila, *Microhydrodynamics*, 1991. The drag of a spheroid.
- J. Monod, *The growth of bacterial cultures*, 1949. The nominal growth rate.
- T. M. Squires and S. R. Quake, *Microfluidics: fluid physics at the nanoliter scale*, 2005. Shallow flow.
- H. H. Tuson and colleagues, *Measuring the stiffness of bacterial cells from growth rates in hydrogels of tunable elasticity*, 2012. A length that yields to load.
- B. van Leer, *Towards the ultimate conservative difference scheme II*, 1974. The limiter.
- S. Weady, B. Palmer, A. Lamson, T. Kim, R. Farhadifar, and M. J. Shelley, *Mechanics and morphology of proliferating cell collectives with self-inhibiting growth*, 2024. Growth that responds to load.
- W. Yan, H. Zhang, and M. J. Shelley, *Computing collision stress in assemblies of active spherocylinders*, 2019. Contact as a complementarity problem.

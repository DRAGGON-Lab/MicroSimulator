# Flow

A microfluidic device is defined as much by its flow as by its walls: flow delivers nutrient, carries signal away, and sweeps cells toward the outlet. This page describes how the engine represents a velocity field, the two solvers that produce one, how the field moves cells, and what the analytic benchmarks do and do not establish. Read it before relying on a flow result quantitatively, because each solver has a regime in which it is accurate and a regime in which it is only suggestive.

## The velocity field

Everything that uses flow reads one object, the velocity field of the signal grid. The field stores the normal component of velocity on every face of the lattice, in three binary32 arrays, one for the faces perpendicular to each axis. A voxel at index $(x, y, z)$ reads its lower $x$ face at index $x$ and its upper face at $x + 1$, and likewise on the other axes. Every signal on the grid shares the same field.

The velocity lives on faces because that is what conservative transport needs. Solute moves between two voxels through the face they share, so a single velocity per face gives one flux that leaves one voxel and enters the other. A field stored at voxel centers would let the two sides disagree and create or destroy solute wherever the flow varies. [Transport](transport.md) describes the advection scheme that reads these faces.

A velocity here is the volume a face carries per unit area of a whole face of the grid. For a face of fluid away from walls that is the fluid's velocity at the face. A valid field respects the geometry. A face that transport treats as closed carries zero velocity: a face on a no-flux exterior boundary, and a face with solid on either side. A face on a fixed boundary may carry flow, and it then acts as an inlet or an outlet: inflow brings in the boundary's reservoir concentration, and outflow carries interior solute away.

The engine does not check the divergence of a field. A divergence-free field conserves solute, and a field with local divergence behaves as local sources and sinks. Devices take their fields from the two solvers below, both of which are divergence-free to solver tolerance. The field is simulation state, so a checkpoint records it exactly.

## Shallow flow

The shallow solver treats the device as a thin gap of varying height and solves for a pressure alone. For the gap height $H(x, y)$ above each point of the floor and a mobility $m$ that depends on it, the velocity $\mathbf{u}$ and pressure $p$ satisfy

$$
\nabla \cdot \mathbf{u} = 0, \qquad \mathbf{u} = -m\, \nabla p, \qquad m = \frac{H^2}{12\,\mu} ,
$$

with no flow through the floor, the roof, or the side of a step.

The mobility is that of flow between parallel plates, which gives a thin gap its cubic conductance $H^3$, and drag lowers it, whether of cells or of a porous region, as [cells in the flow](#cells-in-the-flow) describes. The mobility between two sites is the harmonic mean of theirs, so a shallow column limits the flux as a resistor in series does. This is a lubrication closure. It averages across the gap and omits in-plane viscous stresses, so it is accurate where the gap is shallow and the geometry varies slowly, and it does not resolve wall shear.

Where every column has the same height and no cell holds the fluid back, the pressure does not vary with depth and nothing moves up or down, so the solver finds one pressure for each column. Where the height changes, as at the mouth of a trap beside a deeper channel, fluid from the deep side has to turn into the shallow one. The pressure then varies with depth as well, the solver finds one for each site of fluid, and the fluid turns over a distance of about the depth. This flow has a finite energy whatever the shape of the step, and the solution approaches it as the lattice is refined. At the edge of the step the velocity itself has no bound, so its largest value on a lattice still grows slowly with refinement, while its mean around a cell settles.

The solver accepts geometry it can describe as columns: contiguous fluid above a common planar floor. It rejects overhangs, vertically disconnected channels, and a port with no fluid path to one that holds a pressure. Those cases need the resolved solver. The height $H$ is the staircase height of the voxel mask, so a result near a sharp change in depth should be checked against a finer grid. Within about a depth of a step the friction between neighboring streams of fluid matters, which this solver leaves out, and the resolved solver is the one to trust there.

### Inlets and outlets

A flow is driven through ports. A port opens a rectangle of boundary sites, spans the full depth of the fluid behind it, and either carries a stated mean speed, positive into the grid, or holds a stated pressure. At least one port holds a pressure, and the face is closed to flow outside its ports. A port that states no span opens its whole side, so a channel that media runs through from end to end has one at each: the first carries the stated speed and the second holds zero pressure.

Port fluxes are linear in port pressures, and the port solve uses that. It solves once for each speed port held alone at unit pressure, finds the pressures that deliver the stated speeds from a small dense system, and returns that combination of the solved fields. The result reports each port's pressure, flux, and mean speed. The combination conserves volume as each solve does.

### Ports that change over time

A port's speed, or its pressure where it states none, can follow a schedule of model times and values, held or ramped between them. The fluid has no inertia, so its flow follows the ports at once, and because it is linear in what the ports hold, any values of them give a combination of flows already solved. A model with a scheduled port solves once for every port held alone at unit pressure, and once more for what its cells drive. At each step it finds the port pressures of that time from a small dense system and adds the stored fields with those weights. No linear system is solved again until the cells' drag changes. The sign of a port's flux decides each step whether the environment's inlet or outlet medium stands outside the port, also where cells have turned that flow around. The levels are those of the time at which the step ends, because its transport is solved for that time. A signal the port names in its own `media` holds that level whichever way the port flows.

The same holds in the resolved solver. The combination agrees with a fresh solve of the same values to the tolerance of the solves it combines.

Volume that a solve loses does more harm where the pressure is high, because the pressure works on it, and in a combination the pressure of every solve works on what each of the others loses. The solver therefore weighs what a solve loses at a site by one plus the sizes of all the pressures there, each as a share of the pressure that drove it, and holds the weighted mean to the tolerance. This is known before the pressures of the ports are, so a schedule may recombine the solves at any time. Each solve is asked for a quarter of the tolerance. Where the weighted losses are still too large, all are solved again for a tenth of that.

Each pressure system is solved by Jacobi-preconditioned conjugate gradient on the selected backend, and the solution is judged on the host in binary64 by the volume that its sites gain or lose. The mean of this over the sites may be at most the tolerance, $10^{-6}$ by default, of the rate $M/L^2$, where $M$ is the largest pressure that drives the solve and $L$ the longest side of the grid, in the units of the scaled system. A solution that loses more is corrected by a solve for its residual.

### From pressures to a field

Transport needs a velocity on every lattice face, and each one is the mobility there times the fall in pressure across it. In a gap of one height, every layer of sites takes the velocity found for its column.

The field conserves volume to the accuracy of the pressure solve and binary32 arithmetic, which is the property transport depends on. It carries no parabolic profile across the gap: a cell near the floor of an open channel feels the mean speed over the depth.

### Cells in the flow

Cells and the fluid exert equal and opposite forces on each other. [Mechanics](mechanics.md#what-resists-a-cell) gives the force $\mathbf F_c = Z_c(\mathbf u - \mathbf v_c)$ that the fluid exerts on a cell with drag $Z_c$ and velocity $\mathbf v_c$. A model built with `resolving_flow_every(n, feedback)` returns the opposite of that force to the fluid each time it solves the flow again.

Each cell spreads its force over the grid with a tent-shaped kernel of fixed physical radius, 4 length units by default. Because the radius is physical, the deposit does not sharpen as the grid is refined. Near walls the kernel is renormalized over the fluid it reaches, so the deposit conserves what it spreads. It also reaches fluid behind a wall that is thinner than its radius. A cell reads the fluid's velocity under the same kernel. Reading and spreading are then transposes of each other, which is what makes the exchange conserve momentum on the grid. A cell whose center is pressed into a wall loses touch with the fluid by degrees: what it reads, what it exerts, and how much it crowds others all fade in a line with the depth of its center, to nothing at two fifths of the kernel's radius. What the fluid no longer carries of the drag on such a cell, the wall does.

The fluid's momentum balance gains the deposited forces in a form that stays stable however hard the cells drag. With $\bar\zeta_c$ the mean of a cell's drag along and across its axis, the fluid feels the drag density $d = \sum_c \bar\zeta_c w_c / \mu$ on its own velocity, and the source $\sum_c (\bar\zeta_c \mathbf u_c - \mathbf F_c) w_c / \mu$, where $w_c$ is the cell's kernel per unit volume and $\mathbf u_c$ the fluid velocity the cell read. For a sphere the two are the cell's whole drag and its drag times its own velocity, so the solve is fully implicit in the fluid's velocity. For a rod, only the difference between its drag along and across its axis waits for the next solve. Both solvers take the same $d$ and source: the resolved solver in its momentum equation, and the shallow solver as a mobility $m_0 / (1 + H^2 d / 12)$ and a body force at each site. Cells therefore hold a shallow flow back at the heights where they are, and fluid passes over a colony on the floor of a deep channel. The pressure meets the drag as the velocity does. The resolved solver finds velocity and pressure as one system, and the operator that preconditions its pressure is built from the momentum operator with the drag in it; the shallow solver's pressure equation is that of the mobility the drag has lowered. No step corrects a pressure that was found without the drag.

The velocity the flow solves for is that of fluid and cells together, by volume: where cells fill the fraction $\phi$ and move at $\mathbf v$, it is $(1-\phi)\,\mathbf u_f + \phi\,\mathbf v$ for the fluid's own velocity $\mathbf u_f$. A cell grows from the medium it takes up, at the medium's density, so growth turns a volume of fluid into the same volume of cell and this velocity has no divergence, whatever the cells do. The flow's continuity equation therefore carries no term for the fluid that growing or moving cells displace. A term of that kind belongs to a solver whose unknown is the fluid's own flux, and here it would make cells that drift with the flow disturb it. Two things follow. The drag on a cell goes by $\mathbf u - \mathbf v$, the relative velocity by volume, which is the velocity the crowding law below is fitted against. And a solute is carried at this velocity, which within a moving colony exceeds the fluid's own flux by $\phi\,\mathbf v$; a colony moves at micrometers per minute, so diffusion outweighs the difference by orders of magnitude.

Crowding raises the drag on a cell. The feedback multiplies each cell's drag by $1 + k\,\phi/(1-\phi)^3$ for the volume fraction $\phi$ of cells at the site nearest its center, capped at `max_volume_fraction`. With `hindrance` $k = 10$, the default, a packed bed of spheres has the drag of the Kozeny-Carman relation. A rod takes what the bed adds on the sphere of its own volume, $6\pi\mu R_{eq}\,k\,\phi/(1-\phi)^3$, raised by 1.13 along its axis and by 1.72 across it. Those are the ratios to the sphere's value of the coefficients that Sanjeevi and Padding ([2020](https://arxiv.org/abs/1903.08164)) fitted to the drag in beds of spherocylinders four widths long, in resolved flow up to a volume fraction of 0.5. A rod shorter than four widths is raised in proportion to how far it is from a sphere, and a longer one as one of four widths. A bed so resists flow across its rods more than flow along them. The law is a closure: beyond a volume fraction of 0.5 and for rods longer than four widths it extrapolates, and a colony's own permeability, where it is known, is the better guide to `hindrance`.

A step reports the sum of the forces on the cells as `fluid_force`, and each solve reports `flow_coupling_residual`: how far the force the fluid received is from the opposite of the force it exerted, as a share of that force. It falls to rounding within a few steps for cells at rest in a steady flow. In the shallow solver over a uniform gap, the rise in the pressure that drives a stated flux, times the channel's cross-section, equals the force on the cells. In the resolved solver the rise also carries the change in the shear at the walls.

### Solving again as cells move

The flow is solved again at the end of every $n$th step, from the forces and velocities that step's contact solve returned, and the field then holds until the next solve. With a `coupling_tolerance`, it is also solved as soon as what the cells exert on it has changed by that share. The coupling between cells and flow is therefore lagged by up to $n$ steps, and the interval and the kernel radius set its accuracy. A study that depends on this coupling should confirm that its measured quantity is insensitive to the interval.

## Resolved flow

The resolved solver computes the velocity on every face and the pressure in every voxel. With viscosity $\mu$, velocity $\mathbf{v}$, pressure $p$, and inverse permeability $d$ in units of inverse length squared, it solves the Stokes-Brinkman equations

$$
\mu \nabla^2 \mathbf{v} - \mu\, d\, \mathbf{v} - \nabla p = 0, \qquad \nabla \cdot \mathbf{v} = 0 .
$$

Walls are no-slip. On a grid that states nothing more, they follow the faces between solid and fluid sites, and [walls between sites](#walls-between-sites) describes how a grid places them more finely. The drag of the device's cells adds to $d$, and the force they exert besides adds to the right-hand side, as [cells in the flow](#cells-in-the-flow) describes. A solve can also be given a $d$ of its own for a fixed porous region.

Flow is driven through ports, as in the shallow solver. A port opens a rectangle on any face with a stated speed or pressure, and every other exterior face is a no-slip wall. The profile across a speed port is whatever the geometry behind it produces; because the velocity through a port has zero normal gradient, a developing inlet profile needs upstream padding.

The coupled system is solved by flexible GMRES with a restart length of 40. A preconditioner first finds the pressure and then the velocity that answers it. The pressure comes from the least-squares commutator, which stands in for the Schur complement $D A^{-1} G$ with $L\,(D M^{-1} A M^{-1} G)^{-1} L$, where $M$ is the diagonal of the momentum operator $A$ and $L = D M^{-1} G$; it costs two conjugate-gradient solves of $L$. The velocity comes from a conjugate-gradient solve of the momentum operator. Each of these solves is preconditioned by one multigrid cycle: one hierarchy for $L$ over the sites, and one for each velocity component over its own faces. A hierarchy's levels join points in blocks of two along every axis, and a coarse level joins two blocks only where the fine operator joins their points, so a wall between two channels stays a wall on every level. Each level is smoothed by damped Jacobi, twice on the way down and twice on the way up, and the hierarchy stops at a lattice of at most 256 points, whose operator is inverted outright. The count of outer iterations then stays the same as a channel lengthens and grows slowly as the grid is refined, and the inner solves take a few iterations each at any size. These solves act only as a preconditioner, so an inexact inner solve affects speed and leaves the converged field unchanged. Fluid that no open face reaches has a pressure free to within a constant, and there the pressure is scaled by the diagonal of $L$ alone. The solve is refined. The residual of the solution so far is computed on the host in binary64. The backend solves for the correction that residual asks for, to a tolerance of $10^{-3}$ or whatever is still missing, and the correction is added in binary64. The solution has converged when no face is out of balance by more than the tolerance times $M/L$, and when the sites lose, in the mean, no more than the tolerance times the rate at which flow between two plates would cross the grid under the pressure $M$. These sizes belong to the device, so refining the grid does not loosen the test. Two or three passes reach the default tolerance of $10^{-6}$, and because the residual that judges convergence is never one a backend rounded, the tolerance a solve reaches does not depend on the precision of the backend's vectors: Metal and CUDA, which hold them in binary32, take the same iterations as the CPU. The solves inside the preconditioner run to $10^{-2}$, which is where the least total work lies. A solve that does not reach its tolerance reports a failure and never relaxes the tolerance on its own.

Every solve returns a report: the relative residual, which is the larger of the two shares that the tolerance bounds, the root-mean-square divergence after speed normalization, iteration counts, and `min_gap_voxels`, the narrowest passage measured in voxels. A passage one voxel wide cannot hold a parabolic profile, so a small value marks a result to distrust. A large value does not certify accuracy. Walls that follow the faces between sites are displaced by up to half a grid spacing from the walls they stand for, and narrow or curved features then need a grid-refinement check.

A backend keeps what it holds of a system's operator between solves of that operator: the masks, the hierarchies and the vectors of its solves. The solves of a port basis and the passes of a refined solve therefore prepare it once. On Metal an outer iteration is one command, and on CUDA one run of launches: the inner solves keep their step lengths and direction weights on the device and stop themselves, and the projections of the Arnoldi step are chained after them, so the host waits once an iteration. A kernel that passes over a solve's vectors also leaves the partial sums of the dot product the solve needs next: the operator leaves those of its curvature, the step those of the residual, and the last sweep of the multigrid cycle those of the residual with what preconditions it. A multigrid level takes its two sweeps from zero in one pass and adds its coarse correction within the first sweep after it, so a cycle passes over a level four times. On a grid of about a thousand sites the CPU backend is still the faster, and from tens of thousands of sites Metal is.

### Walls between sites

A grid can state, for every site, the distance from its center to the nearest wall: positive in fluid and not positive in solid. This is `SignalGridSpec.wall_distance`, and a `Layout` with `resolved_flow` states it from the boxes it is drawn with. The resolved solver then places each wall where that distance, interpolated between the centers of sites, falls to zero, which can be anywhere within a spacing of the faces between solid and fluid sites. Which sites are fluid does not change, so transport, deposition, and the cells read the same grid as before.

The walls enter the solve in two places. In the momentum balance, a face beside a wall holds the wall's zero at the wall's own distance $\theta h$, in place of half a spacing or a whole one, which changes only the face's own coefficient from $2/h^2$ or $1/h^2$ to $1/(\theta h^2)$ and leaves the operator symmetric and positive. A face reaches for a wall up to one and a half spacings away, and a wall nearer than a tenth of a spacing is held at a tenth. In continuity, a face carries the volume that passes between the walls beside it, and not the volume its center's velocity would carry through a whole face. Between the face's center and a wall the velocity falls linearly to zero, and between two walls it is a parabola. The face carries what that profile carries from the wall to halfway toward the next face that carries flow, so every part of the gap between two walls belongs to one face. For one wall at $\theta h$ this is the factor $(\theta + \tfrac12)^2 / (2\theta)$ on the face's velocity, which is one for a wall half a spacing away. A face with walls along both of its other axes takes the product of the two factors.

The velocity field a solve returns holds what each face carries through a whole face of the grid, which is the quantity that conserves solute. Beside a wall between sites it differs from the velocity at the face's center by the factor above, and it equals that velocity everywhere else.

With stated walls, the conductance of a plane channel whose walls fall between sites, the conductance of a round pipe, and the pressure lost past a round pillar all converge at second order, where walls on the faces between sites give errors of several percent that do not fall steadily. The velocity at the few faces nearest a curved or slanted wall converges at first order: a wall that cuts a site diagonally passes fluid between two faces that the grid does not join, and the solve carries that volume through the nearest face it does join. Quantities summed over a section or a surface do not show this, and values at single sites beside such a wall do.

## Pressure and wall shear

Every solve takes the fluid's viscosity and returns the pressure at each site beside the velocity. With lengths in micrometers and the viscosity in pN·T/µm², for a model time unit T, pressures are in pascals, because one pascal is one piconewton per square micrometer. A pressure port states its pressure in pascals, and each port of a solved field reports the pressure held outside it.

The two solvers take pressure from different balances. The resolved solver balances the pressure gradient against viscous stress on the grid. The shallow solver gives each column the mobility of flow between parallel plates, $H^2 / (12\mu)$ for gap height $H$ and viscosity $\mu$, so its pressures are those of a gap whose floor and roof carry all the resistance.

`Model.wall_shear_stress` returns the largest shear stress that a wall exerts on the fluid of each site, in pascals, from the flow the model last solved. A wall is a solid neighbor or a closed side of the grid. The velocity along a wall is taken at the site's center and falls to zero at the wall, half a grid spacing away, which is the stress the resolved momentum balance exerts through its no-slip condition. The wall stresses of a resolved field therefore balance its pressure forces exactly on the grid, and in plane Poiseuille flow they differ from the analytic $6\mu\bar u/H$ by a relative $2h^2/H^2$ at spacing $h$. On a grid that states its [distance from its walls](#walls-between-sites), as a `Layout` with resolved flow does, a solid neighbor's wall stands at the stated distance from the site's center, in any direction, and the whole velocity at the center falls to zero over it. In a round pipe 32 sites across, the mean of that stress over the sites beside the wall is within 5% of the exact value.

The stress is computed on the host from the solved field, whichever backend solved it, because it is read between steps and no step depends on it. It needs a resolved field. A field from the shallow solver carries one mean speed for each column and no profile across the gap, so the model refuses to report a wall shear for it: the floor and roof of a shallow column bear the parallel-plate value $6\mu\bar u/H$. [`examples/wall_shear.py`](../../examples/wall_shear.py) reads the stress on the floor of a channel with a throat.

## Choosing a solver

Both solvers compute the steady flow of a fluid without inertia, take the same ports, drag and parameters, produce the same kind of velocity field and report, and run natively on CPU, Metal, and CUDA. `Simulation.solve_flow` takes the solver as a parameter. A device uses the shallow solver unless told otherwise; `Layout(resolved_flow=True)` selects the resolved solver for a device with ports. The [devices guide](../guides/devices-and-flow.md) shows both in use.

| | Shallow | Resolved |
| --- | --- | --- |
| Unknowns | One pressure per fluid column, or per voxel where the depth changes or cells act | Velocity on every face, pressure in every voxel |
| Suited to | Shallow channels and traps; nutrient delivery and flux routing around obstacles | Velocity profiles, wall shear, and three-dimensional obstructions |
| Geometry | Contiguous columns above a common floor | Any voxel mask whose passages the grid resolves |
| Force from cells | As the mobility and a body force of every voxel | In the momentum equation of every face |
| Main limit | No in-plane viscous stress, no profile across the gap | Accuracy depends on voxels per gap; costlier |

## How flow moves cells

The fluid drags on every cell with mechanics, and where the device has a velocity field that drag carries the cells. A cell feels the mean of the velocity around its center, weighted by a tent that falls along each axis to zero $\tfrac{5}{2}$ of the cell's radius away, and its axis turns with the difference between such means one radius to either side. The rotation follows Jeffery's equation for a spheroid of the same aspect ratio. For unit axis $\mathbf{p}$, strain rate $E = \tfrac{1}{2}(\nabla\mathbf{u} + \nabla\mathbf{u}^{\mathsf T})$, and rotation rate $\Omega = \tfrac{1}{2}(\nabla\mathbf{u} - \nabla\mathbf{u}^{\mathsf T})$,

$$
\frac{d\mathbf{p}}{dt} = \Omega\,\mathbf{p} + \lambda \left( E\,\mathbf{p} - (\mathbf{p} \cdot E\,\mathbf{p})\,\mathbf{p} \right), \qquad \lambda = \frac{a^2 - 1}{a^2 + 1},
$$

where $a$ is the cell's full length divided by its diameter. A sphere has $\lambda = 0$ and rotates rigidly with the fluid, and an elongated rod tumbles in shear.

That velocity and rotation are what the fluid would give a cell that nothing else resists. [Mechanics](mechanics.md#what-resists-a-cell) describes how the fluid's drag, the friction of a surface, and the forces of contact together set the motion a cell takes, and the force the fluid exerts on a cell that is held back. A fixed cell does not move, and the fluid that passes it still drags on it.

Within a model step the fluid's share of the motion enters the [contact solve](mechanics.md) as the known velocity of each cell. The step's substeps move a cell at most a quarter of the grid spacing and turn it at most half a radian, and the fluid and the contacts are combined by first-order splitting, so the outer timestep still needs a convergence check.

The mean leaves out walls and what lies beyond the lattice. It is needed because the shallow flow has no bound at the corner of a wall, where a velocity read at a point would rise with every refinement of the grid. Beside a wall that fluid sticks to, the mean reaches only into the faster side, so a cell resting on a floor under a shear is carried at 1.33 times the velocity at its center and turned by 0.60 times the shear. [ADR 0021](../development/decisions/0021-flow-drift.md) gives the weights. A cell pushed into a wall loses touch with the flow by degrees, wholly at one radius deep, as it does with [signals](transport.md). The drag is that of an isolated spheroid in unbounded fluid. Wall torques, lubrication between a cell and a wall, and the flow each cell induces around itself are outside the model.

## What the benchmarks establish

[`scripts/run_flow_benchmarks.py`](../../scripts/run_flow_benchmarks.py) compares both solvers with analytic solutions:

```console
uv run python scripts/run_flow_benchmarks.py --backend cpu
uv run python scripts/run_flow_benchmarks.py --backend cpu --fine
```

The suite measures convergence of the resolved solver to the plane-Poiseuille profile and a two-layer Brinkman profile, its peak-to-mean ratio in a square duct, the shallow solver's cubic partition of flux between unequal depths, and agreement between the two solvers in a thin-gap regime that both describe. These results show that each solver discretizes its own equations correctly on aligned planar walls. Three more cases hold the resolved solver to walls between sites: a plane channel whose walls fall between sites and a round pipe, each against its exact conductance, and the pressure lost past a round pillar against a grid four times finer, each with its observed order of convergence.


Properties of the discrete equations, such as the existence and uniqueness of a flow, are studied separately in [the Lean formalization](formalization.md), which also works out small examples exactly to test the kernels against.

The benchmarks do not show that either set of equations describes a particular device. Convergence on walls between sites needs a grid that states its distance from them, and the drag closures remain uncalibrated. To compare a model with an experiment, supply measured geometry and boundary conditions, then refine the grid until the compared quantity stops changing.

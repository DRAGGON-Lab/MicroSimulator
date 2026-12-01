# Flow

A microfluidic device is defined as much by its flow as by its walls: flow delivers nutrient, carries signal away, and sweeps cells toward the outlet. This page describes how the engine represents a velocity field, the two solvers that produce one, how the field moves cells, and what the analytic benchmarks do and do not establish. Read it before relying on a flow result quantitatively, because each solver has a regime in which it is accurate and a regime in which it is only suggestive.

## The velocity field

Everything that uses flow reads one object, the velocity field of the signal grid. The field stores the normal component of velocity on every face of the lattice, in three binary32 arrays, one for the faces perpendicular to each axis. A voxel at index $(x, y, z)$ reads its lower $x$ face at index $x$ and its upper face at $x + 1$, and likewise on the other axes. Every signal on the grid shares the same field.

The velocity lives on faces because that is what conservative transport needs. Solute moves between two voxels through the face they share, so a single velocity per face gives one flux that leaves one voxel and enters the other. A field stored at voxel centers would let the two sides disagree and create or destroy solute wherever the flow varies. [Transport](transport.md) describes the advection scheme that reads these faces.

A valid field respects the geometry. A face that transport treats as closed carries zero velocity: a face on a no-flux exterior boundary, and a face with solid on either side. On a periodic axis the two exterior layers are the same physical face and hold equal values. A face on a fixed boundary may carry flow, and it then acts as an inlet or an outlet: inflow brings in the boundary's reservoir concentration, and outflow carries interior solute away.

The engine does not check the divergence of a field. A divergence-free field conserves solute, and a field with local divergence behaves as local sources and sinks. Devices take their fields from the two solvers below, both of which are divergence-free to solver tolerance. The field is simulation state, so a checkpoint records it exactly.

## Shallow flow

The shallow solver treats the device as a thin gap of varying height and solves for one pressure per column of fluid. For gap height $H$ and depth-averaged mobility $m$, the depth-integrated flux $\mathbf{q}$ and pressure $p$ satisfy

$$
\nabla_{xy} \cdot \mathbf{q} = 0, \qquad \mathbf{q} = -H\, m\, \nabla_{xy}\, p .
$$

The default mobility is proportional to $H^2$, which gives the cubic conductance $H^3$ of a thin gap. Conductance between two columns is the harmonic mean of theirs, so a shallow column limits the flux as a resistor in series does. This is a lubrication closure. It averages across the gap and omits in-plane viscous stresses, so it is accurate where the gap is shallow and the geometry varies slowly, and it does not resolve wall shear.

The solver accepts geometry it can describe as columns: contiguous fluid above a common planar floor. It rejects overhangs, vertically disconnected channels, mobility that varies through the depth, periodic boundaries, and an inlet with no fluid path to an outlet. Those cases need the resolved solver. The height $H$ is the staircase height of the voxel mask, so a result near a sharp change in depth should be checked against a finer grid.

### Inlets and outlets

A flow is driven in one of two ways. A single-axis solve opens the whole lower face of one axis as the inlet and the whole upper face as the outlet, and scales the field to a stated mean inlet speed. A port solve opens rectangles of boundary sites instead. Each port spans the full depth of the fluid behind it and either carries a stated mean speed, positive into the grid, or holds a stated pressure. At least one port holds a pressure, and the face is closed to flow outside its ports.

Port fluxes are linear in port pressures, and the port solve uses that. It solves once for each speed port held alone at unit pressure, finds the pressures that deliver the stated speeds from a small dense system, and returns that combination of the solved fields. The result reports each port's pressure, flux, and mean speed. The combination conserves volume as each solve does.

Each pressure system is solved by Jacobi-preconditioned conjugate gradient on the selected backend, with a default residual tolerance of $10^{-6}$. The pressure residual is a convergence measure for the linear solve. It is not a bound on the relative error of the flux.

### From fluxes to a field

The solver produces one horizontal flux per column face, and transport needs a velocity on every lattice face. The solver distributes each flux uniformly over the open depth that two neighboring columns share. Where the depth changes, fluid must redistribute vertically, so the solver reconstructs a vertical flux in each column that balances the horizontal ones and keeps the floor and roof closed.

The reconstructed field conserves volume to the accuracy of the pressure solve and binary32 arithmetic, which is the property transport depends on. It is a conservative lift of a depth-averaged result and carries no parabolic profile across the gap and no resolved vertical motion.

### Drag from cells

Packed cells resist flow, and the shallow solver models this by lowering mobility where biomass is dense. Each cell's biomass, defined in [Growth](growth.md), is spread over the grid with a tent-shaped kernel of fixed physical radius, 4 length units by default. Because the radius is physical, the deposit does not sharpen as the grid is refined. Near walls the kernel is restricted to connected fluid and renormalized, so the deposit conserves biomass.

The solver depth-averages this density and passes it through an empirical Kozeny-Carman resistance law, with the volume fraction capped at `max_volume_fraction` inside the law. Both the drag coefficient and the averaging radius are model parameters that need calibration against an experiment. The closure stands for a porous region of biomass and does not resolve individual rods or the gaps between them.

By default the biomass is treated as stationary. `FlowFeedback(moving_biomass=True)` uses the velocity of the cells instead, so that fluid is dragged toward the biomass velocity. With empty-device mobility $b$, drag $d$, fluid velocity $\mathbf{u}$, and depth-averaged biomass velocity $\mathbf{V}$, the momentum balance is

$$
\frac{\mathbf{u}}{b} = -\nabla p + d\,(\mathbf{V} - \mathbf{u}),
$$

which gives an effective mobility $m = b / (1 + b\,d)$ and an integrated flux $\mathbf{q} = H\, m\, (-\nabla p + d\,\mathbf{V})$. Cells at rest recover the stationary model, and cells that translate with a uniform flow exert no drag. A rod stalled by its neighbors therefore resists the passing medium, and a rod pushed through the medium drives it locally. `fixed_cells_only` limits the resistance to fixed cells, which suits an attached population.

### Solving again as cells move

A model built with `resolving_flow_every(n, feedback)` solves the flow again at the end of every $n$th step, from the cell velocities that step's contact solve returned. The field then holds until the next solve. The coupling between cells and flow is therefore lagged by up to $n$ steps, and the interval, the kernel radius, and the drag law together set its accuracy. A study that depends on this coupling should confirm that its measured quantity is insensitive to the interval.

## Resolved flow

The resolved solver computes the velocity on every face and the pressure in every voxel. With viscosity $\mu$, velocity $\mathbf{v}$, pressure $p$, and inverse permeability $d$ in units of inverse length squared, it solves the Stokes-Brinkman equations

$$
\mu \nabla^2 \mathbf{v} - \mu\, d\, \mathbf{v} - \nabla p = 0, \qquad \nabla \cdot \mathbf{v} = 0 .
$$

Walls are no-slip and follow the boundaries of solid voxels. Stationary biomass can contribute to $d$ through the same smoothed density the shallow solver uses, with the same need for calibration. The term describes a fixed porous region and does not apply to freely moving cells.

Flow is driven as in the shallow solver. A single-axis solve prescribes pressure on the two faces of the flow axis and scales the solution to the stated mean inlet speed; because the inlet velocity has zero normal gradient, a developing inlet profile needs upstream padding. A port solve opens rectangles on any face with stated speeds or pressures, and every other exterior face is a no-slip wall. The profile across a speed port is whatever the geometry behind it produces.

The coupled system is solved by flexible GMRES with a restart length of 40. A conjugate-gradient momentum solve and a diagonal pressure approximation act only as a preconditioner, so an inexact inner solve affects speed and leaves the converged field unchanged. Convergence is judged on a freshly computed residual of the original equations. The default tolerances are $10^{-6}$. On a fine grid, binary32 second differences can make that unattainable, and the solver then reports a failure and never relaxes the tolerance on its own; request a looser one explicitly, as the fine Brinkman benchmark does with $10^{-5}$.

Every solve returns a report: the block and momentum residuals, the root-mean-square divergence after speed normalization, iteration counts, and `min_gap_voxels`, the narrowest passage measured in voxels. A passage one voxel wide cannot hold a parabolic profile, so a small value marks a result to distrust. A large value does not certify accuracy. Wall positions are displaced by up to half a grid spacing by the staircase geometry, and narrow or curved features need a grid-refinement check.

## Pressure and wall shear

Every solve takes the fluid's viscosity and returns the pressure at each site beside the velocity. With lengths in micrometers and the viscosity in pN·T/µm², for a model time unit T, pressures are in pascals, because one pascal is one piconewton per square micrometer. A pressure port states its pressure in pascals, and each port of a solved field reports the pressure held outside it.

The two solvers take pressure from different balances. The resolved solver balances the pressure gradient against viscous stress on the grid. The shallow solver gives each column the mobility of flow between parallel plates, $H^2 / (12\mu)$ for gap height $H$ and viscosity $\mu$, so its pressures are those of a gap whose floor and roof carry all the resistance.

`Simulation.wall_shear_stress` returns the largest shear stress that a wall exerts on the fluid of each site, from a grid's velocity field. A wall is a solid neighbor or a closed exterior face. The velocity along a wall is taken at the site's center and falls to zero at the wall, half a grid spacing away, which is the stress the resolved momentum balance exerts through its no-slip condition. The wall stresses of a resolved field therefore balance its pressure forces exactly on the grid, and in plane Poiseuille flow they differ from the analytic $6\mu\bar u/H$ by a relative $2h^2/H^2$ at spacing $h$. A field from the shallow solver carries no profile across the gap, so its wall shear has to come from the parallel-plate value $6\mu\bar u/H$ of each column.

## Choosing a solver

Both solvers compute steady, inertia-free flow, produce the same kind of velocity field, and run natively on CPU, Metal, and CUDA. A device uses the shallow solver unless told otherwise; `Layout(resolved_flow=True)` selects the resolved solver for a device with ports. The [devices guide](../guides/devices-and-flow.md) shows both in use.

| | Shallow | Resolved |
| --- | --- | --- |
| Unknowns | One pressure per fluid column | Velocity on every face, pressure in every voxel |
| Suited to | Shallow channels and traps; nutrient delivery and flux routing around obstacles | Velocity profiles, wall shear, and three-dimensional obstructions |
| Geometry | Contiguous columns above a common floor | Any voxel mask whose passages the grid resolves |
| Drag from cells | Stationary or moving biomass | Stationary biomass only |
| Main limit | No in-plane viscous stress, no profile across the gap | Accuracy depends on voxels per gap; costlier |

## How flow moves cells

The fluid drags on every cell with mechanics, and where the device has a velocity field that drag carries the cells. The fluid velocity at a cell is the field interpolated at its center, and its axis turns with the local velocity gradient. The rotation follows Jeffery's equation for a spheroid of the same aspect ratio. For unit axis $\mathbf{p}$, strain rate $E = \tfrac{1}{2}(\nabla\mathbf{u} + \nabla\mathbf{u}^{\mathsf T})$, and rotation rate $\Omega = \tfrac{1}{2}(\nabla\mathbf{u} - \nabla\mathbf{u}^{\mathsf T})$,

$$
\frac{d\mathbf{p}}{dt} = \Omega\,\mathbf{p} + \lambda \left( E\,\mathbf{p} - (\mathbf{p} \cdot E\,\mathbf{p})\,\mathbf{p} \right), \qquad \lambda = \frac{a^2 - 1}{a^2 + 1},
$$

where $a$ is the cell's full length divided by its diameter. A sphere has $\lambda = 0$ and rotates rigidly with the fluid, and an elongated rod tumbles in shear.

That velocity and rotation are what the fluid would give a cell that nothing else resists. [Mechanics](mechanics.md#what-resists-a-cell) describes how the fluid's drag, the friction of a surface, and the forces of contact together set the motion a cell takes, and the force the fluid exerts on a cell that is held back. A fixed cell does not move, and the fluid that passes it still drags on it.

The fluid's motion is integrated by a midpoint step with internal substeps that limit translation to a quarter of the grid spacing and rotation to `max_rotation_radians` per substep. The rotation limit controls integration accuracy and leaves the motion law unchanged. Within a model step the fluid's share of the motion enters the [contact solve](mechanics.md) as the known velocity of each cell, and the two are combined by first-order splitting, so the outer timestep still needs a convergence check.

The velocity and its gradient come from a trilinear interpolation of the grid field, which is clamped at the lattice edge and zero inside solid, so rotation near a wall is an interpolation estimate that improves with refinement. The drag is that of an isolated spheroid in unbounded fluid, scaled by the model's drag factor. Wall torques, lubrication between a cell and a wall, and the flow each cell induces around itself are outside the model.

## What the benchmarks establish

[`scripts/run_flow_benchmarks.py`](../../scripts/run_flow_benchmarks.py) compares both solvers with analytic solutions:

```console
uv run python scripts/run_flow_benchmarks.py --backend cpu
uv run python scripts/run_flow_benchmarks.py --backend cpu --fine
```

The suite measures convergence of the resolved solver to the plane-Poiseuille profile and a two-layer Brinkman profile, its peak-to-mean ratio in a square duct, the shallow solver's cubic partition of flux between unequal depths, and agreement between the two solvers in a thin-gap regime that both describe. These results show that each solver discretizes its own equations correctly on aligned planar walls. The contributor [testing policy](../development/validation.md) describes how the same checks run on each backend.

The benchmarks do not show that either set of equations describes a particular device. Convergence on planar walls does not carry over to curved obstacles, and the drag closures remain uncalibrated. To compare a model with an experiment, supply measured geometry and boundary conditions, then refine the grid until the compared quantity stops changing.

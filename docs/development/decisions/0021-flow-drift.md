# ADR 0021: finite-aspect flow drift

- Status: accepted; drift is part of a step and has no call of its own
- Date: 2026-08-16
- Amended: 2026-12-25

## Decision

`Simulation.apply_flow_drift(dt, integration)` translates each non-fixed cell at the mean velocity of the fluid around its center. Its direction p follows the equivalent-spheroid Jeffery equation `dp/dt = Omega p + lambda (E p - (p.Ep)p)`, where `E = (grad(u) + grad(u)^T)/2`, `Omega = (grad(u) - grad(u)^T)/2`, `a = (length + 2 radius)/(2 radius)`, and `lambda = (a² - 1)/(a² + 1)`. This retains rigid-body rotation for a sphere and finite-aspect tumbling in shear. A capsule is approximated by a spheroid with the same aspect ratio; the equation is not an exact capsule hydrodynamic solution. See [Jeffery (1922)](https://doi.org/10.1098/rspa.1922.0078) and the zero-inertia equation in [Einarsson et al. (2015)](https://arxiv.org/abs/1504.02849).

### What a cell feels of the flow

A cell of radius `r` feels the mean of the velocity around its center, weighted by a tent: the product over the axes of `max(0, 1 - |x_i - c_i| / R)`, with `R = 5/2 r`. Walls and what lies outside the lattice are left out, and the rest of the weights are divided by their sum. The velocity gradient along an axis is the difference between the means about the two places one radius to either side of the center, over the distance `2r` between them. The mean and the gradient are multiplied by how much the cell is in touch with the fluid, which falls in a straight line from one where its center is outside the walls to zero one radius deep in them.

A velocity at a point would not do. The shallow flow grows without bound towards the corner of a wall, so the velocity that a grid gives there rises with every refinement: just off the corner of a pillar 20 µm wide in a stream of speed 1 it is 1.6, 2.0, 2.6, and 3.5 for sites 1, 0.5, 0.25, and 0.125 µm apart. The mean has a limit. A cell of radius 0.5 µm that touches the corner reads 1.57, 1.67, and 1.70 for the first three of these.

`5/2` is a choice. The reach has to be more than two radii, because the center of a cell may lie one radius deep in a wall and the place beside it another radius deeper, and the mean there still needs fluid. It is little more than that, so that the mean blurs the flow little. The same reach is that of the kernel through which a cell reads signals in the [coupled model](../../../lean/MicroSimulator/Document/Meaning/Basic.lean). The tent is centered on the cell and does not follow its length.

On the grid the velocity at a site is the mean of its opposing faces, and it is interpolated linearly between sites. The weight of a site is the integral of the tent times the site's share of the interpolation, which is exact along each axis by Simpson's rule ([`Sampling`](../../../lean/MicroSimulator/Flow/Drift/Sampling.lean)). A velocity that is linear in space is therefore felt as it is on any lattice, coarse or fine, wherever the tents reach no wall. A difference between two means that is within the rounding of binary32 is taken as zero, so that a flow that is the same at every depth does not tip a cell out of its plane.

Beside a wall that the fluid slips along, as in the shallow flow, the mean is the velocity there. Beside one that it sticks to, as in the resolved flow, the mean reaches into the faster fluid and not into the wall. In a shear over a flat floor, a cell that rests on the floor feels 1.33 times the velocity at its center and 0.60 times the shear, and one whose center is two and a half radii up feels the velocity as it is. Wall hydrodynamic torques, lubrication forces, adhesion, and detachment are not included.

Where the flow answers the cells, the velocity that carries a cell is its mean over `averaging_radius` ([ADR 0036](0036-momentum-exchange.md)), as its force on the fluid is spread. The gradient that turns it is the one described here.

A normalized explicit midpoint step advances position and direction. Internal substeps limit translation to one quarter of the minimum grid spacing and angular displacement to `max_rotation_radians`. The latter bounds each substep, not the total rotation, so tightening it improves integration instead of changing the motion law. Zero retains the explicit option to freeze orientation. Excessive substep counts or invalid geometry reject the operation before any cell is changed. Length and radius remain unchanged, preserving biochemical biomass.

A model built with `Mechanics{.flow_drift = true}` composes drift with contact relaxation and growth by first-order splitting. Drift integration is second order in a smooth fixed velocity field, but this does not make the complete coupled simulation second order. Outer timestep and mechanics convergence still need checking. Fixed cells are the explicit attached population; free-cell washout is kinematic, not a prediction of attachment or detachment thresholds.

Every backend runs the drift natively over committed state ([ADR 0030](0030-provider-interfaces.md)). It works in binary32. `flow_drift` is part of the mechanics that a model's checkpoint records in its definition.

## Validation

Tests cover uniform translation, finite-aspect Jeffery shear including the spherical limit, rigid-rotation convergence, fixed cells, a shear felt exactly on coarse and fine lattices, a velocity without a bound whose mean settles under refinement, cells beside a wall and in it, length conservation, and model checkpoint continuation.

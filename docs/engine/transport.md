# Transport and signals

A signal is a dissolved quantity that lives on a grid: a nutrient fed from an inlet, an autoinducer released by cells, an inducer switched on partway through a run. This page describes how the engine stores signals, how one step moves them by diffusion and flow, how walls shape that movement, and how cells read from and write to the grid. These rules decide what a concentration in a result means and which time step and spacing a model can trust.

## The signal grid

A signal grid is a rectangular lattice of sites with a spacing along each axis. The sites are lattice centers, at `origin + spacing * (x, y, z)`, and each one stands for a voxel of volume $h_x h_y h_z$. An axis of one site is allowed and simply drops out of transport, which is how a model states a problem in two dimensions or one. Every signal on the grid has a level at every site, a non-negative binary32 concentration, and the engine refuses any step that would leave a level negative or non-finite. It never clamps a level to make a step succeed.

Concentration units are the model's own. The grid stores amount per volume, lengths are in the model's length unit, and a diffusion coefficient $D$ has units of length squared per time. Each signal declares its diffusion coefficient. Flow is a velocity stored on every face of the lattice, shared by every signal, which is what a device's flow solve produces; [Flow](flow.md) describes those fields. A grid without one carries nothing by flow.

Each of the six outer faces of the lattice has one boundary kind, fixed when the grid is configured:

- `no_flux` closes the face, so neither diffusion nor flow carries anything across it.
- `fixed` places a reservoir outside the face at a stated concentration per signal.

A reservoir's concentration sits one full spacing beyond the boundary site, at the next lattice center outside the grid, so its distance from the boundary site is the same at every resolution. A fixed face may also carry patches, rectangles of boundary sites with their own reservoir concentrations, which is how several inlets on one face supply different media. Reservoir and patch concentrations can be replaced between steps, so an inlet can change what it feeds during a run. The kind of a face and the rectangles of its patches cannot change.

## The transport equation

For each signal the engine solves a conservative advection-diffusion-reaction equation for the concentration $c$:

$$
\frac{\partial c}{\partial t} = D\,\nabla^2 c - \nabla\cdot(\mathbf{u}\,c) + b - \lambda c + s
$$

Here $\mathbf{u}$ is the fluid velocity, $b$ and $\lambda$ are a source and a first-order loss rate declared per site, and $s$ is the rate at which cells add or remove the signal. Diffusion uses the centered second difference along each axis. Advection is written as a flux through each face, so whatever leaves one site enters its neighbor and the total amount changes only through boundaries, reactions and cells.

### Advection schemes

A grid names one of two advection schemes. The default, `upwind`, takes each face's concentration from the site the flow comes from. It is first order, it never produces a value outside the range of its neighbors, and it adds a numerical diffusion of about $|u|h/2$ for speed $|u|$ and spacing $h$. Where flow runs along a grid axis this is harmless at steady state. Where flow crosses the grid at an angle, as in a bend or a junction, it blends neighboring streams regardless of their real diffusivity.

The second scheme, `van_leer`, adds a limited correction to the upwind flux. For a face with upwind site $c_U$, downwind site $c_D$ and the site two upwind $c_{UU}$, the face concentration becomes

$$
c_f = c_U + \tfrac{1}{2}\,\psi(r)\,(c_D - c_U), \qquad r = \frac{c_U - c_{UU}}{c_D - c_U}, \qquad \psi(r) = \frac{r + |r|}{1 + |r|}
$$

The scheme is second order where the field is smooth, falls back toward upwind at a front, and is exactly upwind at an extremum. A face takes the correction only when all three sites are fluid sites joined by open faces; beside a wall, a closed face or a reservoir it keeps the upwind flux. Because the same three sites decide the flux from either side of a face, transport stays conservative. Choose `van_leer` when the question is how far two liquids have mixed, and still put several sites across the narrowest stream, since no scheme resolves a stream thinner than a site.

### Time integration

Every step is backward Euler. It solves $c^{n+1} - \Delta t\,(T + R)(c^{n+1}) = c^n + \Delta t\,s$, where $T$ is the transport operator with its reservoirs, $R$ the affine reaction, and $s$ the rate at which cells add to each site. With upwind advection the system matrix has a positive diagonal and non-positive off-diagonal entries, so a non-negative right-hand side gives a non-negative field, to solver tolerance, at any step size and any loss rate. There is no stability bound to check. The step is first order in time and damps fast transients: it adds a numerical diffusion of about $u^2 \Delta t / 2$ along a flow of speed $u$, so a run that reports how far a pulse has spread should keep $u \Delta t$ well below the spacing.

### The implicit solve

The unknown of the solve is the change $\delta = c^{n+1} - c^n$, and its right-hand side is what the step does to the levels it starts from, $\Delta t\,((T + R)(c^n) + s)$. Those rates are sums of differences between neighboring levels, so their rounding is in proportion to how much the field varies and not to how high it stands. The change is added to the levels once, at the end. A cell's release of a trace signal is therefore resolved as well over a background of 10 as over none, and a signal at $10^{-3}$ is solved beside a nutrient at 10.

The step solves this system by Jacobi iteration over the transport stencil, from no change. In exact arithmetic the iterates are those of the same iteration on the levels ([`iterate_sweep_add`](../../lean/MicroSimulator/Transport/Scheme/Jacobi.lean)). The iteration stops when the largest residual $\rho$ of the equation at any site satisfies

$$
\rho \le \max\!\left(\tau\,\Delta t,\ \epsilon\,\max|\text{rhs}|\,\sigma\right)
$$

where $\tau$ is the tolerance, $\epsilon$ is binary32 rounding, and $\sigma$ is the largest diagonal entry of the implicit operator. The tolerance is a rate, in concentration per unit of the model's time. It bounds how fast the field at a site may drift from the solution of its equation, so what the solves of a run leave adds up to at most $\tau$ times the length of the run, however many steps the run takes. Because the test holds at every site and not in the mean, a tolerance also means the same on a coarse grid and on a fine one. A run whose step and spacing are made smaller together therefore approaches the solution of the model as far as the tolerance allows, and lowering the tolerance with them removes this limit ([`solved_of_abs_residual_le`](../../lean/MicroSimulator/Convergence/Record.lean)). The default is $\tau = 10^{-6}$ with a limit of 10,000 sweeps.

The $\epsilon$ term is the floor below which a binary32 residual is rounding noise, and a tolerance under it is raised to it. Here rhs is the right-hand side for the change, so the floor falls with the change and not with the field. Rounding in the sweeps can also hold the residual somewhat above that floor. A solve whose residual has reached no new minimum for 64 sweeps has therefore converged too if it is within four floors, or within $4\epsilon$ times the largest level. The second case is for `van_leer`, whose limiter reads the slopes of the levels. Near a steady state these stay while the change goes to zero, and so does their rounding. An error of that size is no more than a few steps leave as they add their changes to the levels.

The test covers all signals of the grid with one tolerance. A model with a signal whose levels change by little more than $\tau$ in a unit of time needs a smaller tolerance to resolve it. What remains of rounding is the storage of the levels: a step cannot move a level by less than its own binary32 resolution, about $10^{-7}$ of its size.

A solve that reaches the sweep limit or produces a non-finite residual fails the step; an unconverged field is never committed. Every successful step reports its sweep count and final residual. Under `van_leer` the correction makes the system nonlinear, so each sweep moves halfway to its Jacobi update. That iteration settles in a few tens of sweeps while one step carries the fastest fluid across about six sites or fewer, slows beyond that, and fails near thirty, at which point the report says to shorten the step. The limiter reads the slopes of $c^n + \delta$ as sums of the differences of each. Levels that fall below zero by rounding alone, within sixteen units of binary32 rounding of the field's largest level, are set to zero under either scheme; any other negative level is refused.

## Walls and fluid sites

A grid may carry an obstacle mask that marks each site as fluid or solid, shared by every signal. A device builds the mask from the same description that gives cells their walls, so chemistry and mechanics respect the same geometry. A solid site holds no concentration and has no dynamics: its level and reaction coefficients are zero, and a source placed there is ignored.

Every face between a fluid site and a solid site is closed, exactly as a `no_flux` boundary is. A signal therefore leaves a trap through its opening and nowhere else. The mask is a staircase at the grid's resolution, so the shape of a curved or slanted wall converges only as the spacing is refined.

Transport visits only the fluid sites. The engine derives a list of them, with the operator's diagonal, whenever the grid's specification changes, and each backend runs its rates, sweeps and residuals over that list. The cost of a step follows the fluid volume and not the bounding box, which matters on a chip that is mostly wall. Arrays remain dense, one value per site, so levels, checkpoints and scenes are indexed the same way with or without a mask.

## Reactions on the grid

Some reactions belong to a region of the device and not to any cell: a signal that decays everywhere, a nutrient held near a target inside a chamber. The grid expresses these as one affine reaction field, a source $b_i \ge 0$ and a loss rate $\lambda_i \ge 0$ at every site $i$ for every signal, contributing

$$
R(c)_i = b_i - \lambda_i c_i
$$

A relaxation toward a target, $k\,(c^\ast - c)$, is the source $k c^\ast$ with the loss $k$. Model code may build the two arrays from boxes, half-spaces or any other predicate, but the engine receives only the coefficients. The step puts the loss on the diagonal, so it stays positive at any stiffness.

The form is deliberately narrow. It does not express reactions between signals, nonlinear kinetics, or coefficients that depend on time, and it runs no model code during a step. A model can replace the whole field between steps, which lets a cell-dependent sink act as an implicit loss; the coefficients are then frozen within each step, so the interval between replacements is a splitting error that the model must test for convergence.

## How cells read and write the grid

A cell exchanges with the sites around its center, weighted by a tent-shaped kernel of fixed physical size: a product of one tent per axis, integrated over each site's voxel. The tent's radius is 2.5 times the cell's radius. At that size, a cell that takes up everything it meets draws a diffusing signal down as a rod four times as long as it is wide does. Because the size is physical, a cell meets the same medium however fine the grid is, and its uptake settles as the grid is refined. Along an axis where the spacing is larger than the tent's radius, the spacing is the radius, because a grid cannot resolve less. The weights sum to one, and a uniform gradient is read exactly on a grid that coarse.

Sampling a signal is the weighted sum of the levels. What a cell releases goes to the sites by the same weights. What a cell takes comes from each site in proportion to its weight and to the level it holds, so an empty site is asked for nothing and the sites near a cell are drawn down by a common fraction. Either way the grid's change is exactly the cell's amount. A cell outside the lattice is a model error, reported before the step changes anything.

Units make the exchange conservative. A cell's signal output is an amount per time, and a site with weight $w$ receives the concentration rate $w J / V$ for a release $J$ and voxel volume $V$, or $w J c / (\bar c V)$ for an uptake, with $c$ the site's level and $\bar c$ what the cell samples. The amount a cell releases or takes up therefore equals the amount the grid gains or loses. Intracellular species are concentrations with their own dilution rule, described in [Growth and chemistry](growth.md).

Beside a wall, the weights at solid sites are dropped and the rest renormalized, so everything a cell deposits lands in fluid. Every fluid site within the tent has its weight, whether or not a wall stands between it and the cell. A wall therefore keeps the cells on one side of it from the medium on the other only if it is thicker than their tents reach, which is 2.5 cell radii, or 1.25 µm for a cell half a micrometer in radius. Leaving out the fluid behind a thinner wall would make a cell's reach jump at the end of the wall, where the fluid behind it comes into view all at once, and a model with such a jump need not have a solution that depends continuously on where its cells start. Renormalizing shifts what a cell reads slightly toward the fluid, an effect confined to one tent radius of a wall.

Contact gives a little, so a crowd can press the center of a cell into a wall that blocks signals. Such a cell loses touch with the fluid by degrees. What it senses and what it releases are multiplied by the share

$$
e = \max\!\left(0,\; 1 - \frac{\delta}{r}\right)
$$

for a cell of radius $r$ whose center lies $\delta$ deep in the wall, which is its distance from the nearest fluid. What it takes up follows from what it senses, and the share does not enter it a second time. Walls that overlap or share a face count as one, so a center on the seam between two blocks is as deep as their joint surface is far. A cell that rests against the wall, or is pushed no more than its radius into it, has its center in the fluid and keeps the whole of its exchange. One whose center lies a radius deep, with its whole width in the wall, has none, and it regains its share as it is pushed out. The reason for the line is mathematical: with it, a small change in where a cell lies makes a small change in what it takes up, which a sudden cut would not. How a real cell trades with its medium under such a press is not known here. The depth is measured from the shapes of the walls themselves, boxes and cylinders, because the solid sites of a coarse grid overhang it by up to half a voxel. Where the tent of a cell in touch with the fluid covers no fluid site, which such an overhang allows, the cell reads and feeds the grid about the nearest fluid site within its radius and one voxel. What a cell breaks down through `degrades`, and the volume by which it slows diffusion, fade in the same way, over two fifths of the radius that they are spread over. A step reports how many centers lie in such walls as `cells_in_walls`, and a count that stays high says that the contacts are too soft or the crowd too tight for the walls to hold it.

Within a step, cells and the grid advance together from the same old field. The engine first grows the cells and dilutes their species, then samples the old field at the cells' positions, evaluates each strain's rates from the diluted species and sampled signals, scatters the signal outputs to the grid, and advances the grid and the species at once. Under the implicit integrators the cell rate stays explicit while transport and the affine reaction are solved implicitly.

An explicit cell sink has a consequence: uptake must be affordable at the chosen step. The cells around a site may together take no more than it holds, because backward Euler cannot make an overdrawn site positive. Growth, species, levels and time are committed as one transaction. If uptake overdraws the field or the solve does not converge, the step fails and the model is left exactly as it was, so growth is never accepted against nutrient that was not there. The remedy is a shorter step.

## Cell-occupied volume

Transport stores concentration per whole non-wall voxel: cells do not displace the medium they sit in. They can slow what diffuses through it. A strain that states `slows_diffusion(d)` says that a signal diffuses inside its cells $d$ times as fast as in the medium, and the engine takes the medium and the cells in a voxel together as one material that diffuses

$$
g = \frac{1 - 2S}{1 + S}, \qquad S = \sum_k \frac{1 - d_k}{2 + d_k}\,\phi_k
$$

times as fast as the medium, where $\phi_k$ is the share of the voxel that the cells of strain $k$ fill. This is Maxwell's result for a dilute suspension of spheres, and for particles that nothing enters it is $(1-\phi)/(1+\phi/2)$. It is exact where a voxel is empty and where one kind of cell fills it. Cells that overlap, or whose volume is spread over nearby voxels, can add up to more than a voxel holds, and $S$ is then divided by the sum of the $\phi_k$, so $g$ always lies between zero and one.

The factor scales the diffusion coefficient of every signal at its site. A face between two sites takes the harmonic mean of their factors, $2 g_a g_b / (g_a + g_b)$, which is what two half spacings in series conduct, and a face to a reservoir takes the factor of its site. Both sides of a face use the same number, so transport stays conservative. The flow's advection is not changed. The volume fractions come from the same deposit as a strain's `degrades` rule, with the radius and the interval that `refreshing_degradation_every` sets, and the factors are frozen between refreshes.

Cells packed tightly enough close their sites when $d$ is zero. A signal that those cells also take up is then not resupplied, and an uptake that was affordable in open medium can overdraw the site and fail the step. Small molecules such as oxygen and glucose do enter biofilms, so a positive $d$ is the usual choice.

## What crosses the boundaries

Every step reports the amount of each signal that entered the grid through its boundaries, as `boundary_amounts` in the step's solve report. An amount is a concentration times a volume, and it is negative where the signal left. The amounts are kept by region: for each face in the order x lower, x upper, y lower, y upper, z lower, z upper, the face outside its patches and then each of its patches. `signal_boundary_region_offsets` gives where each face's regions begin.

Each exterior face of a fixed boundary carries the diffusive flux toward or from its reservoir and the advective flux of the face's velocity, which brings in the reservoir's concentration or carries out the site's. The report evaluates both from the levels after the step, as the step itself does. Summed over the regions, they equal the change in the grid's contents less what reactions and cells added, to the tolerance of the step's solve. The sum is computed in binary64 from the levels each backend returns, so it is the same calculation on every backend.

## Reservoirs

A port of a layout can open onto a reservoir: a well-mixed volume $V$ of liquid outside the device. The reservoir's concentrations are the boundary values of its ports, whichever way they flow, so a port that carries liquid out returns it to the reservoir and a port that carries liquid in takes the reservoir's composition.

After each step a reservoir takes what the step's transport reports for its ports. With $\Phi$ the amount of a signal its ports carried into the device, $Q_f$ and $c_f$ the flow and concentration of its feed, and $Q_p$ the volume its ports draw per unit of time, its concentration $c$ becomes

$$
c \leftarrow \left(c + \frac{\Delta t\,Q_f\,c_f - \Phi}{V}\right) e^{-(Q_f - Q_p)\,\Delta t / V} .
$$

The exponential is the overflow, which carries off at the reservoir's composition whatever the feed and the ports bring in beyond its volume, so the volume holds. A step in which the ports draw more than the feed and the other ports bring in is refused before anything advances, and so is one that could take more than half of what a reservoir holds, so a concentration never falls below zero. What a step could take counts every face of a port through which liquid runs inward, also where as much runs out through the rest of the port, and what diffuses in at a concentration of zero in the device. $\Phi$ is the same amount the grid gained or lost through those ports, so a device and a reservoir it recirculates through keep their total of every signal to the tolerance of the transport solve. The reservoir's change follows the step that produced it, so it is first order in the time step, and a reservoir small enough to turn over within a step needs a shorter one. A supply that nothing depletes is a port that states its media, not a reservoir.

Reservoir concentrations are part of a model's state. A checkpoint records them, and each step reports them.

## What is verified

Tests compare closed-face stencils with hand calculations, check conservation and positivity on masked and patched grids, measure refinement toward analytic advection-diffusion solutions, and compare every backend with the CPU reference for each scheme. [Testing and validation](../development/validation.md) describes the test layers, and the [numerical contract](numerics.md) states what agrees exactly and what agrees to tolerance across backends.

Five tests measure how much mixing the schemes add to what the fluid's diffusivity gives, on every backend. Each is a case with a closed-form answer, and each fails when the measured value leaves the stated band.

| Case | What is measured | `van_leer` | `upwind` |
| --- | --- | --- | --- |
| A pulse carried a unit length down an open channel with no diffusivity | Diffusivity added, in units of $\lvert u\rvert h$ | Below 0.035 at 64 sites and 0.010 at 128 | 0.5 |
| Two streams side by side in a flow along the grid | Diffusivity the interface shows over the fluid's; exponent of its width in distance | Within 3% of one; exponent within 0.01 of $1/2$ | Not asserted |
| Two streams meeting along a diagonal of the grid | Diffusivity the interface shows over the fluid's, at cell Péclet number $\lvert u\rvert h/D$ | Within 2% of one at 4, within 12% at 8 | About 2.4 at 4, which is $1 + 0.35\,\lvert u\rvert h/D$ |
| A pulse between parallel plates at Péclet number 20 | Dispersion over the Taylor-Aris value $D(1 + \mathrm{Pe}^2/210)$ | Within 1% at 8 sites across the gap, 0.5% at 16 | Not asserted; about 43% high at 8 sites |
| Shear flow over a wall that holds the solute at zero | Flux into the wall over the Lévêque solution; exponent of the flux in distance | Within 2% one gap height from the leading edge; exponent within 0.01 of $-1/3$ | Not asserted |

The diagonal case sets how fine a grid must be for a mixing question: with `van_leer`, a spacing of $4D/\lvert u\rvert$ or less keeps the added mixing under 2% where flow crosses the grid at 45 degrees. The wall case places the wall where a fixed boundary holds its value, one spacing from the centre of the first site.

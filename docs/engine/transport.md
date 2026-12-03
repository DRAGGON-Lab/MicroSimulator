# Transport and signals

A signal is a dissolved quantity that lives on a grid: a nutrient fed from an inlet, an autoinducer released by cells, an inducer switched on partway through a run. This page describes how the engine stores signals, how one step moves them by diffusion and flow, how walls shape that movement, and how cells read from and write to the grid. These rules decide what a concentration in a result means and which time step and spacing a model can trust.

## The signal grid

A signal grid is a rectangular lattice of sites with a spacing along each axis. The sites are lattice centers, at `origin + spacing * (x, y, z)`, and each one stands for a voxel of volume $h_x h_y h_z$. An axis of one site is allowed and simply drops out of transport, which is how a model states a problem in two dimensions or one. Every signal on the grid has a level at every site, a non-negative binary32 concentration, and the engine refuses any step that would leave a level negative or non-finite. It never clamps a level to make a step succeed.

Concentration units are the model's own. The grid stores amount per volume, lengths are in the model's length unit, and a diffusion coefficient $D$ has units of length squared per time. Each signal declares its diffusion coefficient. Flow comes either from one constant velocity per signal or from a velocity stored on every face of the lattice, which is what a device's flow solve produces; [Flow](flow.md) describes those fields.

Each of the six outer faces of the lattice has one boundary kind, fixed when the grid is configured:

- `no_flux` closes the face, so neither diffusion nor flow carries anything across it.
- `periodic` wraps the stencil to the opposite face, and must be declared on both faces of an axis.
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

Three integrators are available, and the choice is part of the grid's specification. A device declared through the model API uses backward Euler unless it says otherwise with `integrating`; a `SignalGridSpec` built directly defaults to forward Euler.

Forward Euler evaluates every term from the old field. It is cheap and applies cell sources unconditionally, but it is stable only for small steps. The engine checks the bound before it changes anything and refuses a step that violates it:

$$
\Delta t \left( 2D \sum_a \frac{1}{h_a^2} + \sum_a \frac{|u_a|}{h_a} + \max \lambda \right) \le 1
$$

The sums run over the axes $a$ that have more than one site. Under `van_leer` the advective term counts twice, because a limited face flux can carry up to twice the upwind flux.

Backward Euler solves $c^{n+1} - \Delta t\,(T + R)(c^{n+1}) = c^n + \Delta t\,s$, where $T$ is the transport operator with its reservoirs and $R$ the affine reaction. With upwind advection the system matrix has a positive diagonal and non-positive off-diagonal entries, so a non-negative right-hand side gives a non-negative field, to solver tolerance, at any step size and any loss rate. It is first order in time and damps fast transients, which makes it the robust choice for stiff problems and steady fields.

Crank-Nicolson applies half of $T + R$ at the old time and half at the new, with the cell rate $s$ taken over the full step. It is second order in time and stable for large diffusion steps, but it does not preserve positivity. A step whose result oscillates below zero is refused, so it suits smooth, well-resolved transport.

### The implicit solve

Both implicit integrators solve their linear system by Jacobi iteration over the transport stencil. The iteration stops when the root-mean-square residual $\rho$ of the equation satisfies

$$
\rho \le \max\!\left(\tau_a,\ \epsilon\,\mathrm{rms}(\text{rhs})\,\sigma\right) + \tau_r\,\rho_0
$$

where $\tau_a$ and $\tau_r$ are the absolute and relative tolerances, $\rho_0$ is the residual the step starts with, $\epsilon$ is binary32 rounding, and $\sigma$ is the largest diagonal entry of the implicit operator. The defaults are $\tau_a = 10^{-7}$, $\tau_r = 10^{-5}$ and a limit of 10,000 sweeps. The relative term scales with the starting residual and not with the field, so a small exchange against a large background is resolved to the accuracy the model asked for. The $\epsilon$ term is the floor below which a binary32 residual is rounding noise; a tolerance under it is raised to it.

That floor is also a resolution limit. A source that would move the field by less than its own binary32 resolution leaves no residual to detect, and an implicit step converges without it. A model whose cell exchange is that small beside its background belongs on forward Euler or on a concentration scale that resolves the exchange.

A solve that reaches the sweep limit or produces a non-finite residual fails the step; an unconverged field is never committed. Every successful step reports its sweep count and final residual. Under `van_leer` the correction makes the system nonlinear, so each sweep moves halfway to its Jacobi update. That iteration settles in a few tens of sweeps while one step carries the fastest fluid across about six sites or fewer, slows beyond that, and fails near thirty, at which point the report says to shorten the step. Levels that fall below zero by rounding alone, within sixteen units of binary32 rounding of the field's largest level, are set to zero under `van_leer`; any other negative level is refused.

## Walls and fluid sites

A grid may carry an obstacle mask that marks each site as fluid or solid, shared by every signal. A device builds the mask from the same description that gives cells their walls, so chemistry and mechanics respect the same geometry. A solid site holds no concentration and has no dynamics: its level and reaction coefficients are zero, and a source placed there is ignored.

Every face between a fluid site and a solid site is closed, exactly as a `no_flux` boundary is, and a periodic face that wraps onto a solid site is closed as well. A signal therefore leaves a trap through its opening and nowhere else. The mask is a staircase at the grid's resolution, so the shape of a curved or slanted wall converges only as the spacing is refined.

Transport visits only the fluid sites. The engine derives a list of them, with the operator's diagonal and its stability bounds, whenever the grid's specification changes, and each backend runs its rates, sweeps and residuals over that list. The cost of a step follows the fluid volume and not the bounding box, which matters on a chip that is mostly wall. Arrays remain dense, one value per site, so levels, checkpoints and scenes are indexed the same way with or without a mask.

## Reactions on the grid

Some reactions belong to a region of the device and not to any cell: a signal that decays everywhere, a nutrient held near a target inside a chamber. The grid expresses these as one affine reaction field, a source $b_i \ge 0$ and a loss rate $\lambda_i \ge 0$ at every site $i$ for every signal, contributing

$$
R(c)_i = b_i - \lambda_i c_i
$$

A relaxation toward a target, $k\,(c^\ast - c)$, is the source $k c^\ast$ with the loss $k$. Model code may build the two arrays from boxes, half-spaces or any other predicate, but the engine receives only the coefficients. Forward Euler evaluates the reaction from the old field and counts the largest loss in its stability bound; the implicit integrators put the loss on the diagonal, so backward Euler stays positive at any stiffness.

The form is deliberately narrow. It does not express reactions between signals, nonlinear kinetics, or coefficients that depend on time, and it runs no model code during a step. A model can replace the whole field between steps, which lets a cell-dependent sink act as an implicit loss; the coefficients are then frozen within each step, so the interval between replacements is a splitting error that the model must test for convergence.

## How cells read and write the grid

A cell exchanges with the eight sites around its center, using trilinear weights that sum to one. Sampling a signal is the weighted sum of those levels. Writing uses the same weights, so the two operations are adjoint and nothing is lost between what a cell deposits and what the grid receives. A cell outside the lattice is a model error, reported before the step changes anything.

Units make the exchange conservative. A cell's signal output is an amount per time, and a site with weight $w$ receives the concentration rate $w J / V$ for output $J$ and voxel volume $V$, so the amount a cell releases or takes up equals the amount the grid gains or loses. Intracellular species are concentrations with their own dilution rule, described in [Growth and chemistry](growth.md).

Beside a wall, the weights at solid sites are dropped and the rest renormalized, so everything a cell deposits lands in fluid. The exchange also stays within one face-connected fluid component, the one that holds the largest weight, so a cell cannot pass material between two pockets that touch only at an edge or corner. A cell whose whole stencil is solid is an error. Renormalizing shifts the interpolation slightly toward the fluid, an effect confined to one voxel of a wall.

Within a step, cells and the grid advance together from the same old field. The engine first grows the cells and dilutes their species, then samples the old field at the cells' positions, evaluates each strain's rates from the diluted species and sampled signals, scatters the signal outputs to the grid, and advances the grid and the species at once. Under the implicit integrators the cell rate stays explicit while transport and the affine reaction are solved implicitly.

An explicit cell sink has a consequence: uptake must be affordable at the chosen step, because backward Euler cannot make an overdrawn site positive. Growth, species, levels and time are committed as one transaction. If uptake overdraws the field or the solve does not converge, the step fails and the model is left exactly as it was, so growth is never accepted against nutrient that was not there. The remedy is a shorter step.

## Cell-occupied volume

Transport in a model stores concentration per whole non-wall voxel: cells do not displace the medium they sit in. For studies where that exclusion matters, `microsimulator.occupancy.OccupancySolver` provides the numerical pieces of a coarse geometric porosity model as a standalone Metal or CUDA capability. It is not part of a model step and nothing in a checkpoint depends on it.

The model estimates, by midpoint quadrature, the fraction $\varepsilon_i$ of each voxel not covered by the union of cell capsules, and stores the amount $N_i = W_i c_i$ of solute, where $W_i = \varepsilon_i V_i$ is the accessible volume. Concentration is then amount per accessible fluid volume. Two voxels exchange through a face whose aperture is the harmonic mean of their fractions, $a_f = 2\varepsilon_i\varepsilon_j/(\varepsilon_i + \varepsilon_j)$, and transport advances amounts by backward Euler with upwind advection, reporting a ledger of boundary, source and reaction amounts. Fractions below a stated cutoff, $10^{-8}$ by default, count as closed.

When cells move or grow, the amount in a voxel that keeps some storage stays put and its concentration changes. The amount in a voxel that closes is redistributed over newly accessible voxels of the same connected region, in proportion to their accessible volume. A region that closes completely while holding solute is rejected, as is any step that fails its solve or its conservation check. The solver never clips or renormalizes amounts.

This is a coarse closure. The harmonic aperture does not resolve the passages between individual cells, membrane boundary layers, or the fluid a moving cell displaces, and the redistribution mixes expelled solute across its region instantly. Results need refinement in quadrature resolution, spacing and time step. A flow field solved for the open geometry is not divergence-free on the weighted faces, so pairing the two needs a flow solve of its own.

## What crosses the boundaries

Every step reports the amount of each signal that entered the grid through its boundaries, as `boundary_amounts` in the step's solve report. An amount is a concentration times a volume, and it is negative where the signal left. The amounts are kept by region: for each face in the order x lower, x upper, y lower, y upper, z lower, z upper, the face outside its patches and then each of its patches. `signal_boundary_region_offsets` gives where each face's regions begin.

Each exterior face of a fixed boundary carries the diffusive flux toward or from its reservoir and the advective flux of the face's velocity, which brings in the reservoir's concentration or carries out the site's. The report evaluates both from the levels the step's integration used: those before the step for forward Euler, those after it for backward Euler, and the mean of the two for Crank-Nicolson. Summed over the regions, they equal the change in the grid's contents less what reactions and cells added, to the tolerance of the step's solve. The sum is computed in binary64 from the levels each backend returns, so it is the same calculation on every backend.

## Reservoirs

A port of a layout can open onto a reservoir: a well-mixed volume $V$ of liquid outside the device. The reservoir's concentrations are the boundary values of its ports, whichever way they flow, so a port that carries liquid out returns it to the reservoir and a port that carries liquid in takes the reservoir's composition.

After each step a reservoir takes what the step's transport reports for its ports. With $\Phi$ the amount of a signal its ports carried into the device, $Q_f$ and $c_f$ the flow and concentration of its feed, and $Q_p$ the volume its ports draw per unit of time, its concentration $c$ becomes

$$
c \leftarrow \left(c + \frac{\Delta t\,Q_f\,c_f - \Phi}{V}\right) e^{-(Q_f - Q_p)\,\Delta t / V} .
$$

The exponential is the overflow, which carries off at the reservoir's composition whatever the feed and the ports bring in beyond its volume, so the volume holds. A step in which the ports draw more than the feed and the other ports bring in is refused before anything advances, and so is one that could take more than half of what a reservoir holds through its ports, so a concentration never falls below zero. $\Phi$ is the same amount the grid gained or lost through those ports, so a device and a reservoir it recirculates through keep their total of every signal to the tolerance of the transport solve. The reservoir's change follows the step that produced it, so it is first order in the time step, and a reservoir small enough to turn over within a step needs a shorter one. A supply that nothing depletes is a port that states its media, not a reservoir.

Reservoir concentrations are part of a model's state. A checkpoint records them, and each step reports them.

## What is verified

Tests compare closed-face stencils with hand calculations, check conservation and positivity on masked and patched grids, measure refinement toward analytic advection-diffusion solutions, and compare every backend with the CPU reference for each integrator and scheme. [Testing and validation](../development/validation.md) describes the test layers, and the [numerical contract](numerics.md) states what agrees exactly and what agrees to tolerance across backends.

Five tests measure how much mixing the schemes add to what the fluid's diffusivity gives, on every backend. Each is a case with a closed-form answer, and each fails when the measured value leaves the stated band.

| Case | What is measured | `van_leer` | `upwind` |
| --- | --- | --- | --- |
| A pulse carried once around a periodic line with no diffusivity | Diffusivity added, in units of $\lvert u\rvert h$ | Below 0.035 at 64 sites and 0.010 at 128 | 0.5 |
| Two streams side by side in a flow along the grid | Diffusivity the interface shows over the fluid's; exponent of its width in distance | Within 3% of one; exponent within 0.01 of $1/2$ | Not asserted |
| Two streams meeting along a diagonal of the grid | Diffusivity the interface shows over the fluid's, at cell Péclet number $\lvert u\rvert h/D$ | Within 2% of one at 4, within 12% at 8 | About 2.4 at 4, which is $1 + 0.35\,\lvert u\rvert h/D$ |
| A pulse between parallel plates at Péclet number 20 | Dispersion over the Taylor-Aris value $D(1 + \mathrm{Pe}^2/210)$ | Within 1% at 8 sites across the gap, 0.5% at 16 | Not asserted; about 43% high at 8 sites |
| Shear flow over a wall that holds the solute at zero | Flux into the wall over the Lévêque solution; exponent of the flux in distance | Within 2% one gap height from the leading edge; exponent within 0.01 of $-1/3$ | Not asserted |

The diagonal case sets how fine a grid must be for a mixing question: with `van_leer`, a spacing of $4D/\lvert u\rvert$ or less keeps the added mixing under 2% where flow crosses the grid at 45 degrees. The wall case places the wall where a fixed boundary holds its value, one spacing from the centre of the first site.

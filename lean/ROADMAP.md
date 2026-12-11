# Roadmap

Where the library is going, where it stands, and the work between the two, as packages. [README.md](README.md) lists what is proved. [CONTRIBUTING.md](CONTRIBUTING.md) is how a package is taken, finished, and checked.

## The destination

A reader of a simulation can trust it for stated reasons when four things hold of every part of the engine:

1. **Every kernel is stated.** Each function the engine runs has a Lean definition that a second reader has checked against the code of the three backends.
2. **Every system has one answer.** The system those kernels assemble, as they assemble it, has exactly one solution, and it keeps what the model conserves and the signs the model requires.
3. **Every solve arrives.** The iteration the engine runs converges to that solution, and the answer it stops at is within a stated distance of it.
4. **The arithmetic is covered.** What holds over the real numbers holds, within stated bounds, of what the kernels compute in binary32.

The library works on the first three. The fourth is the last stage and has no packages yet.

## Where the library stands

| | Model | Scheme, in the abstract | Scheme, as the engine assembles it | Solve, as the engine runs it |
| --- | --- | --- | --- | --- |
| Flow | Stated, with three exact solutions; existence of weak solutions open | One velocity for every forcing; stepped velocities stay bounded without the momentum flux | Each kernel and the block system they make stated; walls between sites conditional | An answer at the stopping test is within its residual over a lower bound of the block matrix, on grids without solids or wall distances; no rate, and nothing of the multigrid |
| Transport | Stated; the balance takes its regularity as hypotheses | Conserves; not negative under the step conditions | The lattice is an instance; the engine's checks around a step not stated | The sweeps of backward Euler converge; those of the limited scheme open |
| Contact | One solution, the minimizer of a convex energy | The projected step contracts at a fixed length | Rows and bodies make a contact problem with one solution, for an axis of any length | Step lengths and extrapolation not stated; no bound on the error at the stopping tolerance |
| Links | Bell's law and a group as one bounded spring | Survivors of independent trials | The step as the engine draws it | No probability space |
| Cells and fluid | The coupled model stated; existence open | An exchange conserves and never expands an error | Stated for one drag to a cell and weights on the unknowns, not on faces | The lagged exchange contracts; that it has a limit open |

## Packages

A package is a piece of work that one person or agent can take. Within a section the packages stand in the order they matter to trusting a simulation, the first most. A package whose name links to a file in `roadmap/` is stated completely and can be taken as it is; the others, at present all of them, need their statement fixed first or are taken as discovery.

Sizes are estimates: *small* is a sitting, *medium* a day, *large* several, and *research* may end in a finding instead of a proof.

### The specification

The operators of the resolved solver (momentum, gradient, divergence, block operator, convection, wall shear, and the pressure operator of its preconditioner), the block system they make with its forcing, the solve to the stopping test, the host's assembly of masks, drag, and wall weights, the depth-averaged operator, velocity, and scatter, the inertial step and its two-step difference, the port schedules, the combination of port flows and the elimination for several speed ports, and the drift rates and advance of cells are specified, bridged to the `Scheme` modules that prove things of them, and held to their fixtures on every backend. The packages below remain.

| Package | Delivers | Size |
| --- | --- | --- |
| spec-solve-obstacles | The solve's bound on grids with solid sites, by restricting the lower bound of the block matrix to fluid sites, and on grids that state wall distances, once the weighted system has one solution | medium |
| spec-commutator-operator | That the assembled stencil of the pressure preconditioner's finest level is `-D M⁻¹ G` over `ℝ`, which the CPU applies from face data, and a contract for the CPU's own apply | medium |
| spec-assembly-from-device | The obstacles and wall distances `device_projection` computes from a device, and the cell drag `make_flow_drag` deposits, so that the assembly's inputs are the device's | large |
| spec-port-superposition | The port solve that keeps no basis, `superpose_port_flows`, whose weights are rounded to binary32 before they are combined | small |
| spec-drift-turning | Fixtures for drift advances with several turning substeps, whose exact axes are irrational: an oracle of intervals or of algebraic numbers | medium |
| spec-backend-roundings | Rounding counts per backend in the harness, so that a reduction whose depth differs between the CPU and the GPUs is not held to the deepest | small |
| spec-rounding | The bound `γ_k B` of each contract proved for the specification's own expression in a model of binary32 rounding | research |

### Flow

The block system the kernels apply has one velocity where no wall stands between sites. What is missing is the system with walls between sites, where the continuity is weighted and the system is not symmetric.

| Package | Delivers | Size |
| --- | --- | --- |
| wall-weight-range | Whether the weighted form of `WeightedContinuity` is positive for the weights the engine allows: a proof on a model channel, or a grid on which it fails | research |
| wall-geometry | How a stated wall distance becomes a reach and a flux weight: the interpolation, the floor and the limit, and how the weights of two axes combine | medium |
| ports-with-weights | The port theorems for the weighted system, whose port fluxes are of weighted velocities | medium |
| depth-system | The shallow solver's operator as assembled: the lift of column fluxes to lattice faces, the columns that conduct nothing and drop their source, and the closed faces that carry no forced flux | medium |
| inertial-advance-loop | The loop of an advance as it runs: the step recomputed before each step, its exit when what remains is a millionth of the duration, and the switch to the two-step difference | small |
| stepping-with-momentum-flux | Stability of a step with its extrapolated momentum flux, and convergence of the stepped velocities to a solution | research |
| stepping-stability-beside-walls | The energy bound of `SteppingStability` where walls stand between sites: whether `0 ≤ (W x) · A x` holds for the engine's weights, since continuity is weighted and the gradient is not | research |
| stepping-stability-across-step-lengths | A bound on velocities when the step length changes during an advance, where each change restarts with a first-order step | medium |
| momentum-flux-on-masked-grids | Conservation of the momentum flux summed over a grid with inactive faces, where a side between an active and an inactive face that is not a wall feeds one control volume | medium |
| momentum-flux-weighted-divergence | That a uniform stream is not accelerated where the solver enforces the weighted divergence | small |
| port-forcing | A port's forcing as the gradient of its indicator, and that the unit flows of all the ports of a device sum to zero | medium |
| roof-on-the-lattice | `roof_closed` for the engine's columns of sites | medium |

### The flow solves

A step of preconditioned conjugate gradients never raises the energy, with any preconditioner. Nothing is proved of the preconditioner the engine builds or of how fast the solve arrives.

| Package | Delivers | Size |
| --- | --- | --- |
| iterated-preconditioner | The coupled flow solve with a preconditioner that is itself a loosely stopped iteration, as the engine's flexible outer solve uses | research |
| jacobi-smoother | Contraction of the multigrid smoother as built: the residual over the diagonal, damped by `0.8` | medium |
| two-grid-contraction | That one cycle of smoothing and coarse correction contracts, on the model problem in one dimension | research |
| refinement-fraction | A solver for which a refinement pass leaves a stated fraction of its residual | medium |
| conjugate-gradient-rate | The bound `2 ((√κ - 1) / (√κ + 1))^k` on the energy norm of the error | large |
| conjugate-directions | That the directions of conjugate gradients are conjugate, so that the iteration ends in as many steps as there are unknowns | medium |

### Transport

The schemes conserve and keep concentrations from going negative under their step conditions. The checks the engine makes around a step are not stated.

| Package | Delivers | Size |
| --- | --- | --- |
| step-acceptance | What the engine checks before and after a transport step: the grid-wide stability bound, the stopping rule of the sweeps, the levels it sets to zero, and the steps it refuses | medium |
| reservoir-guards | The dead band of a reservoir's overflow and the guard on what its ports may draw in a step, and whether the guard implies the update is not negative | medium |
| limited-implicit-sweeps | The implicit solve of the limited scheme: half-relaxed sweeps with the limited rate of the current iterate, and whether they converge | research |
| limited-step-bounds | That a limited step makes no new extremum on the grid | medium |
| backward-euler-exists | That a backward Euler step exists, from the contraction of its sweeps | small |

### Contact

The problem the engine assembles has exactly one solution. The solve the engine runs is not covered, and nothing bounds the error of the answer it stops at.

| Package | Delivers | Size |
| --- | --- | --- |
| contact-solve-step-lengths | The contact solve as it runs: step lengths by the Barzilai-Borwein rule, then a fixed length with Nesterov extrapolation and restarts; that a point it leaves where it is, is a solution, and what can be said of its convergence | large |
| approximate-contact-solutions | A bound on the distance from the solution to multipliers within the bounds whose row residuals are at most a tolerance, in terms of the least compliance | medium |
| contact-gap-monotone | The engine's gap is strongly monotone within the bounds, with the compliance as its constant, which gives the rate of `ProjectedDescent` for the assembled problem | medium |
| contact-selection | When the narrow phase places one contact and when two, and the weight of a contact whose partner falls outside the margin | small |
| closest-points-tolerances | How far the answer of the closest-points kernel can be from closest when its tests use a tolerance | medium |
| constraints-kept-outside | The path for a cell kept outside a body: the slab test, the search along the centerline for the nearest point, and the rows it gives, with what the ternary search does guarantee | medium |
| capsule-held-by-its-ends | That rows at the two ends of a cell confine the whole capsule in a box and in a cylinder, and that each face's row is valid | small |
| friction-of-appended-rows | When a row appended in a later round counts a wall a second time, a bound on the friction it adds, and the gap of that round with the mobility of that round | medium |
| two-walls-from-rows | The rod between two walls with a yield, with its rows made by `stepMakeRow` | small |
| spin-about-the-axis | The part of the fluid's turning along the axis of a cell, which the step carries at the tumble share where the balance of torques gives the spin share | small |

### Links

The step of a group is stated as the engine draws it, with the count of survivors for independent trials.

| Package | Delivers | Size |
| --- | --- | --- |
| link-give-way | The tension at which a group gives way, as a norm of three rows each bounded on its own, against the bounds of those rows | small |
| link-breaking-probability | The release and binding of links on a probability space, with the draws of `cpp/core/random.hpp` as independent uniform variables, and the law of the count after a step whose force per link changes as links let go | large |

### Cells and fluid together

An exchange of momentum conserves and never expands an error, for one drag to a cell and weights on the solver's unknowns. The exchange as the solver holds it on faces is not stated.

| Package | Delivers | Size |
| --- | --- | --- |
| exchange-on-faces | The exchange as the solver holds it: the drag and source of a site shared between its faces, an open boundary face, and a face beside a wall, and what the coupling residual then measures | medium |
| exchange-solution-exists | That a coupled solution of the exchange exists, so that the lagged exchange, which contracts, has a limit | medium |
| reported-fluid-force | That the force on the cells summed on the faces of a slab is the `fluid_force` the engine reports over its cells | medium |
| exchange-of-rods | The exchange with a rod's drag along and across its axis in place of their mean, for a rod at an angle to the flow | medium |
| exchange-with-inertia | The contraction of an exchange for a fluid with density, and in the shallow solver | medium |
| pressure-rise-wall-shear | A bound on what a bed adds to the wall shear of a resolved channel, so that the rise in pressure is the force on the cells within a stated share | research |
| nutrient-balance-in-a-device | The balance of a nutrient over a device together with its cells, for kernels that lie inside the device | medium |
| clipped-tent-weights | The tent's weights where the row is clipped at the edge of the grid, as shares of what is kept | small |
| sampled-gradient | The velocity gradient the drift kernel uses, a central difference of samples, and what it is the gradient of | medium |
| sampled-velocity-bound | The bound on a sampled velocity as a vector: its length is at most the greatest of the sites' | small |
| drift-sampling-beside-obstacles | The region of sites the drift kernel keeps beside obstacles, and its value beyond the end site centers | small |

### Occupancy and scans

Bookkeeping that the model's mathematics does not rest on.

| Package | Delivers | Size |
| --- | --- | --- |
| occupancy-grid-balances | For the occupancy solver over a whole grid: the remap conserves the total, the residuals sum to the ledger, a solution of the step is not negative, and the labels settle on the least index of each region | large |
| contact-step-scan | The scan of the contact step on Metal and CUDA: runs summed by each thread, their totals scanned by doubling, and that the result is the prefix sum | small |

### The continuum model

Theorems about the equations themselves. None bears on what the engine computes, and most are research.

| Package | Delivers | Size |
| --- | --- | --- |
| solute-balance-on-a-box | The integrability and the derivative under the integral that `amount_balance` takes as hypotheses, proved for smooth fields on a box | medium |
| layout-boxes-share-faces | Two boxes that meet along a rectangle satisfy the hypotheses of `Device.IsRegular.glue`, so a device drawn as boxes is regular | large |
| pipe-flow-in-space | The pipe profile as a field on space that solves the Stokes equations | small |
| shallow-flow-error | A bound on the shallow flow against Stokes flow, in the thinness and slope of the gap | research |
| spheroid-drag-from-stokes | That the four resistances of a spheroid are the Stokes drag on it | research |
| curved-walls | The divergence theorem for a box with a round pillar removed | research |
| stokes-brinkman-weak-solutions | Existence and uniqueness of weak Stokes-Brinkman flow in a regular device | research |
| transport-equation-solutions | Existence, uniqueness, and non-negativity for the transport equation in a device | research |
| coupled-model-solutions | Existence of a solution of the coupled model | research |
| whole-step-error | A step of the whole model: its splitting error, and convergence as the step shortens | research |

## Arithmetic

Every theorem in the library is about real numbers. The last stage is what the kernels compute in binary32: the rounding of each kernel, where the three backends round differently, and the overflow of the 32-bit counts the scans add. It begins once the solves the engine runs are stated, since their stopping rules are where rounding decides an answer.

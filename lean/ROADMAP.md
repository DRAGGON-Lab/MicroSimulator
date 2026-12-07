# Roadmap

What the library does not yet state or prove, as packages of work. [README.md](README.md) lists what is proved. [CONTRIBUTING.md](CONTRIBUTING.md) is how a package is taken, finished, and checked.

A package with a link has a file in [roadmap/](roadmap/) that states it completely and can be taken. A package without one is not yet specified: its statement has still to be fixed. A package is *open* until someone takes it, *taken* while it is worked on, and *in review* once it has come back.

Sizes are estimates: *small* is a sitting, *medium* a day, *large* several, and *research* may end in a finding instead of a proof.

## Kernels not yet stated

| Package | Delivers | Size | State |
| --- | --- | --- | --- |
| occupancy-grid-balances | For the occupancy solver over a whole grid: the remap conserves the total, the residuals sum to the ledger, a solution of the step is not negative, and the labels settle on the least index of each region | large | not specified |
| constraints-kept-outside | The path for a cell kept outside a body: the slab test, the search along the centerline for the nearest point, and the rows it gives, with what the ternary search does guarantee | medium | not specified |
| capsule-held-by-its-ends | That rows at the two ends of a cell confine the whole capsule in a box and in a cylinder, and that each face's row is valid | small | not specified |
| resisted-motion | What `step_resisted` and `step_surface` give a cell: its four mobilities, the friction of the surfaces that press on it, and the crowded rotational drags | medium | not specified |
| contact-solve-step-lengths | The contact solve as it runs: step lengths by the Barzilai-Borwein rule, then a fixed length with Nesterov extrapolation and restarts; that a point it leaves where it is, is a solution, and what can be said of its convergence | large | not specified |
| contact-selection | When the narrow phase places one contact and when two, and the weight of a contact whose partner falls outside the margin | small | not specified |
| depth-system | The shallow solver's operator as assembled: the boundary term of an open face, the column conductance, and the lift to lattice faces | medium | not specified |
| wall-geometry | How a stated wall distance becomes a reach and a flux weight: the interpolation, the floor and the limit, and how the weights of two axes combine | medium | not specified |
| growth-under-load | The length of a cell as the contact step advances it: the nominal rate, the factor the load applies, and the elastic term | medium | not specified |
| drift-sampling-beside-obstacles | The region of sites the drift kernel keeps beside obstacles, and its value beyond the end site centers | small | not specified |
| limited-implicit-sweeps | The implicit solve of the limited scheme: half-relaxed sweeps with the limited rate of the current iterate, and whether they converge | research | not specified |
| step-acceptance | What the engine checks before and after a transport step: the grid-wide stability bound, the stopping rule of the sweeps, the levels it sets to zero, and the steps it refuses | medium | not specified |
| reservoir-guards | The dead band of a reservoir's overflow and the guard on what its ports may draw in a step, and whether the guard implies the update is not negative | medium | not specified |
| inertial-advance-loop | The loop of an advance as it runs: the step recomputed before each step, its exit when what remains is a millionth of the duration, and the switch to the two-step difference | small | not specified |
| contact-step-scan | The scan of the contact step on Metal and CUDA: runs summed by each thread, their totals scanned by doubling, and that the result is the prefix sum | small | not specified |

## Gaps in what is stated

| Package | Delivers | Size | State |
| --- | --- | --- | --- |
| momentum-flux-on-masked-grids | Conservation of the momentum flux summed over a grid with inactive faces, where a side between an active and an inactive face that is not a wall feeds one control volume | medium | not specified |
| momentum-flux-weighted-divergence | That a uniform stream is not accelerated where the solver enforces the weighted divergence | small | not specified |
| exchange-on-faces | The exchange as the solver holds it: the drag and source of a site shared between its faces, an open boundary face, and a face beside a wall, and what the coupling residual then measures | medium | not specified |
| exchange-of-rods | The exchange with a rod's drag along and across its axis in place of their mean, for a rod at an angle to the flow | medium | not specified |
| exchange-with-inertia | The contraction of an exchange for a fluid with density, and in the shallow solver | medium | not specified |
| reported-fluid-force | That the force on the cells summed on the faces of a slab is the `fluid_force` the engine reports over its cells | medium | not specified |
| pressure-rise-wall-shear | A bound on what a bed adds to the wall shear of a resolved channel, so that the rise in pressure is the force on the cells within a stated share | research | not specified |
| ports-with-weights | The port theorems for the weighted system, whose port fluxes are of weighted velocities | medium | not specified |
| approximate-contact-solutions | A bound on the distance from the solution to multipliers within the bounds whose row residuals are at most a tolerance, in terms of the least compliance | medium | not specified |
| contact-gap-monotone | The engine's gap is strongly monotone within the bounds, with the compliance as its constant, which gives uniqueness and the rate of `ProjectedDescent` | medium | not specified |
| surface-friction-across-rounds | What the friction of a wall counts in the rounds after the first, where an appended row stands beside the row of the same contact | small | not specified |
| load-response-in-the-kernel | The growth factor the contact solve applies, in its three laws, as the load response of `LoadResponse` | small | not specified |
| drag-ordering | That a cell's drag along its axis is at most that across it, and its spin drag at most its tumble, in a crowd and with friction, so that the contact operator is positive semidefinite whatever the length of the axis | medium | not specified |
| flow-system-of-the-kernels | The three velocity components assembled with the kernels' own divergence and gradient into the block system, so that the flow theorems are about the system the kernels apply | medium | not specified |
| pipe-flow-in-space | The pipe profile as a field on space that solves the Stokes equations | small | not specified |
| shallow-flow-error | A bound on the shallow flow against Stokes flow, in the thinness and slope of the gap | research | not specified |
| backward-euler-exists | That a backward Euler step exists, from the contraction of its sweeps | small | not specified |
| limited-step-bounds | That a limited step makes no new extremum on the grid | medium | not specified |
| sampled-velocity-bound | The bound on a sampled velocity as a vector: its length is at most the greatest of the sites' | small | not specified |
| sampled-gradient | The velocity gradient the drift kernel uses, a central difference of samples, and what it is the gradient of | medium | not specified |
| clipped-tent-weights | The tent's weights where the row is clipped at the edge of the grid, as shares of what is kept | small | not specified |
| nutrient-balance-in-a-device | The balance of a nutrient over a device together with its cells, for kernels that lie inside the device | medium | not specified |
| spheroid-drag-from-stokes | That the four resistances of a spheroid are the Stokes drag on it | research | not specified |
| layout-boxes-share-faces | Two boxes that meet along a rectangle satisfy the hypotheses of `Device.IsRegular.glue`, so a device drawn as boxes is regular | large | not specified |
| port-forcing | A port's forcing as the gradient of its indicator, and that the unit flows of all the ports of a device sum to zero | medium | not specified |
| roof-on-the-lattice | `roof_closed` for the engine's columns of sites | medium | not specified |
| closest-points-tolerances | How far the answer of the closest-points kernel can be from closest when its tests use a tolerance | medium | not specified |
| solute-balance-on-a-box | The integrability and the derivative under the integral that `amount_balance` takes as hypotheses, proved for smooth fields on a box | medium | not specified |
| link-breaking-process | The survivors of a group of links as independent trials, with their expected number | medium | not specified |

## Solver theory

| Package | Delivers | Size | State |
| --- | --- | --- | --- |
| jacobi-smoother | Contraction of the multigrid smoother as built: the residual over the diagonal, damped by `0.8` | medium | not specified |
| conjugate-directions | That the directions of conjugate gradients are conjugate, so that the iteration ends in as many steps as there are unknowns | medium | not specified |
| iterated-preconditioner | The coupled flow solve with a preconditioner that is itself a loosely stopped iteration, as the engine's flexible outer solve uses | research | not specified |
| refinement-fraction | A solver for which a refinement pass leaves a stated fraction of its residual | medium | not specified |
| stepping-stability-beside-walls | The energy bound of `SteppingStability` where walls stand between sites: whether `0 ≤ (W x) · A x` holds for the engine's weights, since continuity is weighted and the gradient is not | research | not specified |
| stepping-stability-across-step-lengths | A bound on velocities when the step length changes during an advance, where each change restarts with a first-order step | medium | not specified |
| stepping-with-momentum-flux | Stability of a step with its extrapolated momentum flux, and convergence of the stepped velocities to a solution | research | not specified |
| conjugate-gradient-rate | The bound `2 ((√κ - 1) / (√κ + 1))^k` on the energy norm of the error | large | not specified |
| wall-weight-range | Whether the weighted form of `WeightedContinuity` is positive for the weights the engine allows: a proof on a model channel, or a grid on which it fails | research | not specified |
| two-grid-contraction | That one cycle of smoothing and coarse correction contracts, on the model problem in one dimension | research | not specified |

## Continuum theory

| Package | Delivers | Size | State |
| --- | --- | --- | --- |
| transport-equation-solutions | Existence, uniqueness, and non-negativity for the transport equation in a device | research | not specified |
| coupled-model-solutions | Existence of a solution of the coupled model | research | not specified |
| whole-step-error | A step of the whole model: its splitting error, and convergence as the step shortens | research | not specified |
| stokes-brinkman-weak-solutions | Existence and uniqueness of weak Stokes-Brinkman flow in a regular device | research | not specified |
| curved-walls | The divergence theorem for a box with a round pillar removed | research | not specified |

## Arithmetic

Every theorem in the library is about real numbers. What the kernels compute in binary32, and where the three backends round differently, is not on this roadmap. Neither is the overflow of the 32-bit counts the scans add.

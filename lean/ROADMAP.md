# Roadmap

Where the library is going, and the work between it and there, as packages. [README.md](README.md) says where it stands. [CONTRIBUTING.md](CONTRIBUTING.md) says how the work is done and checked.

## The destination

A reader can trust a simulation for stated reasons when three things hold of every part of the model:

1. **Every system has one answer.** The equations solved at each step have exactly one solution, and it keeps what the model conserves and the signs the model requires.
2. **Every solve arrives.** The iteration that looks for that solution converges to it, and the point where it stops is within a stated distance.
3. **Every quantity has worked examples.** The engine's kernels are tested against exact values of the quantities that the theorems are about.

Proofs about the engine's code come after the mathematics they would be stated against, and are described under [Verified kernels](#verified-kernels).

The theorems are about real numbers. Bounds on what floating-point arithmetic does to each quantity come after these three, since the stopping rules of the solves are where rounding decides an answer.

## Packages

A package is a piece of work that one person can take. Within a section the packages stand in the order they matter to trusting a simulation, the first most. Each row says what a package delivers and not its exact statement, which is the first thing to settle.

Sizes are estimates: *small* is a sitting, *medium* a day, *large* several, and *research* may end in a finding instead of a proof.

### Worked examples

The flow solvers' operators, their assembly, the resolved solve, the combination of ports, the two-step time difference, the drift of cells, an explicit step of transport, growth and dilution, the binding of links, and a contact substep at given forces have worked examples. [The coverage list](../tests/conformance/README.md#coverage) names the quantities that have none, which are tested by other means.

| Package | Delivers | Size |
| --- | --- | --- |
| examples-of-contact | Examples of where cells touch each other and walls, and of a small contact problem by its conditions | medium |
| examples-of-implicit-transport | Examples of a Crank-Nicolson step and a backward Euler step, by their equations | medium |
| examples-of-rates | Examples of the reactions of species in cells, and of signals that cells take up and release | medium |
| examples-of-walls-in-a-solve | The resolved solve on a grid that states its wall distances, by its equations | small |
| examples-of-deposition | Examples of the tent weights, at the edge of a grid and beside a wall | small |

### Flow

The flow equations have one velocity where no wall stands between sites. What is missing is the system with walls between sites, where the continuity is weighted and the system is not symmetric.

| Package | Delivers | Size |
| --- | --- | --- |
| wall-weight-range | Whether the weighted form of `WeightedContinuity` is positive for the weights the engine allows: a proof on a model channel, or a grid on which it fails | research |
| wall-geometry | How a stated wall distance becomes a reach and a flux weight: the interpolation, the floor and the limit, and how the weights of two axes combine | medium |
| ports-with-weights | The port theorems for the weighted system, whose port fluxes are of weighted velocities | medium |
| depth-system | The shallow solver's operator as assembled: the lift of column fluxes to lattice faces, the columns that conduct nothing and drop their source, and the closed faces that carry no forced flux | medium |
| stepping-with-momentum-flux | Stability of a step with its extrapolated momentum flux, and convergence of the stepped velocities to a solution | research |
| stepping-stability-beside-walls | The energy bound of `Inertial.Stability` where walls stand between sites: whether `0 ≤ (W x) · A x` holds for the engine's weights, since continuity is weighted and the gradient is not | research |
| stepping-stability-across-step-lengths | A bound on velocities when the step length changes during an advance, where each change restarts with a first-order step | medium |
| momentum-flux-on-masked-grids | Conservation of the momentum flux summed over a grid with inactive faces, where a side between an active and an inactive face that is not a wall feeds one control volume | medium |
| momentum-flux-weighted-divergence | That a uniform stream is not accelerated where the solver enforces the weighted divergence | small |
| port-forcing | A port's forcing as the gradient of its indicator, and that the unit flows of all the ports of a device sum to zero | medium |
| roof-on-the-lattice | `verticalFlux_spread`, that no fluid leaves through the roof, for the columns of sites of a grid | medium |

### The flow solves

An answer whose residual is small is close to the solution. Nothing is proved of how fast an iteration brings the residual down.

| Package | Delivers | Size |
| --- | --- | --- |
| iterated-preconditioner | The coupled flow solve with a preconditioner that is itself a loosely stopped iteration, as the engine's flexible outer solve uses | research |
| jacobi-smoother | Contraction of the multigrid smoother as built: the residual over the diagonal, damped by `0.8` | medium |
| two-grid-contraction | That one cycle of smoothing and coarse correction contracts, on the model problem in one dimension | research |
| conjugate-gradient-rate | The bound `2 ((√κ - 1) / (√κ + 1))^k` on the energy norm of the error | large |
| conjugate-directions | That the directions of conjugate gradients are conjugate, so that the iteration ends in as many steps as there are unknowns | medium |

### Transport

The schemes conserve and keep concentrations from going negative under their step conditions.

| Package | Delivers | Size |
| --- | --- | --- |
| grid-wide-step-bound | That one bound for the whole grid, from its spacing, fastest flow, and greatest loss, implies the condition on the step at every site | small |
| limited-implicit-sweeps | The implicit step of the limited scheme, and whether half-relaxed sweeps converge to it | research |
| limited-step-bounds | That a limited step makes no new extremum on the grid | medium |

### Contact

The contact problem of a colony has exactly one solution, and the projected step rests only there. Nothing is proved of how an iteration of that step arrives, or of the error where it stops.

| Package | Delivers | Size |
| --- | --- | --- |
| contact-solve-convergence | Convergence of projected gradient descent on the contact energy, with a fixed step and with step lengths chosen by the Barzilai-Borwein rule | large |
| approximate-contact-solutions | A bound on the distance from the solution to multipliers within the bounds whose row residuals are at most a tolerance, in terms of the least compliance | medium |

### Links

The count of the links that survive a step is stated for independent trials.

| Package | Delivers | Size |
| --- | --- | --- |
| link-breaking-probability | The release and binding of links on a probability space, and the law of the count after a step in which the force on each link rises as others let go | large |

### Cells and fluid together

An exchange of momentum conserves and never expands an error, for one drag to a cell and weights on the solver's unknowns. The exchange on the faces of a staggered grid is not stated.

| Package | Delivers | Size |
| --- | --- | --- |
| exchange-on-faces | The exchange on a staggered grid: the drag and source of a site shared between its faces, at an open edge and beside a wall | medium |
| exchange-solution-exists | That a coupled solution of the exchange exists, so that the lagged exchange, which contracts, has a limit | medium |
| exchange-of-rods | The exchange with a rod's drag along and across its axis in place of their mean, for a rod at an angle to the flow | medium |
| exchange-with-inertia | The contraction of an exchange for a fluid with density, and in the shallow solver | medium |
| pressure-rise-wall-shear | A bound on what a bed adds to the wall shear of a resolved channel, so that the rise in pressure is the force on the cells within a stated share | research |
| nutrient-balance-in-a-device | The balance of a nutrient over a device together with its cells, for kernels that lie inside the device | medium |
| clipped-tent-weights | The tent's weights where the row is clipped at the edge of the grid, as shares of what is kept | small |
| sampled-gradient | What field the central difference of sampled velocities is the gradient of | medium |
| sampled-velocity-bound | The bound on a sampled velocity as a vector: its length is at most the greatest of the sites' | small |

### Verified kernels

The worked examples test the kernels on chosen inputs. A proof would cover every input. [The decision record](../docs/development/decisions/0039-lean-mathematics.md#verifying-the-kernels) explains what such a proof consists of and which tools exist. These packages would show how far the tools reach.

| Package | Delivers | Size |
| --- | --- | --- |
| rounding-of-the-momentum-operator | The rounding bound that the test assumes, proved for the momentum operator in a formalization of floating-point arithmetic | medium |
| verified-momentum-in-cuda | Whether a verifier of PTX in Lean accepts the momentum kernel of the CUDA backend, and a proof against `A` if it does | research |
| verified-momentum-in-cpp | A route from the compiled C++ of the momentum operator at one face to a Lean statement, and a proof against `A` | research |

### The continuum model

Theorems about the equations before they are put on a grid. Most are research.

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

# Backend conformance scenarios

The shared numerical scenarios run against every enumerated device in a test-enabled build. This reference describes their inputs, observables, and tolerances. The growth scenario deliberately uses 513 heterogeneous cells so native launches cross common threadgroup and block boundaries.

## Growth

The scenario checks the declared explicit Euler recurrence independently:

```text
length[n + 1] = length[n] + growth_rate * length[n] * dt
```

Lengths use an absolute tolerance of `1e-6` and a relative tolerance of `1e-6`. Stable identifiers, compact slots, growth rates, cell types, backend identity, and structural validation are exact checks.

A second growth scenario gives one of the 513 cells a growth rate whose step would produce a negative or non-finite length. Every device must reject the step with an error and leave all lengths and the simulation time exactly unchanged.

A backend only earns conformance when this executable passes with that native backend enabled on its real hardware. A CPU-only run validates the scenario and reference implementation, but says nothing about GPU conformance.

## Backend contract

The backend contract scenario constructs every enumerated device and requires it to advertise growth, species, cell contacts, cell mechanics, external constraints, signals, coupled rates, depth-averaged flow, and resolved flow. Individual scientific fixtures may retain capability guards to diagnose partially implemented development builds, but a feature-complete Metal or CUDA build cannot pass the conformance suite by opting out of one of those fixtures.

## Flow

The flow scenario exercises two native domain operations. The depth-averaged case uses a 5-by-8-by-2 anisotropic grid with an internal obstacle and spatially varying mobility. The resolved case uses a 6-by-7-by-2 anisotropic grid with a two-layer Brinkman drag field. Every backend solves through its own matrix-free operator and Krylov kernels, reports convergence, and returns all face components. Velocity fields are compared with the CPU reference using absolute and relative tolerances of `8e-4`; the resolved divergence RMS must remain below `5e-5`, and the minimum transverse gap is exact. A second depth-averaged case solves a 64-by-64 sheet whose mobility spans three decades around square pillars. Single-precision conjugate gradient drifts by more than `1e-4` of the peak speed on that system, so its velocities must match the CPU reference within `1e-6` of the peak speed: every backend runs the depth-averaged solve at double precision, which Metal provides through double-word arithmetic. CPU-only execution validates the reference fixture, Metal conformance requires execution on an Apple GPU, and CUDA conformance requires execution on an NVIDIA GPU.

`python/tests/test_flow_walls.py` holds every backend to walls between sites. On a 32-by-64 channel around a round pillar whose grid states its distance from the pillar, each backend's face velocities must match the CPU's within `1e-4` of the peak speed, with a divergence RMS below `2e-5`. In a round pipe 32 sites across, each backend's mean wall shear over the sites beside the wall must be within 5% of the exact value.

Port solves have a case for each solver. The depth-averaged case drives a 12-by-10-by-2 grid, with an obstacle and varying mobility, through two inlets on one face at different speeds, a port on a perpendicular face that draws fluid out, and one outlet. The resolved case drives an 8-by-9-by-2 grid, with an obstacle and a layer of drag, through a main inlet, a side inlet and one outlet. Fields are compared with the CPU reference at the same `8e-4`, and each port's flux, mean speed and pressure must agree.

## Species

The species scenario uses 513 cells, three concentrations, heterogeneous geometry and cell types, and a typed plan that reads concentrations and cell attributes. It checks growth dilution, post-dilution rate evaluation, simultaneous explicit Euler updates, every declared instruction operation, zero-length time steps, stable identity, and cell-major schema preservation. Levels and lengths use absolute and relative tolerances of `2e-5`; identities and shapes are exact.

## Lifecycle

The lifecycle scenario interleaves growth with two generations of deterministic equal division. Stable identifiers, slot reuse, active ordering, lineage, daughter geometry, inherited cell attributes, and simulation time are checked. Floating-point length and position checks use the same `1e-6` absolute and relative tolerances as the growth scenario; lifecycle identities are exact.

## Composed trajectory

The trajectory scenario composes coupled intracellular/extracellular rates, growth and contact solved together with cell and plane contacts and a fixed cell, and equal division over three heterogeneous time steps. It compares every intermediate cell and signal state with a fresh CPU trajectory, checks exact lineage identities, and confirms the final contact count. Geometry uses a `2e-3` absolute and relative tolerance, species use `2e-4`, and signal levels use `5e-4`; the wider bounds account for native solver differences feeding subsequent trajectory stages.

## Signal grid

The signal-grid scenario uses two fields on a 9-by-7-by-5 anisotropic lattice, mixed diffusion and vector advection, periodic x boundaries, no-flux y boundaries, and distinct fixed reservoirs on the z faces. One native transport step and an interior trilinear sample are compared with the CPU reference using absolute and relative tolerances of `5e-6`. Every variant runs again under the van Leer advection scheme. A further variant makes every face a fixed reservoir, gives three of them patches with their own concentrations, each indexed by a different pair of axes, and sends a velocity field through all six. An available backend is skipped until it advertises native signal-grid support; after that advertisement this executable is its hardware conformance gate.

## Standalone cell occupancy

The `occupancy_conformance` scenario explicitly selects every enumerated Metal/CUDA device. It checks capsule-union quadrature, binary walls, closing-component rejection, deterministic redistribution, accessible exchange weights, harmonic aperture, signed boundary/reaction/source ledgers, and 1000-step closed transport drift. Checks remain active in optimized builds. With no GPU the scenario is marked skipped, not passed; the existing platform runtime gates still require the selected platform. `python/tests/test_occupancy_native.py` compares against the independent float64 reference and adds rotated/translated geometry, division/removal, periodic edges, cutoff variation, invalid-input rejection, quadrature refinement, and separate spatial/timestep convergence. Concentrations use rtol `2e-4`/atol `2e-6`; normalized ledger residuals must stay below `5e-6`, and 1000-step relative drift below `5e-5`. These are standalone primitives, with no controller/checkpoint or displacement-flow integration claim.

## Coupled rates

The coupled scenario uses 513 heterogeneous cells, three intracellular species, and two signals on a 9-by-7-by-5 anisotropic lattice. It combines post-growth dilution, fractional old-field sampling, typed species and signal outputs, transport, and repeated trilinear scatter destinations in one step. Cell state uses an absolute tolerance of `2e-5` and grid state uses `1e-4` to allow backend-specific floating-point accumulation order. A crowded scenario places 400 cells on a 6-by-1-by-4 lattice with one obstacle: most share a single voxel, and the rest sit on lattice planes and on the upper domain faces, so many cells scatter into the same few sites and stencils with one site per axis are exercised. An available backend is skipped until it advertises the complete native coupled operation; after advertisement this executable becomes its hardware gate.

## Checkpoint resume

The checkpoint scenario captures a divided colony with a typed species plan, mixed constraints, inactive ancestry, and nontrivial identity frontiers. Every available backend must restore all persisted host fields exactly, then execute the next growth/species step within `1e-5` of a fresh CPU restore. The `checkpoint_file`, `json`, `sha256`, and `atomic_file` tests in `tests/cpp` verify the JSON envelope, strict parsing, atomic write behavior, integrity digests, and malformed-input rejection natively; the Python suite verifies the same through the bindings, together with controller and provenance data.

## Cell contacts

The contact scenario compares each contact-capable backend with the CPU geometry oracle for mixed end-on, parallel, anti-parallel, skew, point-like, empty, and single-cell geometry. Every backend runs a hashed-grid broad phase; focused CPU tests additionally prove that 2,048 widely separated capsules stage no candidate pairs and that dense bounds retain every pair. The shared scenario also checks stable-ID ordering after slot reuse and a 31-cell coincident case with 60 incident contacts per cell. Contact fields use absolute and relative tolerances of `2e-5`; IDs, slots, ordinals, graph sizes, and incidence indices are exact.

## External constraints

The external-constraint scenario compares every typed field and per-cell incidence index with the CPU oracle for mixed planes, spheres, boxes, and cylinders; inside and outside regions; empty inputs; stable IDs across constraint kinds; deterministic degeneracies; rods tilted against a box face and a pillar barrel with both ends or one end inside the surface; and finite obstacles intersected only by a capsule mid-span. Geometry fields use absolute and relative tolerances of `2e-5`; identities, kinds, centerline-location tags, graph sizes, and incidence are exact.

## Contact dynamics

The contact dynamics scenario solves the same contact systems on each backend and on the CPU reference: a pair, and chains of cells pressed together against a wall with a fixed cell at the far end, an inactive row, mixed compliances, and each growth load law, and the same chains with each pair also tied by rows that pull and hold up to a strength, of which some hold and some give way. Both solves must converge, the backend's multipliers must lie within their rows' bounds and satisfy the complementarity conditions to twice the solve tolerance, and the velocities, elongation rates, and loads they produce must match the reference, whose solution is unique. A solve restarted from its own solution takes no iterations, an iteration limit is reported with the multipliers reached, and an empty system is accepted. The scenario then runs a colony whose poles bind to a floor and let go, which must repeat its links and positions exactly on each backend and hold within 15% as many links over the run as the CPU does, a closed chamber until it fills and holds, and an unconfined colony that must elongate exactly as the same lineage does without contact. A larger chamber filled by division over 300 steps must repeat exactly on each backend, every step taking the same solver iterations, and fill to within 15% of the CPU's population. The same executable is the native Metal and CUDA hardware acceptance gate.

## Specification

The specification scenario holds each backend's kernels to the Lean library's specification of them, not to the CPU. Every fixture under `tests/spec/` is written by the oracle, `lean/Oracle/`, from a kernel contract in `lean/MicroSimulator/Contract/`. A fixture names the kernel by a name engine-wide, such as `depth_flow_operator` or `drift_rates`, and for each backend the function that computes it there, which need not share that name: `apply_depth_operator` on the CPU, `depth_pair_operator` on Metal, and `depth_flow_operator_double` on CUDA compute `depth_flow_operator`. Each backend's probe maps the engine-wide name to its own function. A fixture also states the precision each backend computes in, and the kernel's arguments and outputs with what each buffer is indexed by and holds (binary32, binary64, a mask, or an unsigned 32-bit index). A buffer is indexed by the faces of the grid, its sites, or its faces and then its sites; by one value; by a list, as many values as the case gives, such as the entries of a schedule or one value a port; by the active sites of a system that holds unknowns at some sites alone, in ascending order of the site, whose number the case states as `active sites`; by the active slots, six values an active site, along `x`, `y`, and `z` in turn, down and then up; or by `cells of n`, `n` values for each of the case's cells, whose number the case states as `cells`. Each case gives a grid, the inputs, and for every output value the exact rational value of the specification and a bound `B` on the magnitudes of the terms that make it. Inputs are exact in the type the kernel reads.

The test reads every fixture, runs the kernel on each backend device through that backend's probe for the fixture's subsystem, the directory the fixture is in, and passes when every value lies within `γ_k B`, where `γ_k = k u / (1 - k u)`, `k` is the output's number of roundings, and `u = 2⁻ᵖ` for the precision the contract states for the backend. The flow subsystem's probes are `cpp/cpu/cpu_kernel_probe.cpp`, `metal::FlowSolver::probe`, and `cuda::probe_flow_kernel`; the drift subsystem's are `probe_cpu_drift_kernel` in the same CPU file, `metal::CellKernels::probe`, and `cuda::probe_drift_kernel`. The bound holds for any order of summation and with or without fused multiply-add, so the backends need not agree with each other bit for bit. A value whose bound is zero must be exact. The test holds each exact value as the unevaluated sum of two binary64 numbers, within about `2⁻¹⁰⁶` of it in relative terms, so a value computed in binary64 is compared with the exact value and not with its rounding; it refuses a fixture whose numerators or denominators exceed `2⁵³`, which binary64 does not hold exactly. The CPU runs the function its own solver calls. A contract of host code that every backend shares, such as the length of a step of a flow with inertia, a port's schedule, or the combination of port flows, names only the CPU's function, and only the CPU runs it.

Metal has no binary64. Where the other backends compute a kernel in binary64, Metal computes it in double-word arithmetic, each value the unevaluated sum of two binary32 words, with the algorithms of Joldes, Muller, and Popescu (2017). Each of its operations on pairs is within a relative `c u²` of the exact operation on its computed operands, for `u = 2⁻²⁴` and a constant `c` of at most 7, below `8u² = 2⁻⁴⁵`, so a contract states Metal's precision for such a kernel as `p = 45` and counts each pair operation as one rounding, as binary64 counts each of its own. `lean/MicroSimulator/Contract/Flow/DepthOperator.lean` states the constants of each operation and the conditions the bounds need.

The flow fixtures use three cases: a 6-by-7-by-2 channel with an obstacle and spacings `3/4`, `5/4`, and `1/2`; a 5-by-4-by-1 grid one site deep; and an open 3-by-3-by-3 cube. Values are given on faces and sites the kernel should not read as well, so every value it does read is tested. The drift fixture uses five cases of its own, an open box, a channel with obstacles, two shears with a step, and a shear across, each with a few cells placed so that every point a free cell samples has coordinates and corner weights the kernel computes exactly, and so takes the specification's branches. The Lean workflow regenerates the fixtures and fails if they differ from the committed ones, and checks that each backend's probe names every fixture's kernel.

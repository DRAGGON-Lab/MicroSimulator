# Testing and validation

MicroSimulator tests observable scientific behavior at several levels, from individual numerical operations to complete application workflows. CPU is the readable numerical reference, Metal is the supported Apple GPU backend, and CUDA is the native NVIDIA backend under active development. A backend is supported only when its own implementation passes the same contracts without silently falling back to another backend.

## Validation layers

Backend-affecting work is checked in the following order:

1. State the governing equation and discrete algorithm.
2. Add focused CPU unit tests.
3. Add a shared scenario with declared tolerances.
4. Implement the Metal and CUDA paths independently.
5. Run the shared scenario on real backend hardware.
6. Compose the feature into application tests.
7. Add scaling, sanitizer, and long-run tests after correctness is established.

Passing compilation is necessary but not sufficient. GPU conformance always means execution on the corresponding hardware, and a complete application claim additionally requires the Python, checkpoint, viewer, and analysis workflows.

## Mechanics verification

[ADR 0040](decisions/0040-effective-mechanics.md) specifies one contact law across CPU, CUDA and Metal. The [analytical probes](mechanical-response.md#what-the-engines-actually-compute) check that the solver obeys it. A force limit must survive rotation, recruitment at rest must preserve tension, and reversible strain alone must cause zero growth-linked exchange. A rod held between two plates checks that the axial load balances drag on the growing rod under linear and exponential growth responses at two wall stiffnesses. The [container tests](../../python/tests/test_mechanical_response.py) check a rod whose poles touch both rigid plates. Six planes, a box and a cylinder with distant side walls must give four groups, twelve occupied sites and the same axial load and growth. The [native test](../../tests/conformance/contact_dynamics_conformance_test.cpp) places just one end within reach of a cylinder barrel while both touch the floor.

The [spring test](../../python/tests/test_mechanical_response.py) repeats recruitment at 0 and 2,000 µm. After checkpoint restart, a 0.00001 µm extension must produce the expected force and 0.00003 µm must cause rupture. Both extensions are smaller than the coordinate spacing at 2,000 µm. The [placement tests](../../python/tests/test_division_orientation.py) compare daughter poses at division and after motion with a redundant plane, a distant ceiling, a box floor and a cylinder cap. They also check a corner, a blocked turn and a narrow wedge.

Two tests force a [model step](../engine/mechanics.md#order-within-a-step) to fail. One rejects a [chemistry update after division and removal](../../python/tests/test_model.py). The other rejects a [reported quantity after transport and reservoir exchange](../../python/tests/test_reservoirs.py). Both compare checkpoints before and after rejection, then compare a smaller retry with a clean run.

The following evidence applies to [revision `5a71e2b`](https://github.com/DRAGGON-Lab/MicroSimulator/commit/5a71e2b9eb65234bc260bfdfd770a982a3274c1f). Each row states what ran on that backend.

| Backend | Evidence | Scope |
| --- | --- | --- |
| CPU | Local numerical probes, native conformance and [Linux tests with ThreadSanitizer](https://github.com/DRAGGON-Lab/MicroSimulator/actions/runs/49394832919) | Reference for the channel and colony comparisons below |
| Metal | Local device execution of the response probes, plate balance, restart checks and CPU–Metal trajectory comparison | The Metal-enabled native suite passed all 54 tests |
| CUDA | [Native compilation](https://github.com/DRAGGON-Lab/MicroSimulator/actions/runs/49394832930) and [Linux wheel build](https://github.com/DRAGGON-Lab/MicroSimulator/actions/runs/49394832981/job/152028470747) | No NVIDIA device was available. Runtime agreement remains unverified |

Run the probes on the available devices and the focused tests from the repository root.

```sh
uv run python scripts/assess_mechanics.py
uv run pytest python/tests/test_mechanical_response.py python/tests/test_checkpoint.py python/tests/test_division_orientation.py
```

To require a particular device, add `--backend cpu`, `--backend metal` or `--backend cuda` to the probe command. The [CUDA gate](#cuda) describes the full device check.

## Channel calibration

[Yang et al.](https://doi.org/10.3389/fmicb.2018.00871) reported a 44% rise in doubling time at the closed end between channels of length 15 and 50 µm. The [CPU benchmark](../../python/tests/test_mother_machine.py) uses the inverse of the mean growth fraction as a proxy for doubling time. Its effective strength of **215 pN per link** was fitted to that one ratio. The previous 520 pN fit pooled ten sites across all walls at a pole. Each supporting wall now has ten sites at that pole, and recruitment and rupture can occur during a step. This changes how many links carry load and for how long. Neither strength is an engine default.

For each 0.5 min step, divide the accepted rest-length increment by $gR\Delta t$ with growth rate $g$ and initial rest length $R$. Average over the last 300 of 600 steps to obtain $G$. The final substep's axial load alone misses earlier intervals between attachment events. This benchmark uses a linear response to load. The [mechanics chapter](../engine/mechanics.md#what-a-dead-end-channel-establishes) gives the stiffnesses and friction-only control.

| Channel length (µm) | 15 | 30 | 50 | 75 | 100 | 150 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mean fraction of unloaded growth $G$, seed 1 | 0.8791 | 0.7712 | 0.6048 | 0.3930 | 0.1863 | 0.0113 |

The fitted ratio $G(15)/G(50)$ was 1.453 against the target of 1.44. At 30, 50 and 75 µm the largest absolute deviation from the line through $G(15)$ and $G(100)$ was 0.0144. This regression tests approximate linearity of the simulated **growth fraction**. The reported short-channel trend concerns **doubling time**. A single seed and time average cannot establish the timing of growth arrest and recovery in long channels.

```sh
uv run pytest python/tests/test_mother_machine.py
```

The 150 µm simulation took about 20 minutes on one local CPU thread. For the table the six lengths ran in separate processes. Both channel tests passed on the combined results. The friction-only control ran separately.

## Division and colony geometry

The [division orientation benchmark](division-orientation.md) checks draws at placement and samples simulated colonies at the imaging cadence. All 48 exact-inheritance controls stayed straight. All 336 nonzero-turn cases spread laterally. The tutorial preset still leaves sisters too closely aligned at the first image. [Splitting the observed angle range](division-orientation.md#can-a-larger-turn-explain-the-observations) shows why a larger turn can match one statistic while missing the distribution.

The [sister comparison](sister-mechanics.md#can-the-engine-reproduce-sliding) uses 19 of 32 recorded colonies. The conditional replay supplies later lengths and duration. Stronger attachment at the inherited ends reduces the error in center distance but predicts approach in all 19 pairs, including the two that separated. In the [founder forecasts](sister-mechanics.md#what-can-we-predict-from-a-founder) the omitted colony supplies only its initial length. Both nonzero turn scales miss the two separations. With direct lengths and the half-scale turn, the visible two-cell interval averages 42.5 minutes against 23.7 observed. These are internal cross-validation results. No independent collection established a biological default.

See the [orientation commands](division-orientation.md#reproduce-the-measurements) and [recording and replay commands](sister-mechanics.md#reproduce-the-comparison) to reproduce the two studies.

## Microfluidic models

Validation of the microfluidic models combines analytic checks of the flow with coupled experiments in a device:

- The [flow benchmarks](../engine/flow.md#what-the-benchmarks-establish) compare plane and square ducts, layered Brinkman flow, shallow flux routing, and agreement between the shallow and resolved solvers in a thin-gap regime that both describe.
- The [conservation check](../engine/growth.md#a-conservation-check) measures nutrient penetration, growth of an attached population, boundary budgets, and sensitivity to grid spacing, time step, and the interval between flow solves.
- The models in the [devices guide](../guides/devices-and-flow.md) compose walls, transport, growth, division, cell drift, washout, and continuation from a checkpoint.

These checks address numerical behavior under explicit assumptions. The conservation check excludes division, mechanics, and detachment, and the device models exercise the broader workflow. Calibration against an experiment requires further evidence for the chosen geometry, boundary conditions, biological rates, and empirical resistance parameters.

## Documented commands

[`test_tutorial_commands.py`](../../python/tests/test_tutorial_commands.py) executes the marked command blocks of the [command line reference](../reference/command-line.md) through every installed shell, and checks that the commands and links in the published pages are valid:

```console
uv run --no-sync python -m pytest python/tests/test_tutorial_commands.py -v
```

POSIX examples run in `sh`, Bash, and Zsh where installed, and PowerShell examples run in `pwsh` 7.3 or newer with `$PSNativeCommandArgumentPassing = 'Standard'`. A missing shell or an unavailable GPU is reported as skipped and never counted as a pass. Setting `MICROSIMULATOR_COMMAND_REPORT` to a new directory keeps a JSON report per shell. A command that succeeds here shows that the command line behaves as documented, and backend support still requires the conformance gates below.

## Backend contract

Every test-enabled build runs the shared scenarios against every enumerated device compiled into that build. `backend_contract_conformance` requires each constructed device to advertise growth, species, contacts, mechanics, constraints, signals, coupled rates, depth-averaged flow, and resolved flow. Capability guards in individual tests may help diagnose partial development builds, but they cannot turn a missing capability into a green complete-backend result.

`trajectory_conformance` composes coupled rates and transport, contact and constraint geometry, fixed-cell mechanics, integration, and division over three steps. It catches cross-feature errors that isolated one-step tests cannot expose. The exact scenarios, problem sizes, and numerical tolerances are maintained in the [conformance test reference](../../tests/conformance/README.md).

## Worked examples

`worked_examples` compares the kernels of the flow solvers with exact values from the [Lean library](../../lean/README.md), and not with the CPU, so it can find an error that every backend shares. It reads the files under `tests/examples/` and allows each backend only the error that rounding can explain. It runs in every test-enabled build and needs no Lean toolchain:

```console
ctest --test-dir build -R worked_examples --output-on-failure
```

[Changing an engine kernel](../../lean/CONTRIBUTING.md#changing-an-engine-kernel) describes what a change to one of these kernels has to bring with it, and [the Lean formalization](../engine/formalization.md) introduces the library. The examples are also a convenient way to develop a kernel, because the test prints the first wrong values beside the exact ones. They check the kernels on chosen inputs; [proving the kernels correct](decisions/0039-lean-mathematics.md#verifying-the-kernels) is future work.

## CPU and Metal

CPU and Metal use both a native C++ test run and an application-level test run.

```console
scripts/run_metal_conformance.sh
scripts/run_metal_application_conformance.sh
```

The native gate performs a fresh Metal-enabled build, constructs every enumerated device, compiles every embedded MSL library, and runs the complete CTest suite. The application gate builds the Python extension with Metal enabled, and runs the full Python suite, whose backend-parametrized tests execute on CPU and every Metal device.

Together, these gates cover:

- growth, equal and asymmetric division, stable identity, and lineage;
- cell contacts, plane, sphere, box, and cylinder constraints, full-capsule finite-obstacle contact, fixed cells, and contact dynamics;
- species, signal transport, Forward Euler, Crank-Nicolson, backward Euler, and coupled rates;
- depth-averaged Hele-Shaw/Darcy flow and resolved MAC Stokes-Brinkman flow;
- checkpoint round trips, exact model resume from a checkpoint alone, and random draws that repeat from the model's seed;
- batch execution, stopping rules, output collision handling, and runs from Model and Run documents;
- scene capture and validation;
- Parquet/Zarr analysis export, native contact derivation, and verified Polars recipes.

Each runner requires a clean source tree and writes a checksummed test record containing the exact commit, device and toolchain inventory, configure/build logs, JUnit results, and final status. The manual `Metal conformance` workflow runs the same commands on a self-hosted macOS runner carrying the `metal` label.

## CUDA

CUDA uses three distinct checks:

```console
scripts/run_cuda_compile_check.sh
scripts/run_cuda_conformance.sh
scripts/run_cuda_application_conformance.sh
```

The compile check mounts the source read-only in an ephemeral CUDA 12.8.1 development container, builds every native target, lists the registered tests, and records the image and compiler versions. It is a source/link portability check and does not require an NVIDIA driver or device.

The native conformance runner requires an NVIDIA GPU. `cuda_runtime_gate` prevents a CUDA-enabled build from succeeding through CPU-only execution, and the runner records the GPU inventory, compute capability, driver, toolkit, clean-build logs, JUnit output, result, and checksums.

The application runner builds the Python extension with CUDA enabled, requires a runtime device, and runs the full Python suite, whose backend-parametrized tests execute on CPU and every enumerated CUDA device. It covers exact model resume, live scene semantics, and analysis export with native cell and constraint contact derivation.

The hosted `CUDA compile check` workflow runs for pull requests and `master`. Hardware and application checks are manually dispatched to a self-hosted Linux x64 runner carrying the `gpu` label so untrusted pull-request code is not executed automatically on a persistent GPU host. CUDA support across an NVIDIA architecture requires all three checks on the release commit.

## What the tests cover

The Python and C++ suites exercise more than numerical parity:

- Species fixtures cover schema validation, initialization, inheritance, plan topology, effective-volume dilution, simultaneous updates, and all typed instruction operations.
- SBML fixtures cover supported Level 3 Version 2 Core symbols and operators, ordered metadata, local and global parameters, stoichiometry, and explicit rejection of unsupported semantics.
- Signal fixtures cover mass conservation, fixed reservoirs, periodic upwind advection, reduced dimensions, 3D interpolation, nonuniform affine sources and losses, stability rejection, checkpoint round trips, and diagnosed solver convergence.
- Coupled fixtures cover old-field sampling, post-growth intracellular rates, amount-to-voxel conversion, repeated scatter destinations, empty colonies, and failure atomicity.
- Contact and contact dynamics fixtures cover sparse and dense candidate staging, coincident cells, stable ordering after slot reuse, complementarity of the solved contact forces, agreement with the CPU solution, iteration limits, buffer growth, fixed cells, and the chamber and colony trajectories.
- Checkpoint fixtures compare every persisted field before continuing execution and reject corrupt, malformed, non-finite, duplicate, unknown, or unsupported data.
- Batch fixtures cover seed reproducibility, model and document digests, periodic output names, stopping rules, document-relative output paths, and collision preflight.
- Scene and frame fixtures, shared with the desktop app's tests, cover strict cross-language decoding, RFC 8785 digests, browser-safe identities, coloring, and signal slicing.
- Analysis fixtures read generated Parquet and Zarr artifacts back, verify schemas and provenance, and test geometry, species, contact, lineage, and signal recipes at boundary cases.

## Backend support policy

Pull requests must not claim backend support when an implementation invokes the CPU reference or transfers full state to the host to complete a device operation. Every hardware runner must use a clean build and retain its machine-readable results. A backend-affecting change invalidates evidence from an earlier commit and requires the corresponding gate to run again.

## Released packages

[Releasing the Python package](releasing.md) describes how the wheels and the source distribution are built, run, and published.

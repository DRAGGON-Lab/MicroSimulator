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

## Microfluidic models

Validation of the microfluidic models combines analytic checks of the flow with coupled experiments in a device:

- The [flow benchmarks](../engine/flow.md#what-the-benchmarks-establish) compare plane and square ducts, layered Brinkman flow, shallow flux routing, and agreement between the shallow and resolved solvers in a thin-gap regime that both describe.
- The [conservation check](../engine/growth.md#a-conservation-check) measures nutrient penetration, growth of an attached population, boundary budgets, and sensitivity to grid spacing, time step, and the interval between flow solves.
- The models in the [devices guide](../guides/devices-and-flow.md) compose walls, transport, growth, division, cell drift, washout, and continuation from a checkpoint.

These checks address numerical behavior under explicit assumptions. The conservation check excludes division, mechanics, and detachment, and the device models exercise the broader workflow. Calibration against an experiment requires further evidence for the chosen geometry, boundary conditions, biological rates, and empirical resistance parameters.

## Convergence of a whole model

The [Lean library](../../lean/ROADMAP.md#convergence) proves that runs of a document approach its solution when the lattice, the step, and the errors of the solves go to zero together, for models of which almost every history meets its events cleanly. That theorem is about real numbers and about any run that meets its conditions. [`run_convergence_study.py`](../../scripts/run_convergence_study.py) asks what the engine does. It runs a small version of the [microfluidic trap](../../examples/microfluidic_trap.py), with flow that the cells stir, a nutrient that they take up, contact, and three divisions, and halves the spacing, the step, and the tolerances from one level to the next:

```console
uv run python scripts/run_convergence_study.py
uv run python scripts/run_convergence_study.py --hold-tolerances
```

The first level has a spacing of 1 × 1 × 0.75 µm and a step of 0.04 minutes. Each row compares two runs at 1.6 minutes in the quantities that the theorem bounds: the largest difference in the center, direction, or length of a cell, the largest in what a cell hears, and the difference of the nutrient by amount, as a share of all of it.

| Levels | Cells | Heard | Amount |
| --- | --- | --- | --- |
| 0 to 1 | 0.115 | 0.0029 | 0.0067 |
| 1 to 2 | 0.062 | 0.0010 | 0.0045 |
| 2 to 3 | 0.025 | 0.0004 | 0.0026 |

All three fall at every refinement. With the default tolerances held fixed, the first two rows are the same to within a few percent, so at these spacings the discretization decides the error and not the solvers. The amount falls most slowly because nearly all of its error lies in the last few micrometers before the outlet, where the nutrient drops to zero in a thin layer. The fourth level takes about a quarter of an hour on the CPU backend, so the script runs three unless `--levels 4` is given.

The script also measures three errors that the theorem asks to vanish. The level that the fluid meets at a port differs from the stated one by at most 6.1, 4.8, 3.6, and 2.6 at the four levels, always in the first step, when a medium at 10 meets an outlet at 0. It falls more slowly than the step does, at a rate that approaches its square root. The volume that a site gains by the solved flow stays below $4 \times 10^{-4}$ of its own per minute and does not fall, because the flow is stored in binary32. What the signal solves leave in one step, per unit of time, grows from $3 \times 10^{-4}$ to $1.2 \times 10^{-2}$, again in the first step, while its sum over the run stays below $4 \times 10^{-5}$ on the first three levels. The last two show that binary32 runs meet the conditions of the theorem down to a small error and not to zero.

This is evidence from one model, and it covers no jump of a schedule, no reservoir, and no `van_leer` advection.

## Continuous integration

The [`CI`](../../.github/workflows/ci.yml) workflow runs on every pull request and every push to `master`, and runs the checks that the change can affect. An edit to a page of the website cannot change what a kernel computes, so it runs the website's checks alone, while an edit to `cpp/core/` runs those of the engine and of everything built on it. Which paths each check reads is written in [`scripts/ci_scope.py`](../../scripts/ci_scope.py), and what a change would run can be asked of it:

```sh
git diff --name-only --no-renames origin/master | python3 scripts/ci_scope.py
```

A path that the table does not place runs everything, and the pre-commit hooks fail until it has a place. Changing the workflow or the table also runs everything.

| Job | Checks |
| --- | --- |
| `hooks` | Formatting, linting, and [kernel coverage](../../tests/conformance/README.md#coverage), for every change |
| `python` | The type check, and the Python suite on the CPU |
| `native` | The C++ build with warnings as errors, and the CTest suite on the CPU |
| `metal` | The native gate on a hosted macOS runner, and for some changes the application gate |
| `cuda-compile` | That the CUDA backend compiles and links |
| `lean` | The proofs, their axioms, the linters, and that the committed worked examples are what the library evaluates to |
| `rust`, `node`, `typescript`, `desktop`, `website` | The builds and tests of each front end |

The last job, `CI passed`, succeeds when every check in scope did, and fails if one was skipped for any other reason.

The application gate runs the Python suite on Metal, which is slow on a hosted runner. A pull request runs it only when it changes the Metal backend, the kernel code the backends share, or the Python bindings. A change to the rest of the engine or to a Python test meets that suite when it reaches `master`, so a failure there can come from a pull request that was green. The `Metal conformance` workflow can be started by hand on a branch to run it sooner.

No hosted runner has an NVIDIA GPU, so a green run says nothing about the results of the CUDA kernels. [`scripts/gpu.py`](gpu-jobs.md) runs them on a rented GPU.

## Documented commands

[`test_tutorial_commands.py`](../../python/tests/test_tutorial_commands.py) executes the marked command blocks of the [command line reference](../reference/command-line.md) through every installed shell, and checks that the commands and links in the published pages are valid:

```console
uv run --no-sync python -m pytest python/tests/test_tutorial_commands.py -v
```

POSIX examples run in `sh`, Bash, and Zsh where installed, and PowerShell examples run in `pwsh` 7.3 or newer with `$PSNativeCommandArgumentPassing = 'Standard'`. A missing shell or an unavailable GPU is reported as skipped and never counted as a pass. Setting `MICROSIMULATOR_COMMAND_REPORT` to a new directory keeps a JSON report per shell. A command that succeeds here shows that the command line behaves as documented, and backend support still requires the conformance gates below.

## Conformance

Every test-enabled build runs the shared scenarios against every enumerated device compiled into that build.

`trajectory_conformance` composes coupled rates and transport, contact and constraint geometry, fixed-cell mechanics, integration, and division over three steps. It catches cross-feature errors that isolated one-step tests cannot expose. The exact scenarios, problem sizes, and numerical tolerances are maintained in the [conformance test reference](../../tests/conformance/README.md).

## Worked examples

`worked_examples` compares the engine's kernels with exact values from the [Lean library](../../lean/README.md), and not with the CPU, so it can find an error that every backend shares. It reads the files under `tests/examples/` and allows each backend only the error that rounding can explain. It runs in every test-enabled build and needs no Lean toolchain:

```console
ctest --test-dir build -R worked_examples --output-on-failure
```

The examples cover the operators and solves of the flow, the drift of cells, a step of transport, growth and dilution, the binding of links, and a substep of the contact dynamics at given forces. [The coverage list](../../tests/conformance/README.md#coverage) names the kernels that have none.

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
- species, signal transport by backward Euler, and coupled rates;
- depth-averaged Hele-Shaw/Darcy flow and resolved MAC Stokes-Brinkman flow;
- checkpoint round trips, exact model resume from a checkpoint alone, and random draws that repeat from the model's seed;
- batch execution, stopping rules, output collision handling, and runs from Model and Run documents;
- scene capture and validation;
- Parquet/Zarr analysis export, native contact derivation, and verified Polars recipes.

Each runner requires a clean source tree and writes a checksummed test record containing the exact commit, device and toolchain inventory, configure/build logs, JUnit results, and final status. The `Metal conformance` workflow runs the same commands on a hosted macOS runner, as [continuous integration](#continuous-integration) describes.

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
- Signal fixtures cover mass conservation, fixed reservoirs, upwind advection through a face velocity field, reduced dimensions, 3D interpolation, nonuniform affine sources and losses, checkpoint round trips, and diagnosed solver convergence.
- Coupled fixtures cover old-field sampling, post-growth intracellular rates, amount-to-voxel conversion, repeated scatter destinations, empty colonies, and failure atomicity.
- Contact and contact dynamics fixtures cover sparse and dense candidate staging, coincident cells, stable ordering after slot reuse, complementarity of the solved contact forces, agreement with the CPU solution, iteration limits, buffer growth, fixed cells, and the chamber and colony trajectories.
- Checkpoint fixtures compare every persisted field before continuing execution and reject corrupt, malformed, non-finite, duplicate, unknown, or unsupported data.
- Batch fixtures cover seed reproducibility, model and document digests, periodic output names, stopping rules, document-relative output paths, and collision preflight.
- Scene and frame fixtures, shared with the desktop app's tests, cover strict cross-language decoding, RFC 8785 digests, browser-safe identities, coloring, and signal slicing.
- Analysis fixtures read generated Parquet and Zarr artifacts back, verify schemas and provenance, and test geometry, species, contact, lineage, and signal recipes at boundary cases.

The [model tests](../../python/tests/test_model.py) force contact and chemistry failures after division and removal. The [reservoir tests](../../python/tests/test_reservoirs.py) reject a reported quantity after transport and reservoir exchange. Both check that a failed [model step](../engine/mechanics.md#order-within-a-step) preserves the last accepted checkpoint byte for byte and that retrying with a smaller step matches a clean run.

## Backend support policy

Pull requests must not claim backend support when an implementation invokes the CPU reference or transfers full state to the host to complete a device operation. Every hardware runner must use a clean build and retain its machine-readable results. A backend-affecting change invalidates evidence from an earlier commit and requires the corresponding gate to run again.

## Released packages

[Releasing the Python package](releasing.md) describes how the wheels and the source distribution are built, run, and published.

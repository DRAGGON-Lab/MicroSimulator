# ADR 0001: independent native Metal and CUDA backends

- Status: accepted
- Date: 2026-08-15

## Context

Coupling simulation modules through device contexts, queues, arrays, and raw buffer handles ties every module to one GPU API's ownership model and keeps important spatial and reduction work on the host.

MicroSimulator must run the same scientific model on Apple GPUs through Metal and on NVIDIA GPUs through CUDA while allowing each platform to use its native execution and memory model.

## Decision

The shared engine is C++23. It owns model semantics, state transitions, execution ordering, events, observations, and checkpoints.

There are three independent compute backends:

1. CPU: readable reference behavior and numerical diagnosis.
2. Metal: Metal-cpp host implementation and MSL kernels.
3. CUDA: CUDA C++ host implementation and CUDA kernels.

The backend contract exposes domain operations such as advancing growth, constructing contacts, solving mechanics, and advancing fields. It does not expose a generic kernel launcher or a supposedly portable device buffer.

Static mechanics and field kernels are handwritten for each GPU. A typed biological model representation may generate native CUDA and MSL rate functions so model authors do not have to duplicate algebraic equations.

What the backends must agree on is defined once and consumed by all of them:

- **Rate opcodes** are listed in `cpp/include/microsimulator/rate_ops.def`. The list expands into the C++ `RateOp` enumeration that the CPU and CUDA interpreters switch on and into the `rate_op_*` constants that the Metal shaders switch on.
- **Numeric constants** used by more than one implementation are listed in `cpp/shared/constants.def`.
- **Structures passed between the host and Metal shaders** are declared in `cpp/shared/device_types.h` and, for a contact dynamics substep, `cpp/shared/contact_step_layout.h`, written in the subset common to C++ and MSL. The host includes the file and the build concatenates it ahead of every shader source. CUDA shares its structures between host and device code through its `.cuh` headers.
- **Iterative solver loops** live in `cpp/core`: `conjugate_gradient.hpp` for the flow pressure and momentum solves, `mechanics_solver.hpp` for contact mechanics, and `signal_jacobi.hpp` for implicit signal steps. Each backend supplies the vector operations over its own storage; the iteration, stopping rule, and failure reporting are common code. A device backend keeps an iteration on the device between host waits. CUDA runs a whole contact solve as one launch whose blocks wait for each other. Metal runs one of up to 4,096 rows whole in one threadgroup; a larger one spreads over the device in batches of steps, each step a response, a projected step whose terms each threadgroup sums, further sums of those partial sums, and a record of the step that applies the stopping rule on the device. Both paths sum in the same fixed tree, so they give the same result. A depth-averaged pressure solve of up to 65,536 sites runs whole in one Metal threadgroup. Implicit signal sweeps run in batches of 16, each sweep checking its residual on the device and the rest of the batch doing nothing once one meets the threshold, so a step waits for the host about once.

No backend may silently fall back to another backend. Unsupported backends fail during construction with a diagnostic that names the missing capability. Backends enumerate their native devices, accept an explicit zero-based device index, and report the selected index with the device name. CUDA reactivates its owned device before every operation so multiple simulations cannot accidentally inherit another instance's process-thread selection.

## Consequences

- Kernel implementations are duplicated intentionally.
- Scientific definitions, fixtures, invariants, and tolerances are shared.
- Each vertical feature slice must pass CPU, Metal, and CUDA conformance before it can be marked backend-complete.
- Metal and CUDA may fuse and schedule operations differently.
- Cross-device bitwise equality is not required; discrete event equality, specified tolerances, residual criteria, and statistical validation are.

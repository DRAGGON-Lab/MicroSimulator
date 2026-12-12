# ADR 0039: kernels held to a specification in Lean

- Status: accepted
- Date: 2026-12-12

## Context

Each backend implements every kernel on its own ([ADR 0001](0001-native-backends.md)), and the shared scenarios compare Metal and CUDA with the CPU. That comparison cannot find an error all three share, and its tolerances are chosen by hand: wide enough to pass, they can also pass a kernel that is wrong by a little. The flow solvers have in addition grown conditions that tests sample and do not settle, such as when a system has one solution.

## Decision

**The mathematics is stated and proved in Lean, in this repository.** The library in [`lean/`](../../../lean/README.md) defines the discrete equations and proves their properties over the real numbers. Keeping it beside the engine lets one change carry a kernel, its specification, and its test.

**Kernels stay hand-written.** The specification is a definition Lean can evaluate, and code is not generated from it. The backends differ in memory layout, precision, and launch shape for the sake of speed, which a generator would have to reproduce.

**A contract joins the two by a test.** An oracle evaluates each specification over the rationals and writes fixtures, which are committed. The engine's tests compare each backend with them within a bound counted from the kernel's roundings, so a tolerance is derived and not chosen. Committed fixtures mean that building and testing the engine needs no Lean.

**A contract names functions and files.** A script checks that they exist on every change to `cpp/`, so a renamed kernel fails at once and a contract cannot come to describe code that is gone.

**The flow solvers come first.** They have the most conditions on their solutions and the most code that differs between backends.

## Consequences

- A change to what a contracted kernel computes starts with its specification and reaches all three backends. A change to how it computes it changes the contract only if it adds roundings or renames a function. The [contributing guide](../../../lean/CONTRIBUTING.md#changing-a-kernel-that-has-a-contract) gives the cases.
- The proofs are about the specification, and the code is tied to it on the fixtures' inputs alone. [Verification](../../engine/verification.md#what-this-leaves-out) states the limits for readers.
- A fixture tests only what its inputs exercise, so a new contract is tried against deliberate errors in the kernel.
- Contributors who change a specification need a Lean toolchain. Everyone else does not.
- CUDA and Metal results need runs on their hardware, as every conformance claim does.

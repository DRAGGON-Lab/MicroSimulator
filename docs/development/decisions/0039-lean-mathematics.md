# ADR 0039: the mathematics stated and proved in Lean

- Status: accepted
- Date: 2026-12-12

## Context

Each backend implements every kernel on its own ([ADR 0001](0001-native-backends.md)), and the shared scenarios compare Metal and CUDA with the CPU. That comparison cannot find an error that all three share. The flow solvers also depend on conditions that tests can sample but not settle, such as when a system of equations has one solution.

Two different questions are involved. One is about the mathematics: whether the equations have a solution, whether there is only one, and whether a scheme conserves what it should. The other is about the code: whether a kernel computes the quantity that the equations call for. An answer to one is not an answer to the other. A kernel can be proved to apply a matrix correctly when the system that the matrix belongs to has no solution, and a theorem about the system says nothing about a kernel that applies the wrong matrix.

The mathematics comes first, because the second question cannot be asked without it. To prove a kernel correct, one has to state what it should compute, and that statement is a definition of the kind this library holds.

Lean can do more than one thing with such a definition. It can reason about it and, with exact fractions, evaluate it. It could also hold a copy of each kernel, with the copies proved correct, but that leaves a fourth implementation to keep in step and still proves nothing about the code that runs. And the kernels could be generated from Lean, but the backends differ in memory layout, precision, and launch shape for the sake of speed, and a generator would have to reproduce all of that.

## Decision

**The library in [`lean/`](../../../lean/README.md) is about the mathematics and not about the code.** It defines each quantity of the model once, proves what is true of it over the real numbers, and evaluates the same definition over the rational numbers on small worked examples. It does not mention kernels, buffers, or backends.

**The worked examples are tests for the kernels.** They are committed as JSON. A C++ test runs each backend on their inputs and allows only the error that rounding can explain. The test's own table says which kernel computes which quantity. This is testing, and the documentation never calls it verification. It is also a good way to develop a kernel: the examples are small enough to follow by hand, they run in seconds on every backend, and the test reports the values that are wrong beside the exact ones.

**Kernels stay hand-written.**

**Formally verifying the kernels is future work.** The worked examples are how kernels are checked today, and not the last word on how they should be. The aim is to prove, in time, that the kernels compute what the library defines.

**The flow solvers come first.** They have the most conditions on their solutions and the most code that differs between backends.

## Consequences

- A faster or rearranged kernel needs no change in Lean. A kernel that is meant to compute something else starts with the definition, and the theorems that fail to compile show what the change costs.
- The proofs say nothing about the code directly. The examples tie the two together on their inputs alone, so a new example is tried against deliberate errors in the kernel.
- Building and testing the engine needs no Lean toolchain. Changing a definition or an example does.
- CUDA and Metal results need runs on their hardware, as every conformance claim does.

## Verifying the kernels

For the momentum operator, a proof about a kernel would say that for every grid and every input that does not overflow, the compiled code stays within its buffers, has no data races, terminates, and writes values within a stated rounding error of `A u`. The matrix `A` is the one in [`Momentum.lean`](../../../lean/MicroSimulator/Flow/Resolved/Momentum.lean), so the theorems about it would then hold, up to that error, of what the kernel computes. Such a proof has three parts: a formal account of what the compiled code means, a proof that its arithmetic on indices, neighbors, and walls amounts to the matrix over the real numbers, and a bound on the rounding.

Not every kernel needs one. The error of a flow solve is bounded by its residual, whatever iteration produced the answer ([`SolveError.lean`](../../../lean/MicroSimulator/Flow/Resolved/SolveError.lean)). If verified kernels compute the final residual, the preconditioner can remain unverified.

The tools differ a great deal between the backends. This is their state in December 2026, from their own documentation. None has been tried on these kernels.

- **CUDA.** [TensorLean](https://github.com/TensorLean/TensorLean) proves properties of the PTX that the CUDA compiler produces: that a kernel has no data races, that it terminates, and that its results are within a tolerance of a specification over the real numbers. Its semantics of PTX is written in Lean, and it relies on two SMT solvers as well. [Its authors](https://arxiv.org/abs/2612.05654) report proofs for 1,180 instances of production kernels. They exclude kernels in which the threads of a group branch differently depending on data, and the kernels here branch on masks of the faces and sites, so whether it applies is the first thing to find out.
- **C++.** No tool was found that verifies C++ with floating point in Lean. [BRiCk](https://github.com/bluerock-io/BRiCk) gives a semantics to C++ itself, but in Rocq, where the theorems of this library are not available. [Clift](https://github.com/eisbaw/Clift) brings C into Lean without floating point. [VeIR](https://github.com/opencompl/veir) builds compiler infrastructure for LLVM's intermediate representation in Lean, which could become a route from compiled C++. [Aeneas](https://github.com/AeneasVerif/aeneas) is the most developed path from source code to Lean, but it takes Rust.
- **Metal.** No formal semantics was found for the Metal language or for what it compiles to.
- **Rounding.** [FloatLib](https://github.com/lean-dojo/FloatLib) and [FloatSpec](https://github.com/Beneficial-AI-Foundation/FloatSpec) formalize floating-point arithmetic in Lean. Either could turn the rounding bound that the tests assume into a theorem about each definition, which is useful for every backend and does not depend on the rest.

This work becomes worth starting when a tool accepts one of the kernels as it is written, with its branches and its floating-point arithmetic, or needs only small changes to it. The momentum operator in CUDA is the natural first trial, because each thread writes one value and none waits for another. The worked examples stay useful afterwards. They are the only exact check on a backend that has no such tool, and they run the whole path through the compiler, the driver, and the hardware, which a proof has to take on trust.

# Verification

A simulation can be wrong in three ways. Its equations may not describe the experiment, its numerical method may not solve its equations, and its code may not carry out its method. This page is about the second and third. It describes how the mathematics of the engine is written down and proved in [Lean](https://lean-lang.org), a language whose compiler checks proofs, how the engine's kernels are tested against those definitions, and what neither covers.

The [Lean library](../../lean/README.md) is in the same repository as the engine and is checked on every change to it. It is a tool for developing the engine: no model needs it, and no release contains it.

## What is proved

The library defines the discrete equations that the engine's chapters describe and proves properties a simulation is trusted for. A proof covers every grid, every size, and every value that meets its hypotheses, where a test covers the cases someone chose.

| Part | Proved, over the real numbers | Theorem |
| --- | --- | --- |
| [Resolved flow](flow.md#resolved-flow) | The discrete system has exactly one velocity for every forcing, where all the fluid is joined to a wall or a drag and no wall stands between sites | [`existsUnique_isBlockSolution_force`](../../lean/MicroSimulator/Flow/Kernels/Resolved/BlockSystem/Bridge.lean) |
| [Shallow flow](flow.md#shallow-flow) | The system has exactly one pressure where every column connects to an opening | [`existsUnique_depthOperator_eq`](../../lean/MicroSimulator/Flow/Kernels/Depth/Operator/Bridge.lean) |
| [Transport](transport.md) | There is one backward Euler step, the sweeps converge to it, and it keeps concentrations from falling below zero. An explicit step does the same under its bound on the time step | [`tendsto_iterate_sweep`](../../lean/MicroSimulator/Transport/Scheme/Jacobi.lean), [`forwardEuler_nonneg`](../../lean/MicroSimulator/Transport/Scheme/TimeStep.lean) |
| [Contact](mechanics.md) | The contact problem the engine assembles has exactly one solution | [`existsUnique_isSolution_assembledProblem`](../../lean/MicroSimulator/Mechanics/Scheme/Contact/AssembledProblem.lean) |
| [Growth](growth.md) | Division shares out a cell's biomass with none lost | [`B_first_add_B_second`](../../lean/MicroSimulator/Cells/Division.lean) |

Each theorem has conditions, which its statement lists in full. The library's [README](../../lean/README.md#where-it-stands) says for each part what is proved and what is open.

## How the code is held to the mathematics

A proof about equations says nothing about a program that computes something else. Twenty-one kernels of the flow solvers are therefore *under contract*:

1. **The specification.** The kernel is written in Lean as a definition that follows the code branch for branch and that Lean can evaluate. For most kernels a proof connects the definition to the equations above.
2. **The fixture.** A program evaluates the definition in exact rational arithmetic on chosen inputs and writes the results to [`tests/spec`](../../tests/spec), with the size of the terms behind each value.
3. **The test.** The engine runs its own kernel on the same inputs, on each backend, and compares.

The test does not use a hand-picked tolerance. A sum of products evaluated in floating point with $k$ roundings lies within

$$
|\text{computed} - \text{exact}| \le \gamma_k B, \qquad \gamma_k = \frac{k u}{1 - k u},
$$

of its exact value, where $B$ is the sum of the magnitudes of the terms and $u$ is the unit roundoff of the arithmetic. The contract states $k$ for each output. A difference beyond the bound cannot be rounding, so the kernel computes something other than its specification. For an iterative solve, which no count of roundings bounds, the bound also includes the distance that the solve's stopping test allows, as a theorem about the test gives it.

The kernels under contract include the momentum, gradient, divergence, and convection operators of the resolved solver, its solve to the stopping test, the operator and velocity of the shallow solver, the step of a flow with inertia, the algebra of ports, and the [drift of cells](flow.md#how-flow-moves-cells). [The library's table](../../lean/README.md#where-it-stands) lists them all.

## What this leaves out

**The join between proof and code is a test.** Nothing is proved about the C++, Metal, or CUDA source. A kernel that departs from its specification only on inputs no fixture has would pass.

**The proofs are about real numbers.** The engine computes in floating point. The rounding bound of each contract is a standard result applied by hand, and the library does not prove it.

**Much of the engine has no contract.** Transport, growth, and contact have theorems and no contracts. The preconditioner and the Krylov iteration of the flow solves have neither a contract nor a proof that they converge quickly, or at all. They cannot spoil an answer unnoticed, because the stopping test is computed apart from them, but a solve can fail to finish. For contact, nothing bounds how far the forces at the stopping tolerance are from the exact solution. The engine's other [numerical checks](numerics.md#what-verification-establishes) cover these parts.

**Not every backend is tested on every change.** Continuous integration runs the contracts on the CPU. Metal and CUDA need their own hardware, so their tests run by hand. CUDA's kernels are written against the contracts and compiled on every change, and a claim that they meet them needs a run on an NVIDIA GPU.

**No proof makes a model right.** That the equations, with a given set of parameters, describe a particular device is a question for measurement.

## Reading and checking it

To find the mathematics behind a kernel, start from [the library's README](../../lean/README.md), which follows the momentum operator from its theorem to its test. To check the proofs yourself, install [Lean](https://lean-lang.org/install/) and build the library:

```console
cd lean
lake exe cache get
lake build
```

A build that finishes has checked every proof. The [contributing guide](../../lean/CONTRIBUTING.md) covers what to do when changing a kernel that is under contract.

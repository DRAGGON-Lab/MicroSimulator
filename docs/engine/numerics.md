# Numerical guarantees

Three backends run the same model, and a run can stop on one and continue on another. This page states what is guaranteed to be identical when that happens, what agrees only within a tolerance, and what a run repeated with the same seed reproduces. It closes with what the engine's verification does and does not establish, which matters when deciding how far to trust a result.

## Exact and approximate agreement

The engine separates what a model's state means from the floating-point values that state holds. The meaning is exact on every backend. The values are compared within tolerances.

Structure is exact. Every backend assigns the same stable identifiers to the same cells and records the same parent for every daughter. In a deterministic scenario, each backend performs the same number of divisions, removals, and strain changes. Array shapes, cell counts, and format versions match. Failures are part of this contract too: every backend rejects invalid state, a capacity that is exceeded, and a capability it does not have, and none of them substitutes a default and carries on.

Values agree within tolerances. Positions, orientations, lengths, contact points and forces, solver residuals, and the levels of species and signals are floating-point results of operations that each backend orders in its own way. Every conformance scenario declares an absolute and a relative tolerance for each field it compares, and the [conformance reference](../../tests/conformance/README.md) lists them. A tolerance is a statement about the numerical method, and it is never widened to make a backend pass.

This distinction shapes how to compare two runs. Compare cell counts and lineages for equality. Compare positions and concentrations within a tolerance. For a long run of a chaotic system such as a dense growing colony, compare statistics over an ensemble of seeds, because small differences in rounding grow until individual trajectories diverge.

## Reproducibility

Every random draw in a model is computed from the model's seed and the identity of what the draw is for, such as a cell's stable identifier. No generator state is advanced as cells are visited. The order of visiting therefore does not affect any draw, and a checkpoint needs to store nothing about the generator beyond the seed.

On the CPU, results do not depend on the number of threads. Loops are divided into pieces of a fixed size, whatever the thread count, and reductions combine those pieces in index order. A run with one thread and a run with sixteen produce the same bits. [How the engine is built](architecture.md) describes the thread pool.

On a GPU, a run with the same seed repeats exactly on the same device and toolchain. Different GPU architectures may round differently, so bitwise identity across them is not promised, and results there agree within the tolerances above.

## Precision

A model's state is held in IEEE 754 binary32 on every backend: positions, lengths, concentrations, and velocity fields. Growth, transport, and contact compute in binary32 too, and that is the precision most tolerances are stated for.

The flow solves need more. The shallow solver works at double precision on every backend, which Metal, having no binary64, provides by carrying each value as a pair of binary32 numbers. The resolved solver iterates in binary64 on the CPU and in binary32 on the GPUs, and on every backend it measures its residual and adds its corrections in binary64, so the tolerance it reaches does not depend on the backend. [Flow](flow.md#resolved-flow) describes that refinement. The velocities that either solver returns are rounded to binary32.

Single precision has consequences that a model can run into. A residual tolerance cannot usefully be set below the rounding noise of the field it is measured against. The biopixel example, with nutrient at concentration 10 on a fine lattice, relaxes its absolute tolerance from $10^{-6}$ to $10^{-5}$ for this reason.

Some reference implementations used in verification compute in binary64 on the CPU. They exist to separate rounding error from discretization error in tests, and they are not a mode for running models.

## What verification establishes

Each numerical method is checked at three levels. A method is first compared with an analytic solution or a conservation law on the CPU. A shared scenario with declared tolerances then runs on every backend, on that backend's own hardware. Finally the method is exercised inside whole models, through checkpointing, resuming, and analysis export. The kernels of the flow solvers are also held to a specification written in Lean, within a tolerance derived from their rounding, and [verification](verification.md) describes what that and the proofs behind it cover. The engine chapters describe the specific checks for [flow](flow.md), [transport](transport.md), [mechanics](mechanics.md), and [growth](growth.md), and [testing and validation](../development/validation.md) defines the policy.

These checks establish that the engine solves its equations correctly and consistently. They do not establish that the equations, with a given set of parameters, describe a particular experiment. The drag law that couples biomass to flow is empirical, the examples' rates are illustrative, and model time is not calibrated to minutes. A quantitative claim about a real device needs measured inputs and its own convergence study: the quantity of interest should hold steady as the lattice spacing, the time step, and the interval between flow solves are each halved.

# Numerical guarantees

If the same model is run on a CPU and then on a GPU, the two colonies will agree closely but not exactly. Floating-point addition rounds its result, so the sum of the forces on a cell depends slightly on the order in which they are added, and a GPU adding many numbers at once uses a different order from a CPU. These small differences are expected. This page explains when two runs should agree exactly, how far they may differ otherwise, and how to judge whether a result is accurate enough to use.

## Repeating a run

On the CPU, running a model again with the same seed gives the same result, down to the last bit. The number of threads makes no difference. The engine divides each calculation into pieces of a fixed size and combines the pieces in a fixed order, regardless of which thread computed them, as [How the engine is built](architecture.md) describes. A GPU also repeats its own results exactly, as long as the device and the toolchain are the same. A different model of GPU may round differently.

Random events, such as the small turn given to each daughter at division, do not disturb this. Many simulators draw random numbers from one sequence, so that the number a cell receives depends on how many were drawn before it. Here each draw is calculated from the seed, the permanent identifier of the cell, the step, and the purpose of the draw. A cell therefore receives the same random numbers whatever order the cells are visited in. This is also why a run can stop at a checkpoint and continue without a change in its random events: the seed is all that has to be saved.

## Comparing backends

When a model moves from one backend to another, its discrete structure is preserved exactly. Cells keep their identifiers, daughters keep their record of their parent, and the random draws are the same. Continuous quantities, such as positions, forces, and concentrations, agree within a tolerance. The engine's tests run common scenarios on each backend and state a tolerance for every quantity they compare, which the [conformance reference](../../tests/conformance/README.md) lists.

Over a short run, this means that cell counts and lineages should be identical and positions should be close. Over a long run of a dense colony, the positions eventually separate. Cells that push on one another amplify small displacements, and after enough time a difference in the last digit can change which way a cell is squeezed or the step at which it divides. Neither trajectory is then more correct than the other. The meaningful comparison is between statistics, such as the distribution of colony sizes over many seeds.

## Precision

The engine stores the state of a model in single precision, which carries about seven decimal digits. Most calculations use the same precision, because it is fast on every GPU and the remaining errors are usually much larger. Solving for the [flow](flow.md) is an exception. Small rounding errors can accumulate over the many iterations of a flow solve, so those solvers use higher precision where they need it and round the final velocities to single precision.

Single precision limits how small a solver tolerance can usefully be. A concentration near 10 can only be represented to within about $10^{-6}$, so asking a solver to reduce its error below that level asks for digits that cannot be stored. The biopixel example, which has nutrient at this concentration on a fine grid, uses an absolute tolerance of $10^{-5}$ for this reason. If a flow or transport solve fails to reach its tolerance, the engine reports an error and does not continue with the unfinished result.

## Judging accuracy

Agreement between backends shows that they perform the same calculation, but all of them could share the same error. The numerical methods are therefore also compared with problems whose exact answers are known, and with quantities that must be conserved. The chapters on [flow](flow.md), [transport](transport.md), [mechanics](mechanics.md), and [growth](growth.md) describe these comparisons.

A particular model still has errors of its own, because it divides space into a grid and time into steps. Their size depends on the model, and the way to measure it is to refine: halve the grid spacing, the time step, and the interval between flow solves, each in turn, and see whether the quantity of interest changes. If it does, the original run was too coarse.

[Convergence](convergence.md) explains why refined runs approach the solution of the model, and what is proved about it.

Refinement shows that the equations have been solved accurately. Whether they describe an experiment is a separate question, which depends on measured geometry, rates, and boundary conditions. The rates in the examples are illustrative, and the law relating the density of cells to their resistance to flow is empirical.

Whether the equations have a solution at all is settled before a run begins, because validation accepts only [well-posed models](well-posedness.md).

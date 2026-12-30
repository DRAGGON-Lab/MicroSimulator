# ADR 0044: a signal step solves for the change of the levels

- Status: accepted
- Date: 2026-12-27

## Context

An implicit signal step can take the new levels as its unknown. The residual of that system is the difference of numbers as large as the levels, so binary32 cannot bring it below about $\epsilon\,c\,(1 + 2 D \Delta t \sum_a h_a^{-2})$, and the iteration has to stop there. What a step has to change shrinks with the step, while this floor stays, and grows as the lattice is refined. Once the change is below the floor, the step counts as solved before it is taken.

A cell that releases 5 units a minute in a small trap over a background of 10 shows the effect. The table gives how far the mean level in the trap is from the solution of the same discrete equations in binary64, after 1.6 minutes.

| Spacing, step | Solving for the levels | Solving for the change |
| --- | --- | --- |
| 1, 0.04 | $-2.3 \times 10^{-4}$ | $-4.4 \times 10^{-6}$ |
| 0.5, 0.02 | $-1.2 \times 10^{-3}$ | $-4.3 \times 10^{-6}$ |
| 0.25, 0.01 | $-4.5 \times 10^{-3}$ | $-4.1 \times 10^{-6}$ |

The error of the first column grows with refinement, so a colony that reads this field does not converge. The floor is also shared by all signals of a grid. In the Danino clock model, where a nutrient at 10 stands beside an autoinducer at 0.002, the autoinducer is off by 84% of its largest level after 100 steps, and by 1.6% when the step solves for the change.

## Decision

**The unknown is the change of the levels.** The right-hand side is what upwind transport, the reaction, and the cells do to the old levels over the step, computed from differences between neighbors. The sweeps start from no change, and neither reservoirs nor sources enter them, since the change does not alter what these hold. The change is added to the levels once.

**Both advection schemes take this path.** Upwind transport is linear, and its iterates are those of the same sweeps on the levels in exact arithmetic ([`iterate_sweep_add`](../../../lean/MicroSimulator/Transport/Scheme/Jacobi.lean)). The limiter of `van_leer` is not linear. It reads the slopes of the old levels and of the change, each as differences, and adds its whole correction in every sweep.

**A level that rounding puts just below zero becomes zero under either scheme.** A step that empties a site adds two numbers that cancel, so upwind transport can round below zero as well.

## Consequences

- Rounding no longer grows with the background, and what cells read converges as the lattice, the step, and the tolerance are refined together.
- A solve takes the sweeps that its tolerance asks for. Models whose steps lay under the floor take more: 221 instead of 1 in the Danino clock, 21 instead of 14 in the microfluidic trap.
- One tolerance applies to all signals of a grid, so a model with a signal whose levels change by little more than the tolerance in a unit of time needs a smaller one.
- The levels are stored in binary32, so a change below about $10^{-7}$ of a level is lost when it is added.

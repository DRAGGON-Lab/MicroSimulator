# The rows of the contact step

**Kind:** discovery. **Size:** medium.

## Claim

`Model/Contact/Complementarity` states the contact problem abstractly: rows with bounds, a symmetric positive operator, a gap, and the theorems that a solution exists, is unique, and minimizes an energy. `Scheme/Contact/ProjectedStep` states the two functions of one row that the solve applies. Between them is the step that *builds* the rows from the cells, and the library does not state it: which rows a contact, a friction direction, a link, and a wall each contribute, what their bounds are, how the operator is assembled from the mobilities of the two bodies, and what the gap is.

So the theorems of `Complementarity` hold for a problem with certain properties, and nothing says the engine's problem has them. This package reads the assembly and states it, so that the properties can be checked: that the bounds of every row satisfy `within_bounds`, and that the operator the kernel applies is the symmetric positive one the theorems need.

## Engine source

* `cpp/core/contact_dynamics.cpp` and the headers it includes
* `cpp/metal/kernels/contact_dynamics.metal`, `cpp/metal/kernels/contact_solve.metal`, `cpp/metal/kernels/contact_step_kernels.metal`
* the CUDA counterparts under `cpp/cuda/kernels/`
* `docs/engine/` for the chapter on mechanics, and `docs/development/decisions/0002-contact-mechanics.md`

## What to deliver

1. `MicroSimulator/Scheme/Contact/Rows.lean`: the kinds of row the step assembles, each with its bounds and its part of the gap, as the kernel computes them; and the operator applied to a vector of multipliers, as the kernel applies it (through the bodies: scatter the row impulses to the bodies, apply each body's mobility, gather back).
2. What can be proved now: that each kind of row has `lower ≤ upper` and bounds that contain zero or whatever `ContactProblem.within_bounds` needs; and that the operator, in the scatter-mobility-gather form, is symmetric and positive semidefinite when each body's mobility is, which is the form `Jᵀ M J`.
3. `MicroSimulatorTest/ContactRows.lean`, one `example` per theorem.
4. A report: the kinds of row and where each is assembled; where the engine's problem differs from `ContactProblem` (a regularization, a compliance term, a row whose bounds depend on another row's multiplier, as friction's do); where the three backends differ; and the statements that should be proved next, as Lean signatures.

If friction bounds depend on the normal multiplier, the problem is not the fixed-bound problem of `Complementarity`. Say how the engine handles that (bounds frozen from the previous iteration, or otherwise), because it decides which theorems apply.

## Builds on

* `Model/Contact/Complementarity`: `ContactProblem`, `IsSolution`, `energy`, and the existence and uniqueness theorems.
* `Scheme/Contact/ProjectedStep`: `contactProjected`, `contactRowResidual`.
* `Model/Contact/Links`: `LinkGroup`, for the rows of links.
* `Model/Flow/Drag` and `Scheme/Contact/Drag`: the mobilities of a body.

## Owns

* `MicroSimulator/Scheme/Contact/Rows.lean`
* `MicroSimulatorTest/ContactRows.lean`

## Risk

The assembly is the largest kernel in the engine and this package may be too big for one pass. If so, deliver the row kinds and their bounds completely, and leave the operator to the report.

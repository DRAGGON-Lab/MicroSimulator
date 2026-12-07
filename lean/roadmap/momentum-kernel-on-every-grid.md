# The momentum kernel on every grid

**Kind:** correction. **Size:** medium.

## Claim

`Scheme/Flow/MomentumKernel` states the momentum kernel and proves that it is the positive definite stencil of `Stencil`, so that the theorems of `StaggeredGrid` hold for the engine's own arithmetic. A review of the module against the kernels found two places where the Lean is not the kernel.

1. **Axes one site deep.** Every backend skips an axis along which the grid has a single site: `if (dimensions[axis] == 1) continue`. `FaceLattice.momentumValue` sums over all six directions. On a grid one site deep along an axis, the Lean adds a reflected wall on each side across that axis, `4 x / h²` in all, and the kernel adds nothing. The engine's own tests use such grids.
2. **The drag the kernel is handed.** `FaceLattice.drag` is documented as the cells' drag, the walls between sites, and the inertia of a step, and the structure assumes `drag_nonneg`. On a grid that states its wall distances the array the kernels receive is the mean drag of the two sites, plus the inertia, plus a *correction* for each wall, `(1 / reach - hold) / h²`, where `hold` is the `1` or `2` the kernel's own reflected value already supplies and `reach` is the stated distance in spacings, between `0.1` and `1.5`. A wall farther than the face-following one makes that correction negative, so with no cells and no inertia the array is negative on some faces, and `drag_nonneg` is false of it. What is not negative is the face's whole coefficient: the correction plus what the kernel adds for that wall is `1 / (reach h²)`, which is `Stencil.wallCoefficient`.

This package makes the module true of the kernel on both counts, and keeps its conclusions: the kernel is `L + diag(e)` with `L` the viscous differences between faces that carry flow and `e ≥ 0`, positive definite where every face reaches one that is held.

## Engine source

* `apply_momentum`, and the assembly of `face_drag_` with `face_hold` and `wall_hold`, in `cpp/core/flow_resolved_system.hpp`
* `momentum_value` in `cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`

## What to deliver

`MicroSimulator/Scheme/Flow/MomentumKernel.lean`, changed so that:

1. `FaceLattice.momentumValue` skips an axis one site deep, as the kernel does. The dimensions `nx ny nz` are already parameters of the structure, so the test is on them and needs no new field.
2. The structure's hypothesis on the drag is the one the engine's array satisfies. State the drag as the kernel receives it, and replace `drag_nonneg` by the weaker fact that holds: that each face's own coefficient, the drag plus what the kernel's reflected walls add, is not negative. Say in the docstring how the array is assembled and why that coefficient is `base drag + Σ 1 / (reach h²)`.
3. `momentumValue_eq_stencil`, `FaceLattice.posDef_stencil`, and `FaceLattice.staggeredGrid` are still stated and proved, with `e` redefined to match. Their names stay. Where a signature has to change, the report gives the old and the new one and why.
4. A theorem that on a grid with no stated walls and every axis more than one site deep, the new definitions reduce to the old ones, so that nothing the module said about that case is lost.

And `MicroSimulatorTest/MomentumKernel.lean`, with one `example` per main theorem and one that evaluates `momentumValue` on a lattice one site deep along an axis and shows that axis contributes nothing.

`MicroSimulatorTest/Scheme.lean` holds an `example` that uses `FaceLattice.momentumValue_eq_stencil`. If its statement changes, that one example is changed with it, and nothing else in that file.

## Builds on

* `Scheme/Flow/Stencil`: `wallCoefficient`, `PressureGrid.stencil`, `posDef_stencil_of_reaches`.
* `Scheme/Flow/StaggeredGrid`: `StaggeredGrid`.

## Owns

* `MicroSimulator/Scheme/Flow/MomentumKernel.lean`, an existing module, which this package changes
* `MicroSimulatorTest/MomentumKernel.lean`
* the one example in `MicroSimulatorTest/Scheme.lean` named above

## Risk

The positive-definiteness proof uses `e_nonneg`, which came from `drag_nonneg`. With the weaker hypothesis it must come from the coefficient directly. If the engine's coefficient can in fact be negative on some face for stated walls within the engine's range, that is a finding about the engine: stop and report the face and the numbers.

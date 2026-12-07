# Occupancy and the scan

**Kind:** discovery. **Size:** small.

## Claim

Two kernels have no module in the library and have not been read against it.

* The *occupancy* kernel computes, for every voxel, how much of it the cells fill. The flow solvers turn that into drag, and crowding turns it into the factor `k ϕ / (1 - ϕ)³` that `Scheme/Contact/Drag` takes as given. Its header says that it sums in a fixed order with compensation, so that the result does not depend on the order in which a device runs its threads.
* The *scan* kernel computes prefix sums, which the engine uses to compact and to index.

This package reads both and states them. Its product is a pair of modules whose definitions mirror the kernels, the properties of them that can be proved now, and a report of what else the library should state about them.

## Engine source

* `cpp/metal/kernels/occupancy.metal`, `cpp/cuda/kernels/occupancy.cu` with `occupancy.cuh`, and `cpp/core/occupancy.cpp`
* `cpp/metal/kernels/scan.metal`, `cpp/cuda/kernels/scan.cu` with `scan.cuh`, and the CPU counterpart, which is to be found from the kernel's callers
* `docs/engine/flow.md`, the section on cells in the flow, for what the occupancy is used for

## What to deliver

1. `MicroSimulator/Scheme/Occupancy.lean`: the volume fraction a voxel takes from the cells, as the kernel computes it over `ℝ`, with whatever of the following hold and can be proved: the fraction is not negative; the fractions of one cell over all voxels sum to the cell's volume over a voxel's, or to whatever the kernel conserves; a cap, if the kernel applies one, is respected.
2. `MicroSimulator/Scheme/Scan.lean`: the prefix sum as a function on `Fin n → ℕ` or on lists, whichever mirrors the kernel, with: the last entry is the total; entry `k` is entry `k - 1` plus one element; and, if the kernel is used to compact, that the scan of a 0/1 mask gives each kept element a distinct index below the count.
3. A test file for each, `MicroSimulatorTest/Occupancy.lean` and `MicroSimulatorTest/Scan.lean`, with one `example` per theorem.
4. A report: what each kernel computes, in two or three sentences; where the three backends differ; and the statements that should be proved next but were not, written as Lean signatures.

Compensated summation is a statement about rounding, which the library does not model. State the sum the kernel computes in exact arithmetic, say in the module docstring that the compensation is there for rounding, and prove nothing about it.

## Builds on

* `Scheme/Deposition`: `tentCdf` and `axisWeight`, if the occupancy spreads a cell with the same kernel.
* `Model/Cells/Rod`: `Rod.capsuleVolume`.
* `Scheme/Contact/Drag`: `bedDrag`, which consumes the crowding.

## Owns

* `MicroSimulator/Scheme/Occupancy.lean`
* `MicroSimulator/Scheme/Scan.lean`
* `MicroSimulatorTest/Occupancy.lean`
* `MicroSimulatorTest/Scan.lean`

## Risk

The kernels may compute something other than what this file guesses. That is the point of the package: mirror what is there, and report the difference.

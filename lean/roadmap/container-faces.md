# The faces that hold a cell in

**Kind:** discovery. **Size:** medium.

## Claim

`Scheme/Contact/SurfaceDistance` states the signed distance from a point to a plane, a sphere, a box, and a cylinder, and proves each is a distance. A review of the module against the kernels found that a cell held *inside* a box or a cylinder is not confined through those distances. The contact step marks such a constraint so that every face is taken, and the kernel then gives the cell one separation for each face: for a box, `half_i ∓ δ_i - radius` for the two faces of each axis; for a cylinder, `R - ρ - radius` for the side and `a ∓ z - radius` for the two ends.

So the library states a branch that confinement rarely takes and does not state the one it does. This package reads that path and states it: which faces a container has, the separation and the normal of each, how a cell's centerline (not a single point) is tested against a face, and what becomes a row.

What should be true, and is to be proved where it is: each face's separation is the distance from the point to that face's plane or side, less the radius; a point is inside the container exactly when every face's separation plus the radius is not negative; and the least of them is the clearance that `SurfaceDistance` already has, so the two statements agree.

## Engine source

* `external_evaluate`, `external_container_faces`, `external_segment_minimum`, and `external_surface`, in `cpp/cpu/kernels/external_contacts.hpp`, `cpp/cuda/kernels/external_contacts.cuh`, and `cpp/metal/kernels/external_contacts.metal`
* `step_wall_data`, which sets the flag that selects every face, in `cpp/cpu/kernels/contact_step.hpp`, `cpp/cuda/kernels/contact_step.cuh`, and `cpp/metal/kernels/contact_step_kernels.metal`
* `docs/engine/mechanics.md` and `docs/guides/devices-and-flow.md`, for how a device's walls are described

## What to deliver

1. `MicroSimulator/Scheme/Contact/ContainerFaces.lean`: the faces of a box and of a cylinder as the kernel enumerates them, the separation and normal of each for a point and a radius, and how the kernel takes a segment against a face.
2. The properties above, each proved or, where the kernel does something else, replaced by what the kernel does with a note of the difference.
3. For the search along the centerline, `external_segment_minimum`: state what it computes. It is exact for some shapes and a fixed number of ternary-search steps with fixed candidates for others; say which, and prove exactness where it is exact. Prove nothing about the search where it is approximate; say in the docstring that it is.
4. `MicroSimulatorTest/ContainerFaces.lean`, one `example` per theorem.
5. A report: the path from a constraint to its rows, with file and lines per backend; when `external_surface` is used and when the faces are; where the three backends differ; every definition and the kernel lines it mirrors; and the statements that should be proved next, as Lean signatures.

## Builds on

* `Scheme/Contact/SurfaceDistance`: `boxClearance`, `boxNearest`, `planar`, `radialExcess`, `axialExcess`, `cylinderDistance`, `planeDistance`.
* `Scheme/Contact/Rows`: `ContactTouch` and `stepMakeRow`, which consume a separation and a normal.

## Owns

* `MicroSimulator/Scheme/Contact/ContainerFaces.lean`
* `MicroSimulatorTest/ContainerFaces.lean`

## Risk

The package's account of the kernel comes from one reviewer's reading. Mirror what is there and report where this file is wrong.

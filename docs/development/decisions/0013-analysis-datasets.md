# ADR 0013: versioned columnar analysis datasets

- Status: accepted
- Date: 2026-08-15

## Context

Analysis scripts that read executable pickle snapshots directly into ad hoc NumPy, NetworkX, Matplotlib, or ReportLab code mix geometry, species, contacts, simulation time, filesystem time, compact slots, and stable identities without a schema or provenance boundary, and flatten signal grids into private implementation layouts.

MicroSimulator checkpoints are safe, exact restart artifacts, but JSON is not an efficient scan format for large ensembles or time series. Scene files are presentation projections and intentionally omit restart and equation state.

## Decision

MicroSimulator analysis exports are immutable dataset directories with this logical layout:

```text
run.dataset/
  manifest.json
  frames.parquet
  cells.parquet
  species.parquet
  contacts.parquet
  external_contacts.parquet
  signals.zarr/
```

Only tables present in the source and requested derivations are written. An export builds in a sibling temporary directory and publishes by rename. It fails if the destination exists unless replacement is explicitly requested. Input checkpoints are an explicit ordered list. A time-series export requires nondecreasing physical time; independent replicates are separate datasets with separate run IDs.

`manifest.json` is strict, versioned JSON. It records ordered source paths and SHA-256 values, checkpoint schema versions, model provenance, export options, contact parameters, backend/device identity used for reconstruction, table schemas, row counts, signal epochs, and dataset file digests. It contains no wall-clock timestamp, executable content, or environment-dependent absolute path unless the caller explicitly requests path provenance.

Parquet tables use an explicit schema and deterministic row ordering:

- `frames`: frame index, physical time, source digest, backend identity, cell, species, signal, and contact counts;
- `cells`: frame index, stable and parent IDs, slot, position, unit direction, cylinder length, radius, derived full capsule length, growth rate, signed cell type, and fixed state;
- `species`: frame index, stable cell ID, channel index, and level; and
- `contacts`: frame index plus every typed `CellContact` field. Multiple rows for parallel capsules are preserved. Unique neighbor edges are a dataframe grouping, not a lossy storage replacement.

External constraint contacts use a separate typed table because their centerline-location and constraint-kind semantics differ from cell pairs. The location is encoded as `negative`, `positive`, or `interior`, so a finite-obstacle contact at the rod mid-span is not mislabeled as an endpoint.

Analysis format v3 renames the external-contact `endpoint` column to `location`. The reader continues to authenticate v1 and v2 datasets; the versioned schema makes the incompatible column rename explicit rather than silently changing an existing field's meaning.

Analysis format v4 is the format the engine writes. Its tables and arrays are those of v3, and three statements differ:

- the dataset identity is the SHA-256 of the RFC 8785 canonical JSON of the manifest's other members, which every language computes alike; v1 to v3 state it over sorted, compact JSON as Python writes numbers;
- each column chunk holds plain values with no dictionary page; and
- a column's type in the manifest is one of `bool`, `int32`, `uint8`, `uint32`, `uint64`, `float`, `double`, and `string`.

The reader authenticates v1 to v4.

Stable cell and constraint IDs are Arrow `uint64`; slots and channel indices are `uint32`; cell types are `int32`; engine state values are `float32`; and physical time is `float64`. Nullable parent IDs stay typed `uint64` rather than sentinel values. Derived quantities are named as derivations and never replace their source columns.

Signal grids use Zarr arrays with logical dimension order `(frame, channel, x, y, z)`. Coordinates, origin, spacing, boundary conditions, frame indices, and physical times are explicit metadata or coordinate arrays. A change in grid shape or geometry starts a new signal epoch rather than padding or silently resampling values. Chunking favors one frame and one channel per access unit; compression and physical chunk sizes are recorded in the manifest.

The engine writes datasets itself: `microsimulator::export_dataset` in [`microsimulator/analysis.hpp`](../../../cpp/include/microsimulator/analysis.hpp), which the command line and `microsimulator.analysis.export_dataset` call. It encodes Parquet and Zarr format 3 directly and compresses with a vendored Zstandard, so exporting needs no Arrow or Zarr library. Each Parquet column chunk is one Zstandard-compressed page with its minimum, maximum, and null count; each Zarr chunk is a Zstandard frame that ends with a checksum.

Reading is Python's: `open_dataset` and the dataframe recipes use Polars lazy scans and the Zarr library, which are optional dependencies. Zarr holds multidimensional signals directly rather than as opaque arrays inside table cells.

## Derived analyses

Documented recipes, not engine methods, provide:

- radial XY position and explicit-edge radial counts or species means;
- cylinder-length and full-capsule-length histograms;
- length-weighted XY line-density histograms;
- unique neighbor graphs and sister-neighbor counts from stable lineage IDs; and
- signal slices and time courses using named dimensions.

Recipes state weighting, bin edges, null handling, and units. They return data before plotting so statistical checks do not depend on a rendering library.

## Backend and conformance policy

Checkpoint state exports are backend-neutral because loading reconstructs the same authenticated state. Contact exports are derived computations: their manifest records backend, device, `ContactParameters`, and conformance status. CPU is the default geometry oracle, and Metal provides the feature-complete Apple GPU path. CUDA selection executes the native CUDA geometry implementation and participates in the shared C++ fixture and application-level derived-contact export used by the CUDA development gate. No exporter silently falls back to CPU.

## Experiment runs

Replicate and parameter-sweep planning uses [Run documents](../../reference/model-documents.md), one per run, each stating its model, seed, backend and device, stopping rule, and output path. `microsimulator export-definition --kind run` writes the Run document of a model file at one seed and parameter set. Execution remains ordinary `microsimulator run` invocations under a caller-chosen local, CI, or cluster scheduler. The engine does not embed a second job scheduler.

Cell-count stopping is a first-class run condition rather than an implicit relationship to preallocated capacity. A maximum step count is still required so a non-growing model terminates deterministically.

## Consequences

- Analysis is inspectable without importing model code or private engine objects.
- Large cell tables and signal volumes have formats suited to their access patterns.
- Stable identities, scientific meanings, and derivation provenance survive export.
- A schema migration is required for incompatible column or dimension changes.
- Presentation export can evolve independently of analysis storage.
- Exporting needs no Python analysis library; reading with Polars and Zarr remains optional.

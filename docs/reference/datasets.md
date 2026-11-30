# Analysis datasets

An analysis dataset is a directory of Parquet tables and Zarr arrays exported from an ordered list of [checkpoints](checkpoints.md). Checkpoints are exact but slow to scan as JSON, so a time series or an ensemble is exported once and then queried as columns. This page is the schema reference. The [analysis guide](../guides/analysis.md) shows how to export a dataset and measure from it.

## Layout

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

A frame is one source checkpoint, and frames are numbered in the order the checkpoints were given. A time series requires times that do not decrease. Independent replicates are separate datasets. A table is written only when its data exists: `species.parquet` when cells carry species, `signals.zarr` when a checkpoint has a signal grid, and the two contact tables when the export asks for them.

A dataset is immutable. The exporter builds it in a temporary sibling directory and publishes it by rename, and it refuses an existing destination unless told to replace it.

## The manifest

`manifest.json` is strict JSON whose `format` is `microsimulator-analysis` and whose `version` is 4. It makes a dataset self-describing and checkable:

| Member | Contents |
| --- | --- |
| `sources` | The checkpoints in order: file name, SHA-256, checkpoint format version, and model provenance. |
| `options` | What the export was asked for, the backend and device that read the checkpoints, the contact parameters, and the conformance status of derived contacts. |
| `tables` | Each table's columns with their types, its row count, and its file digest. |
| `signals` | The signal epochs, with their geometry, chunking, and compression. |
| `dataset_id` | The SHA-256 of the RFC 8785 canonical JSON of the other members. |

The manifest holds no wall-clock time and nothing executable. Sources are named by file name alone, unless the export asks for path provenance, which records absolute paths. A column's type is one of `bool`, `int32`, `uint8`, `uint32`, `uint64`, `float`, `double`, and `string`. `open_dataset` verifies the manifest and the file digests before returning anything, and reads datasets of versions 1 to 4.

## Tables

Rows are in a fixed order, so the same checkpoints always export the same files. Stable cell and constraint identifiers are `uint64`, slots and channel indices are `uint32`, engine state is `float32`, and time is `float64`. Each column chunk is one Zstandard-compressed page of plain values with its minimum, maximum, and null count.

`frames.parquet` has one row per frame.

| Column | Type | Meaning |
| --- | --- | --- |
| `frame_index` | `uint32` | The frame's position in the export. |
| `time` | `float64` | Simulation time. |
| `source`, `source_sha256` | `string` | The checkpoint's name and digest. |
| `checkpoint_version` | `uint32` | The checkpoint's format version. |
| `source_backend_*` | | The backend that wrote the checkpoint: `kind`, `name`, `device`, `device_index`, `native`. |
| `reconstruction_backend_*` | | The backend that read it for export, with the same five columns. |
| `cell_count`, `contact_count`, `external_contact_count` | `uint64` | Rows this frame contributes to the other tables. |
| `species_count`, `signal_count` | `uint32` | Channels per cell and on the grid. |

`cells.parquet` has one row per cell per frame.

| Column | Type | Meaning |
| --- | --- | --- |
| `frame_index` | `uint32` | The frame. |
| `id` | `uint64` | The cell's stable identifier. |
| `parent_id` | `uint64`, nullable | The cell it divided from. Null for a founder. |
| `slot` | `uint32` | The cell's compact slot in that frame. |
| `position_x`, `position_y`, `position_z` | `float32` | The center. |
| `direction_x`, `direction_y`, `direction_z` | `float32` | The unit axis. |
| `cylinder_length`, `radius` | `float32` | The rod's cylindrical length and radius. |
| `capsule_length` | `float32` | Derived: the cylinder length plus two radii. |
| `growth_rate` | `float32` | The realized growth rate. |
| `cell_type` | `int32` | The cell's signed type. |
| `fixed` | `bool` | Whether mechanics holds the cell in place. |

Join frames by `id`, never by `slot`: a slot is reused as cells divide and are removed. Derived columns such as `capsule_length` sit beside their sources and never replace them.

`species.parquet` is long-form, with one row per cell, channel, and frame: `frame_index`, `cell_id`, `channel`, and `level`. Channel names are in the checkpoint's channel metadata, and a channel is identified by its index.

## Contacts

Contacts are not stored in a checkpoint. The exporter derives them from each frame's geometry on the backend the export names, and never falls back to another. The manifest records that backend, the contact parameters, and whether the result is the CPU reference or a hardware backend's.

`contacts.parquet` has one row per contact between two cells: `frame_index`, `first_id`, `second_id`, `first_slot`, `second_slot`, and `ordinal`, followed by the contact's geometry. Two parallel rods can touch at more than one point, and each point is its own row, told apart by `ordinal`. A graph of unique neighbors is a grouping over this table, which the analysis guide shows.

`external_contacts.parquet` has one row per contact between a cell and a constraint: `frame_index`, `cell_id`, `cell_slot`, `constraint_id`, `constraint_kind`, and `location`, followed by the same geometry. `location` says where on the rod's centerline the contact lies: `negative` or `positive` for an end, and `interior` for a contact along the middle, as with a pillar.

Both tables end with the columns `point_x`, `point_y`, `point_z`, `normal_x`, `normal_y`, `normal_z`, `signed_separation`, `overlap`, and `weight`, all `float32`.

## Signals

`signals.zarr` is a Zarr format 3 store. Each signal epoch is a group named `epoch-0000`, `epoch-0001`, and so on, whose attributes hold the grid's `origin`, `spacing`, and `boundaries`. An epoch is a run of frames that share one grid geometry. When the grid's shape or geometry changes, a new epoch begins, so values are never padded or resampled.

| Array | Type | Dimensions |
| --- | --- | --- |
| `levels` | `float32` | `(frame, channel, x, y, z)` |
| `frame_index` | `uint32` | `(frame)` |
| `time` | `float64` | `(frame)` |

`levels` is chunked as one frame and one channel per chunk, at most 64 by 64 by 16 sites, so reading one signal at one time touches little else. Each chunk is a Zstandard frame that ends with a checksum. The manifest records each epoch's frames, shape, dimension order, chunks, and compression.

## Writing and reading

The engine writes datasets itself, through `microsimulator::export_dataset` in [`microsimulator/analysis.hpp`](../../cpp/include/microsimulator/analysis.hpp). The `microsimulator export-analysis` command and `microsimulator.analysis.export_dataset` call it. It encodes Parquet and Zarr directly, so exporting needs no Arrow or Zarr library.

Any Parquet or Zarr reader can open the files. In Python, `open_dataset` returns Polars lazy scans of the tables and the Zarr arrays. Polars and Zarr are optional dependencies, installed with the `analysis` extra.

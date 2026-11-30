# Analysis

A run becomes a result when something is measured from it. This guide goes from a model to a dataset of typed tables and arrays, and then through the recipes that compute the usual quantities: where cells are, how long they are, what they contain, whom they touch, and what the signal field looks like. The [dataset reference](../reference/datasets.md) specifies every column.

## Three kinds of output

A run produces three kinds of file, and each has one job. A [checkpoint](../reference/checkpoints.md) is the complete state of a model and exists so that a run can continue. A [scene](../reference/frames.md) is a snapshot for drawing. An analysis dataset is a set of Parquet tables and Zarr arrays for statistics, with a schema and a record of where it came from. Checkpoints are the source, and datasets are exported from them.

## From a run to a dataset

Take checkpoints at intervals during a run:

```console
uv run microsimulator run \
  --model examples/tutorials/biophysics.py \
  --backend cpu \
  --parameter scenario='"basics"' \
  --seed 42 \
  --steps 200 \
  --dt 0.02 \
  --checkpoint-every 20 \
  --output results/growth.json
```

Each periodic file carries its step number in its name. Model time is stored separately in every checkpoint, and it is the axis to compare on when two runs use different time steps.

Then export the checkpoints as one dataset, with each checkpoint as a frame:

```console
uv run microsimulator export-analysis \
  results/growth.step-*.json \
  --output results/growth.dataset \
  --contacts
```

| File | Contents |
| --- | --- |
| `frames.parquet` | one row per frame: model time, backend, and row counts |
| `cells.parquet` | one row per cell per frame: stable ID, parent ID, geometry, growth rate, strain |
| `species.parquet` | one row per cell, species, and frame |
| `contacts.parquet` | one row per contact, when `--contacts` is given |
| `signals.zarr` | the signal field, when the model has a lattice |

A manifest records a digest of every source checkpoint and every output file. The export does not replace an existing dataset unless asked to.

## Opening a dataset

The recipes need the optional analysis dependencies, installed with `uv sync --extra analysis`.

```python
from microsimulator.analysis import open_dataset
from microsimulator.analysis_recipes import radial_counts

dataset = open_dataset("results/growth.dataset")
counts = radial_counts(dataset, edges=[0.0, 5.0, 10.0, 20.0]).collect()
```

`open_dataset` verifies the manifest and every digest before any data is read, so open a dataset once and reuse the handle. Table recipes return a Polars `LazyFrame`, and nothing is computed until you call `collect()`. You can filter, join, and aggregate across frames first.

Recipes that bin share one convention. Every row keeps its frame index and model time and the bin's index, edges, and center. Bins are closed on the left and open on the right, except the last, which includes its right edge. Values outside the edges are dropped, and empty bins are kept with a count of zero and a null mean. A missing measurement never appears as a concentration of zero.

## Geometry and species

```python
from microsimulator.analysis_recipes import (
    cells_with_radial_position,
    length_histogram,
    radial_species_mean,
)

cells = cells_with_radial_position(dataset).collect()
lengths = length_histogram(dataset, edges=[0, 1, 2, 3, 4, 5, 6]).collect()
species = radial_species_mean(dataset, channel=0, edges=[0, 10, 20, 40]).collect()
```

`cells_with_radial_position` adds each cell's distance from the origin in the XY plane to the cell table. `radial_counts` and `radial_species_mean` bin cells by that distance, and report a count and the mean level of one species.

The cell table has two lengths, because the word is ambiguous. `cylinder_length` is the centerline length the engine stores, and `capsule_length` adds the two end caps. `length_histogram` bins the capsule length unless `length="cylinder_length"` is passed.

`line_density_xy(dataset, x_edges, y_edges)` sums capsule length in each XY bin. Its output column is named `line_density_proxy` on purpose. It indicates where the colony is dense, and it is not an area, a volume, or a packing fraction.

## Contacts and lineage

Contact recipes need a dataset exported with `--contacts`.

```python
from microsimulator.analysis_recipes import sister_neighbor_counts, unique_neighbor_edges

edges = unique_neighbor_edges(dataset).collect()
sisters = sister_neighbor_counts(dataset).collect()
```

The raw contact table has one row per contact point, and two parallel rods can share two. `unique_neighbor_edges` groups those rows into one edge per pair of cells and reports the number of rows, the smallest signed separation, the largest overlap, and the total contact weight. A negative separation means the capsules overlap. The edge table can be handed to NetworkX or any other graph library.

`sister_neighbor_counts` counts, for each cell, the neighbors that share its parent. Founders have no parent and are never counted as sisters of each other.

## Signals

Signal arrays keep named dimensions in the order `(frame, channel, x, y, z)`. If the lattice changes during a run, the frames after the change form a new epoch with its own array, and nothing is padded or resampled.

```python
from microsimulator.analysis_recipes import signal_slice, signal_time_course

plane = signal_slice(dataset, epoch=0, local_frame=3, channel=0, axis="z", index=0)
course = signal_time_course(dataset, epoch=0, channel=0, x=10, y=12, z=0)
```

`signal_slice` returns one plane as a NumPy array, with `plane.dimensions` naming its two axes. `signal_time_course` returns the level at one site over the frames of an epoch. Both read only the data they return.

## Reporting a result

A measurement from a simulation is reproducible when its definition is complete. Before reporting one, state the following.

- The endpoint of the comparison: the same model time, the same cell count, or another declared condition.
- The seeds and the parameters of every run.
- Which length is meant, and the bin edges for anything binned.
- Whether a growth rate is the rate the strain declares or the elongation the cell achieved under load.
- Whether a contact count is of contact points or of neighboring cells.
- That the quantity holds steady when the time step and the lattice spacing are halved.

# Plasmid segregation, contacts, and conjugation

This tutorial uses plasmid segregation and conjugation to show how discrete biological state, stochastic events, and contact-dependent behavior fit into a MicroSimulator model.

Both models start with centers at Z=0 and axes in XY, and division adds no orientation jitter. Neither has mechanical Z confinement: daughters inherit the parent axis and the contact solve remains three-dimensional. See [division jitter and out-of-plane motion](planarity.md).

For backend selection, PowerShell syntax, quoted JSON parameters, and paths with spaces, see [tutorial commands by backend and shell](commands.md#choose-a-shell). Multiline commands on this page use POSIX shell backslashes; the guide provides the PowerShell equivalents and [explicit CPU, Metal, and CUDA trap launches](commands.md#run-the-same-trap-on-cpu-metal-or-cuda).

The plasmid founder states a length of 3.5 and keeps it, because its division length is drawn from `[3.5, 4.0]`. A conjugation cell divides after growing by a length drawn from a normal distribution bounded below at 0.1, so a rare short draw takes the bound and no rejection sampling is used. A checkpoint keeps every cell's length and division length. See [founder initialization](biophysics-and-growth.md#length-and-volume).

## 1. Incompatible plasmid segregation

In the [desktop app](../../desktop/README.md), open **Plasmid segregation** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.02, then press **Start run** and **Play**. Once sectors have formed, pause and save a checkpoint from the transport bar as `results/plasmids.json`.

The founder contains five copies each of plasmids A and B. Before division, every copy is duplicated. The resulting `2N` discrete copies are dealt at random, with draws that follow from the model's seed, and exactly `N` are assigned to each daughter. The deal guarantees these invariants at every division:

```text
daughter_1 total = daughter_2 total = N
daughter_1 A + daughter_2 A = 2 parent A
daughter_1 B + daughter_2 B = 2 parent B.
```

The model declares the counts as cell properties and has every strain partition them:

```python
a = ms.Property("A copies")
b = ms.Property("B copies")
a_fraction = ms.Species("A fraction")
b_fraction = ms.Species("B fraction")

def strain(name: str) -> ms.Strain:
    return (
        ms.Strain(name)
        .with_radius(0.5)
        .grows(1.0)
        .divides_at(ms.uniform(3.5, 4.0))
        .partitioning([a, b])
        .reports(a_fraction, a / copies_per_cell)
        .reports(b_fraction, b / copies_per_cell)
    )
```

The model exposes `copies_per_cell`, so the total number of copies assigned to each daughter is explicit:

```console
--parameter copies_per_cell=6
```

### Why copy counts are cell properties

Plasmid copy numbers are integers. Treating them as concentrations would make ordinary growth dilution turn `5` into a fractional copy before division. The tutorial therefore holds the authoritative counts in two cell properties, `A copies` and `B copies`. A property is a number each cell carries that only rules change: growth does not dilute it, and `partitioning([a, b])` doubles the counts and deals them between the daughters. The `reports` rules hold the dimensionless A and B fractions in species channels 0 and 1 after each completed step for inspection, but those channels do not drive the segregation calculation.

Cell type summarizes the discrete outcome. The three types are three strains with the same growth, division, and partition rules, and a cell of the first becomes a cell of another when it has lost a kind:

```python
only_a = strain("A only")
only_b = strain("B only")
first_count = copies_per_cell // 2
mixed = (
    strain("both plasmids")
    .starting_with(a, first_count)
    .starting_with(b, copies_per_cell - first_count)
    .becomes(only_a, ms.when(b == 0))
    .becomes(only_b, ms.when(a == 0))
)
```

| Type | Strain          | State                 |
| ---: | --------------- | --------------------- |
|    0 | `both plasmids` | both plasmids present |
|    1 | `A only`        | A fixed; B absent     |
|    2 | `B only`        | B fixed; A absent     |

A cell that has lost a kind never regains it, so the two single-plasmid strains need no rule that leaves them. Color the cells by **Strain** to see sectors. A rendered sector is a stochastic realization, not evidence for a particular fixation probability. Run multiple seeds and compare a declared endpoint such as the fraction of single-plasmid cells at a fixed total cell count.

The checkpoint is ordinary JSON, so exact counts can be inspected without executing the model. Each cell's `properties` array holds its division length followed by its A and B counts:

```console
jq -c '.simulation.world.cells[] | {id, cell_type, copies: .properties[1:3]}' results/plasmids.json
```

`ms.Model.load` gives the same counts by name:

```python
import microsimulator as ms

model = ms.Model.load("results/plasmids.json", ms.cpu())
a = model.levels(ms.Property("A copies"))
b = model.levels(ms.Property("B copies"))
```

## 2. Contact graphs

MicroSimulator derives a typed contact graph from current capsule geometry. `model.simulation` is the engine underneath a model:

```python
simulation = model.simulation
graph = simulation.find_cell_contacts()
for cell in simulation.cells():
    neighbors = graph.neighbor_ids(cell.slot)
```

Stable IDs identify cells across compaction and checkpoints. Slots are dense, temporary indices used to query one graph. Recompute the graph after a step or a division; neighbor lists are not persistent cell state.

Parallel rods can produce two geometric contact rows. `neighbor_ids(slot)` returns ascending unique stable IDs, so a pair is one biological neighbor even when the mechanics operator needs two rows. Constraint contacts are a separate typed graph and never appear as cell neighbors.

Contact graphs are derived on demand and have no fixed scientific contact cap; allocation failures are explicit.

## 3. Contact-dependent conjugation

In the [desktop app](../../desktop/README.md), open **Conjugation on contact** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.02, then press **Start run** and **Play**.

The model has three strains with the same growth and division rule: `recipient` (type 0), `donor` (type 1), and `transconjugant` (type 2). The founders are one recipient at `x = -5` and one donor at `x = 5`. One rule moves a cell between strains:

```python
donor = _strain("donor")
transconjugant = _strain("transconjugant")
recipient = _strain("recipient").becomes(
    transconjugant, ms.on_contact_with([donor, transconjugant], transfer_probability)
)
```

At each step, a recipient independently tests every donor or transconjugant neighbor. A successful event changes it to a transconjugant, which can transmit on later steps. A pair that touches at several points counts as one neighbor. With seed 42, `dt = 0.02`, and the default probability, the first transconjugant appears by `t = 2`.

The default `0.1` is a probability *per simulation step*, so changing `dt` changes the implied physical hazard. For a time-calibrated rate `lambda`, pass

```text
p(dt) = 1 - exp(-lambda dt)
```

as `transfer_probability`, computed for the `dt` the run uses. Do not compare runs with different `dt` while calling the per-step probability a fixed kinetic rate.

The update is simultaneous: contacts and every neighbor's strain are read as they stood before any cell changed. A newly converted transconjugant cannot infect another cell until the next step, so results do not depend on the order cells are visited in.

## Experiments

- Estimate fixation or coexistence frequencies over a declared seed set.
- Compare per-step transfer with a time-calibrated hazard at two `dt` values.
- Give the donor strain a different growth rate and ask how the transconjugant fraction at a fixed cell count responds, stating whether the intended quantity is configured growth or mechanically realized elongation.
- Export contact edges and ask whether transfer events concentrate in cells with high degree. Avoid counting two-row parallel contacts as two neighbors.

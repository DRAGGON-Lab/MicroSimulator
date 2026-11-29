# Growth, division, cell types, and constraints

This tutorial introduces cell geometry, growth, division, lineage, cell types, mechanical constraints, and competition. Its five runnable scenarios are defined in `examples/tutorials/biophysics.py`.

The `basics`, `two_types`, and `competition` scenarios add XY-only division jitter but retain unrestricted 3D mechanics. `short_cells` adds XYZ jitter. `box` also adds XYZ jitter and has a floor and four lateral walls, with no ceiling. None guarantees a planar colony; see [division jitter and out-of-plane motion](planarity.md) for the full contract and reproducible diagnostics.

For backend selection, PowerShell syntax, quoted JSON parameters, and paths with spaces, see [tutorial commands by backend and shell](commands.md#choose-a-shell). Multiline commands on this page use POSIX shell backslashes; the guide provides the PowerShell equivalents and [explicit CPU, Metal, and CUDA trap launches](commands.md#run-the-same-trap-on-cpu-metal-or-cuda).

## 1. A founder that grows and divides

Run the basic model:

In the [desktop app](../../desktop/README.md), open **One strain growing** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.05, then press **Start run** and **Play**.

`build(context)` receives the backend and seed chosen by the runner, declares one strain and one founder, and returns a `Model`:

```python
def _strain(
    name: str, growth_rate: float, division: tuple[float, float], jitter: ms.Jitter
) -> ms.Strain:
    return (
        ms.Strain(name)
        .with_radius(CELL_RADIUS)
        .grows(growth_rate)
        .divides_at(ms.uniform(*division), jitter)
    )
```

```python
strain = _strain("cell", 1.0, (3.5, 4.0), ms.Jitter.XY)
builder.inoculate(strain, [ms.Founder(length=3.5)])
```

A `Strain` is a kind of cell, and each verb states one thing it does. `with_radius(0.5)` sets the capsule radius of its founders. `grows(1.0)` gives the elongation rate per unit time as a fraction of length. `divides_at(ms.uniform(3.5, 4.0), ms.Jitter.XY)` draws a division length for every cell and turns each daughter's axis slightly in the XY plane.

A `Founder` is a cell the model starts with. Its `position` is the capsule center, and defaults to the origin. Its `direction` defaults to the x axis and is normalized by the engine. Its `length` is the cylindrical centerline length; the full end-to-end capsule length is `length + 2 * radius`. A founder that states no radius takes its strain's.

Every cell has a cell type: the index of its strain in the order the model inoculates them. Daughters inherit it, and the app colors cells by it.

The model holds one division length per cell, as a cell property named `division length`. On each step it evaluates every strain's rules for every cell and divides each cell that is longer than its length. Division replaces the parent with two new stable IDs, records lineage, copies concentration state, and draws a new division length for each daughter.

### Length and volume

The tutorial uses centerline length as its division threshold. MicroSimulator uses the conserved biochemical biomass volume

```text
B = pi r^2 (length + 2r)
```

for concentration dilution and cell-grid exchange. This differs from geometric capsule volume, `V_geom = pi r^2 length + (4/3) pi r^3`. A length threshold is neither of these volumes. If an experiment requires a volume-based division rule, state it as a condition, for example `divides_when(ms.cell.volume > threshold)`; `ms.cell.volume` is the biomass volume `B`.

Each cell's division length is drawn exactly once from its strain's distribution: a founder's when the model is built, and a daughter's at its birth. A draw is a function of the model's seed and the cell's stable ID, so it does not depend on the order cells are visited in. A founder longer than the length drawn for it starts at that length, so that it does not divide before it has grown; a founder at or below its drawn length keeps the length it states. No rejection sampling is used. The rule is the strict comparison `length > division length`: a zero-time step does not divide a founder that starts at its division length, while later growth can.

The culture-dish founders follow the same rule with their stated `3.0 + 0.2 * index` lengths and a division length drawn from `[3.2, 3.8]`. `divides_after_adding(distribution)` draws the length a cell grows by after its birth instead, and the founder keeps its stated length; the conjugation model uses `ms.normal(1.9, 0.45).at_least(0.1)`, where a draw below the bound takes the bound. `divides_when(condition)` divides on any condition and draws nothing: `minimal_model.py` divides when `ms.cell.length >= division_length`, with `division_length` and `initial_length` as model parameters whose defaults, 4.0 and 3.0, start the founder below the threshold. A founder that already satisfies such a condition divides on the first step. The lower-level `growth_and_division.py` drives the engine's `Simulation` directly and calls `divide_equal` itself. A checkpoint stores every cell's geometry and division length, and resuming restores them without drawing again.

## 2. Two founder types

In the [desktop app](../../desktop/README.md), open **Two types side by side** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.02, then press **Start run** and **Play**.

The model inoculates two strains, `type 0` at `x = -10` and `type 1` at `x = 10`. They differ only in name: both grow at rate 2.0 and divide at a length drawn from `[2.5, 3.0]`. Under **Display**, color the cells by **Strain**. This exercise isolates initial condition and lineage effects from rate differences.

## 3. Short, nearly round rods

In the [desktop app](../../desktop/README.md), open **Short, round cells** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.01, then press **Start run** and **Play**.

This scenario draws every division length, the founder's included, from `[1.0, 1.5]` to produce short spherocylinders. The founder states a length of 3.5 and therefore starts at its drawn length. It does not simulate a distinct spherical cell morphology. Sphere *constraints* are available for bounding rod cells, but they do not change cell shape.

## 4. Type-dependent competition

In the [desktop app](../../desktop/README.md), open **Three types competing** from the library. Under **Settings**, set the seed to 7 and leave the time step at 0.01, then press **Start run** and **Play**.

The three founders belong to three strains with the following parameters:

| Cell type | Division length range | Growth rate |
| --------: | --------------------: | ----------: |
|         0 |               1.0–1.5 |         2.0 |
|         1 |               2.0–2.5 |         1.1 |
|         2 |               3.5–4.0 |         0.8 |

The founders sit at `x = 0`, `6`, and `-6` with a stated length of 2.0. Every cell grows at its strain's rate wherever it lies in the colony: short cells grow fast and long cells slowly.

Color the cells by **Strain** to see competition, and by **Growth rate** to see which lineage holds which region. A type's abundance is not determined by growth rate alone: shape, orientation, contact topology, the division lengths drawn, and spatial position affect which lineages reach the colony's edge.

## 5. A three-dimensional open box

In the [desktop app](../../desktop/README.md), open **A colony in an open box** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.01, then press **Start run** and **Play**.

Five `PlaneConstraintInit` values in a `Chamber` define a floor and four walls, and `builder.inside(_open_box())` puts the cells in it. Each plane has a point and an inward unit normal. The permitted half-space lies in the inward direction. The founder begins at `z = 0.5`, so its radius-0.5 capsule initially touches rather than penetrates the floor.

The tutorial uses the builder's default `Mechanics`. Each step solves growth and contact together: cells and walls push with non-negative contact forces while the cells elongate, as the [contact dynamics design](../architecture/0026-contact-dynamics.md) describes. The box is open at the top, so growth that ignores load always has somewhere to go; a closed space needs a growth load response such as `builder.mechanics(ms.Mechanics(load=ms.linear_load(stall_load)))`.

Pair and constraint contacts are re-derived dynamically; there is no `max_planes`, `max_contacts`, or fixed contact-table capacity to tune.

## Experiments

- Change the three growth rates in `_COMPETITORS` while keeping the division length ranges fixed. Compare lineage abundance at a fixed cell count, not at an arbitrary wall-clock time.
- Make a strain's growth depend on position, for example `grows(ms.select(ms.cell.y > 0.0, 2.0, 0.5))`, and compare radial or vertical growth-rate profiles with the analysis recipes.
- Add a ceiling plane to make a closed box, or replace the four side planes with an inside-sphere constraint.
- Run the same seed on CPU and Metal and compare checkpoint state. Backend identity will differ; scientific state should satisfy the project’s conformance tolerances.

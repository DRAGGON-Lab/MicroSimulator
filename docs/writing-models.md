# Write a model

A model is a short piece of Python. Strains say what each kind of cell does, a device says where the cells live, and a builder puts them together. This page builds up the whole API through four small models, then lists every verb. Everything here runs as written in a Python session after `uv sync --group dev`, and the same types and verbs exist in [C++](guides/cpp.md) under the same names.

```python
import microsimulator as ms
```

## The smallest model

```python
colony = ms.Strain("colony").grows(1.0).divides_at(ms.uniform(3.2, 3.8))

model = (
    ms.Model.builder("colony")
    .seed(1)
    .inside(ms.Dish(radius=30.0, height=2.0))
    .inoculate(colony, [ms.Founder(position=(0, 0, 0))])
    .build()
)

report = model.run(steps=400, dt=0.02)
print(report.cell_count)  # 256
```

A `Strain` is a kind of cell. Each verb adds one thing the strain does and returns the strain, so a declaration reads as a sentence: this strain grows at rate 1, and each cell divides at a length drawn for it between 3.2 and 3.8. A `Dish` is a device, here a cylinder that holds the cells. The builder puts the strain in the device with one founder, and `build()` checks the whole declaration before it returns a `Model`.

A daughter starts along its parent's axis and then turns slightly. Unless the model states another rule, each daughter draws its own angle uniformly between −0.001 and 0.001 radians about the vertical axis. Without a turn, a row of cells lying exactly along x would push only along x and stay a straight line however long it grew. The turn is a numerical convention that removes that symmetry while keeping the colony in its plane. Its size has no experimental calibration, and the shape of the colony barely depends on it. The run seed and the daughters' stable IDs determine the draws.

`run` advances the model, and all of the work happens inside the library. No Python runs for a step or for a cell, so the cost of a model does not depend on how it was written.

## A trap fed by a channel

The second model adds a nutrient, a device with flow, growth that depends on the nutrient, and a colony that pushes back on the flow. It is the trap from the [quickstart](quickstart.md), with its numbers written inline.

```python
nutrient = ms.Signal("nutrient")

ecoli = (
    ms.Strain("E. coli")
    .grows(ms.monod(nutrient, rate=1.0, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8))
)

chip = (
    ms.TrapChannel(trap=(40, 20, 1.5), channel_width=20)
    .flowing(20.0)
    .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
    .washing_out_beyond(50.0)
)

model = (
    ms.Model.builder("trap")
    .seed(42)
    .inside(chip)
    .inoculate(ecoli, [ms.Founder(position=(35, 0, 0), length=3.5)])
    .mechanics(ms.Mechanics(load=ms.linear_load(200.0)))
    .resolving_flow_every(
        5, ms.FlowFeedback(max_volume_fraction=0.5)
    )
    .build()
)
```

`nutrient` is a signal, a dissolved chemical that is named once and then used wherever a rule needs it. The strain grows by Monod kinetics on the nutrient around each cell, takes up nutrient in proportion to the volume it gains, and divides with a small random turn in the plane.

The device is a trap 40 deep, 20 wide, and 1.5 high beside a channel 20 wide. Medium flows at a mean speed of 20 and carries the nutrient in at concentration 10, and the device starts out filled with that medium. Cells carried more than 50 along the channel leave the model. From this one description the device lays out its walls, its lattice, and its boundaries, and it solves its flow when the model is built.

The builder places one founder near the back of the trap. `Mechanics` lets the flow carry cells and slows a cell's growth under load, which is what stops the colony from growing without limit in a closed space. Every 5 steps the flow is solved again around the colony, with the colony's biomass resisting it. [Devices and flow](guides/devices-and-flow.md) explains each of these choices.

## Run, save, inspect

```python
report = model.run(steps=300, dt=0.02, output="trap.json", checkpoint_every=100)
report.completed_steps, report.cell_count  # (300, 16)

model.cell_count  # 16
model.time  # 6.0
model.positions()  # (16, 3) array
model.lengths()  # (16,) array
model.growth_rates()  # each cell's rate from the nutrient around it
model.field(nutrient)  # (35, 64, 6) array of concentration over the lattice
model.levels(ms.Property("division length"))  # the length drawn for each cell
model.last_step.divisions  # what the last step did
```

`run` can be called again to continue. A script that wants progress, plots, or its own analysis runs the model in pieces and reads it in between, and every accessor returns a NumPy array.

A checkpoint holds the whole model beside its state, so loading one needs no model code and runs none. A checkpoint written on one backend continues on another:

```python
resumed = ms.Model.load("trap.json", ms.metal())
resumed.run(steps=10, dt=0.02)
```

## Expressions

Rates and conditions are expressions over three kinds of named symbol.

| Symbol | What it is |
| --- | --- |
| `ms.Signal("AHL")` | a concentration in the medium, read where each cell is |
| `ms.Species("GFP")` | a concentration inside each cell, which growth dilutes |
| `ms.Property("copies")` | a number each cell carries that only rules change; daughters inherit it |

Symbols combine with numbers and with what a cell knows about itself: `ms.cell.length`, `radius`, `x`, `y`, `z`, `volume`, `surface_area`, `growth_rate`, and `volume_change_rate`. Ordinary arithmetic works on them, along with `ms.min`, `ms.max`, `ms.abs`, `ms.exp`, `ms.log`, `ms.pow`, and `ms.select`.

Use `ms.cell.length` and `ms.cell.surface_area` for the current shape. Use `ms.cell.volume` for [biomass](engine/growth.md#biomass), which depends on the cell's rest length. A rate can read `ms.cell.volume_change_rate` to charge uptake against realized growth over the whole step. A compressed cell that simply springs back has a zero biomass change rate.

```python
fed = ms.max(nutrient, 0.0)
growth = fed / (5.0 + fed)
print(growth)  # (max(nutrient, 0) / (5 + max(nutrient, 0)))

gfp = ms.Species("GFP")
bright_and_short = (gfp > 1.0) & (ms.cell.length < 3.0)
upstream_bonus = ms.select(ms.cell.y > 0, 1.0, 0.25) * growth
```

A comparison has the value one where it holds and zero elsewhere. Conditions combine with `&`, `|`, and `~`. Python's `and`, `or`, and `not` cannot act on an expression, and using one raises an error that says so. The helpers are expressions too: `ms.monod(nutrient, rate=1.0, half=5.0)` is the `growth` above, and an expression fits anywhere a helper does.

An expression is data. The builder stores it in the model, a checkpoint keeps it, and each backend evaluates it for every cell. This is why a model file never contains code that runs during a step.

## A gene circuit

Species inside the cell get rates, signals are secreted and degraded, and daughters inherit what their parent held. This strain is a quorum-sensing clock: the signal AHL switches on both its own synthase, LuxI, and the enzyme that destroys it, AiiA.

```python
ahl = ms.Signal("AHL")
luxi, aiia = ms.Species("LuxI"), ms.Species("AiiA")

signal = ms.max(ahl, 0.0)
hill = signal**3 / (4.0**3 + signal**3)
on = 25.0 * (0.02 + 8.0 * hill)

clock = (
    ms.Strain("clock")
    .grows(1.0)
    .expresses(luxi, on - 30.0 * luxi)
    .expresses(aiia, on - 7.5 * aiia)
    .secretes(ahl, 200.0 * luxi * ms.cell.volume)
    .degrades(ahl, 25.0 * aiia)
    .divides_at(ms.uniform(3.2, 3.8))
    .inheriting([luxi, aiia], ms.noisy(0.9, 1.1))
    .starting_with(luxi, ms.uniform(0.0, 0.2))
)
```

[Gene circuits](guides/gene-circuits.md) covers species and their dilution, and [Signaling](guides/signaling.md) puts this clock in a flowing trap, where the colony oscillates as one.

## Strains that interact

A strain can name another strain in its rules. Here a recipient becomes a transconjugant with probability 0.1 per step for each donor or transconjugant it touches.

```python
donor = ms.Strain("donor").grows(1.0).divides_at(ms.uniform(3.4, 3.6))
transconjugant = ms.Strain("transconjugant").grows(1.0).divides_at(ms.uniform(3.4, 3.6))
recipient = (
    ms.Strain("recipient")
    .grows(1.0)
    .divides_at(ms.uniform(3.4, 3.6))
    .becomes(transconjugant, ms.on_contact_with([donor, transconjugant], 0.1))
)

model = (
    ms.Model.builder("conjugation")
    .inoculate(recipient, [ms.Founder(position=(-3, 0, 0))])
    .inoculate(donor, [ms.Founder(position=(3, 0, 0))])
    .inoculate(transconjugant)
    .build()
)
model.run(steps=300, dt=0.02)
model.count(recipient), model.count(donor), model.count(transconjugant)  # (0, 64, 64)
```

With `inside(...)` omitted, the three strains share the default substrate at $z=0$ and the same division rule. [Plasmids and contacts](guides/plasmids-and-contacts.md) develops this model.

## The verbs

### What a strain can do

| Verb | Meaning |
| --- | --- |
| `grows(rate)` | elongation rate per unit time, as a fraction of length |
| `expresses(species, rate)` | rate of change of an intracellular concentration |
| `secretes(signal, rate)`, `consumes(signal, rate)` | amount per unit time each cell releases or takes up |
| `degrades(signal, rate)` | first-order removal of a signal where the cell's biomass is |
| `reports(species, value)` | holds a species at a value in place of a rate |
| `divides_at(length)` | divides on reaching a length drawn for each cell |
| `divides_after_adding(length)` | divides after growing by a drawn length |
| `divides_when(condition)` | divides when a condition holds |
| `division_orientation(rule)` | overrides the model’s daughter orientation for this strain |
| `inheriting(species, factor)` | each daughter takes the parent's level times a draw |
| `partitioning(counts)` | doubles whole counts and deals them between the daughters |
| `anchoring()` | a fixed lineage stays where it was fixed and releases its other daughters |
| `dies_when(condition)` | the cell leaves the model |
| `becomes(strain, trigger)` | the cell changes strain, on `ms.on_contact_with(...)` or `ms.when(condition)` |
| `starting_with(symbol, level)`, `with_radius(radius)` | what a founder starts with |

A draw is `ms.uniform(low, high)`, `ms.normal(mean, deviation)`, or a plain number, and takes `.at_least(bound)` and `.at_most(bound)`.

Two kinds of rule read slightly different things. A rate (`expresses`, `secretes`, `consumes`) may read `ms.cell.volume_change_rate`, which exists only inside a step, and may not read a `Property`. Every other rule may read a `Property` and may not read the volume change rate.

### Daughter orientation

A model that states no rule uses `ms.surface_colony_turn()`, which is `ms.planar_turn(ms.uniform(-0.001, 0.001), (0, 0, 1))`. State `.division_orientation(...)` on the model builder to replace it for every strain, or on a strain to replace it for that strain alone. Choose `ms.planar_turn(distribution, normal)` for a turn about a specified axis or `ms.isotropic_turn(distribution)` for a deviation with a uniform azimuth about the parent axis. Angles are in radians. A planar turn about the vertical keeps a flat colony flat, so a model whose cells should pile up or fill a volume needs the isotropic rule. `ms.exact_orientation()` keeps daughters aligned with their parent. Use it for a controlled comparison and with founders along a coordinate axis, because in any other heading rounding error bends the row within a few generations. [Daughter orientation](engine/mechanics.md#daughter-orientation) describes placement and the events in `model.last_step.division_events`.

### Mechanical parameters

Models with mechanics use the same contact equations. Set the following physical inputs in `ms.Mechanics(...)`. The [confined colony example](engine/mechanics.md#surface-mechanics) shows where to put them on the builder.

| Parameter | Meaning | Default |
| --- | --- | ---: |
| `pair_resistance` | Tangential resistance shared by the loaded contacts of a cell pair, in pN times model time per µm | 0 |
| `roof_modulus` | Young's modulus in pN/µm² for one horizontal upper plane. Zero keeps the plane rigid | 0 |
| `roof_poisson_ratio` | Poisson ratio of the elastic material, greater than −1 and at most 0.5 | 0.5 |
| `roof_footprint` | Standard deviation of the Gaussian contact footprint in µm | 0.25 |
| `roof_friction` | Friction coefficient on an elastic roof in model time per µm² | 0 |

Set ordinary wall friction on the device with `with_surface`. A positive `roof_friction` requires a positive `roof_modulus`. See [wall friction and attachment](guides/devices-and-flow.md#wall-friction-and-attachment) for the restrictions on flow.

### Devices

A model that omits `.inside(...)` starts on a substrate. A founder that intersects the floor is raised until its lowest cap touches it. Founders above the floor keep their height. Use `.inside(ms.Chamber())` for free three-dimensional motion, including below zero. An explicitly declared device supplies all its own boundaries.

| Device | Geometry |
| --- | --- |
| `ms.Substrate()` | a floor at z = 0, open above (default) |
| `ms.Dish(radius, height)` | a cylinder that holds the cells |
| `ms.TrapChannel(trap, channel_width, channel_length)` | an open-sided trap beside a straight flow channel |
| `ms.BiopixelTrap(...)` | a shallow monolayer cavity beside a tall channel |
| `ms.Layout(boxes, size, ports)` | fluid boxes on a common floor, with optional ports |
| `ms.Chamber(planes, boxes, cylinders, lattice)` | walls stated one by one around an optional lattice |

Every device takes the same verbs.

| Verb | Meaning |
| --- | --- |
| `flowing(mean_speed)` | medium flows through the device |
| `with_surface(ms.Surface(...))` | sets [wall friction and adhesion](guides/devices-and-flow.md#wall-friction-and-attachment) |
| `carrying(signal, ms.Medium(diffusion, inlet, outlet, initial))` | the medium carries a signal; `inlet` is a number or a schedule such as `ms.pulse(baseline, pulse, start, end)` |
| `removing_cells_where(condition)`, `washing_out_beyond(distance)` | cells leave the model |
| `resolved_at(spacing)` | the spacing of the lattice the signals live on |

### The builder

| Verb | Meaning |
| --- | --- |
| `on(backend)` | `ms.cpu()`, `ms.metal()`, or `ms.cuda()` |
| `seed(n)` | the seed of every random draw |
| `inside(device)` | where the cells live |
| `inoculate(strain, founders)` | a strain and the cells of it the model starts with |
| `division_orientation(rule)` | sets the default daughter orientation for all strains |
| `mechanics(ms.Mechanics(...))`, `without_mechanics()` | sets the physical parameters or disables the contact solve |
| `resolving_flow_every(steps, ms.FlowFeedback(...))` | solves the flow again around the colony |
| `reserving(cells)` | room for the colony to grow into |
| `build()` | checks the declaration and returns the model |

## When a declaration is wrong

`build()` raises `ms.ModelError` before anything runs, and the message names what was written:

```python
ms.Model.builder("broken").inoculate(ms.Strain("E. coli").grows(ms.monod(nutrient))).build()
# ModelError: strain 'E. coli' grows: it reads signal 'nutrient', which no device carries
```

## Names and order

The names given to symbols are the names a model's output carries. `model.species_names` and `model.signal_names` list them, and checkpoints, scenes, and analysis tables repeat them. Species take the order in which the strains first name them, and signals the order in which the device carries them. Output that refers to a channel by number uses that order.

Names are never inferred from Python variables, so `green = ms.Species("Green reporter")` is called "Green reporter" everywhere. Two symbols may share a name. The desktop app then shows each with its index so that they stay distinct.

## Model files and the command line

The `microsimulator` command runs a model from a file that defines `build(context)`. The context carries what the command line chose, so one file runs on any backend, with any seed and any parameters.

```python
import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    rate = context.parameters.get("growth_rate", 1.0)
    colony = ms.Strain("colony").grows(rate).divides_at(ms.uniform(3.2, 3.8))
    return (
        ms.Model.builder("colony")
        .on(context.on)
        .seed(context.seed)
        .inside(ms.Dish(radius=30.0))
        .inoculate(colony, [ms.Founder()])
        .build()
    )
```

`context.on` is the backend and device that `--backend` selected, `context.seed` is `--seed`, and `context.parameters` holds each `--parameter NAME=JSON`. [`examples/culture_dish.py`](../examples/culture_dish.py) is a model file of this shape:

```console
uv run microsimulator run --model examples/culture_dish.py --backend cpu --seed 1 --steps 400 --dt 0.02 --output results/dish.json
```

The [command line reference](reference/command-line.md) describes every way to run a model, including from a [Model or Run document](reference/model-documents.md) with no Python at all. For how a declaration becomes a native step, read [how the engine is built](engine/architecture.md).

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

`run` advances the model, and all of the work happens inside the library. No Python runs for a step or for a cell, so the cost of a model does not depend on how it was written.

## A trap fed by a channel

The second model adds a nutrient, a device with flow, growth that depends on the nutrient, and a colony that pushes back on the flow. It is the trap from the [quickstart](quickstart.md), with its numbers written inline.

```python
nutrient = ms.Signal("nutrient")

ecoli = (
    ms.Strain("E. coli")
    .grows(ms.monod(nutrient, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8))
)

# A channel 20 wide along y, and a trap 40 deep and 20 wide off its side.
# Media enters across the lower end at a mean speed of 20 and leaves across
# the upper end.
chip = (
    ms.Layout(
        boxes=[((0, 0, 0), (20, 120, 1.5)), ((20, 50, 0), (60, 70, 1.5))],
        size=(60, 120),
        ports=[ms.Port(ms.GridFace.Y_LOWER, speed=20.0), ms.Port(ms.GridFace.Y_UPPER)],
    )
    .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
    .removing_cells_where(ms.abs(ms.cell.y - 60) > 50)
)

model = (
    ms.Model.builder("trap")
    .seed(42)
    .inside(chip)
    .inoculate(ecoli, [ms.Founder(position=(55, 60, 0.75))])
    .mechanics(ms.Mechanics(load=ms.linear_load(200.0)))
    .resolving_flow_every(
        5, ms.FlowFeedback(max_volume_fraction=0.5)
    )
    .build()
)
```

`nutrient` is a signal, a dissolved chemical that is named once and then used wherever a rule needs it. The strain grows by Monod kinetics on the nutrient around each cell, takes up nutrient in proportion to the volume it gains, and divides with a small random turn in the plane.

The device is a layout: boxes of fluid standing on a common floor at $z = 0$. One is a channel 20 wide and 120 long, and the other a trap 40 deep and 20 wide that opens off its side halfway along, both 1.5 high. Medium flows along the channel at a mean speed of 20 and carries the nutrient in at concentration 10, and the device starts out filled with that medium. Cells carried more than 50 along the channel from the trap leave the model. From this one description the device lays out its walls, its lattice, and its boundaries, and it solves its flow when the model is built.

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

```python
fed = ms.max(nutrient, 0.0)
growth = fed / (5.0 + fed)
print(growth)  # (max(nutrient, 0) / (5 + max(nutrient, 0)))

gfp = ms.Species("GFP")
bright_and_short = (gfp > 1.0) & (ms.cell.length < 3.0)
upstream_bonus = ms.select(ms.cell.y > 0, 1.0, 0.25) * growth
```

A comparison has the value one where it holds and zero elsewhere. Conditions combine with `&`, `|`, and `~`. Python's `and`, `or`, and `not` cannot act on an expression, and using one raises an error that says so. The helpers are expressions too: `ms.monod(nutrient, half=5.0)` is the `growth` above, and an expression fits anywhere a helper does.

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

A strain can name another strain in its rules. Here a recipient becomes a transconjugant at the rate 5 per unit time for each donor or transconjugant it touches. The rate falls in proportion to the gap between two cells and is zero at a `reach` of 0.1 µm, which a third argument changes.

```python
donor = ms.Strain("donor").grows(1.0).divides_at(ms.uniform(3.4, 3.6))
transconjugant = ms.Strain("transconjugant").grows(1.0).divides_at(ms.uniform(3.4, 3.6))
recipient = (
    ms.Strain("recipient")
    .grows(1.0)
    .divides_at(ms.uniform(3.4, 3.6))
    .becomes(transconjugant, ms.on_contact_with([donor, transconjugant], 5.0))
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

A model with no `inside(...)` has no walls, and its cells grow in open space. [Plasmids and contacts](guides/plasmids-and-contacts.md) develops this model.

## The verbs

### What a strain can do

| Verb | Meaning |
| --- | --- |
| `grows(rate)` | biomass growth per unit time, as a fraction of the cell's biomass |
| `expresses(species, rate)` | rate of change of an intracellular concentration |
| `secretes(signal, rate)`, `consumes(signal, rate)` | amount per unit time each cell releases or takes up |
| `degrades(signal, rate)` | first-order removal of a signal where the cell's biomass is |
| `reports(species, value)` | holds a species at a value in place of a rate |
| `reacts(changes, propensity)` | a reaction among whole numbers of molecules, which happens at random at this rate per unit time |
| `divides_at(length, jitter)` | divides on reaching a length drawn for each cell |
| `divides_after_adding(length, jitter)` | divides after growing by a drawn length |
| `divides_when(condition, jitter)` | divides when a condition holds |
| `splitting_at(fraction)` | divides unevenly, the daughter at the parent's lower end taking a drawn share |
| `reorienting(axis)` | each daughter's axis points along the parent's, across it, or any way |
| `inheriting(species, factor)` | each daughter takes the parent's level times a draw |
| `partitioning(counts)` | doubles whole counts and deals them between the daughters |
| `sharing(counts)` | deals each molecule to a daughter at random, by the daughters' biomass |
| `anchoring()` | a fixed lineage stays where it was fixed and releases its other daughters |
| `swims(speed)` | swims along its axis at a speed, by a thrust that walls and neighbors can resist |
| `tumbles(rate)`, `tumbles_in_plane(rate)` | turns to a new random direction, at a rate per unit time |
| `sticks_to(strain, force)` | holds on to the cells of a strain that it touches, up to a pull in pN |
| `chains(strength)` | stays joined to its sister after a division, until a pull in pN parts them |
| `slows_diffusion(inside)` | slows every signal where its cells are, at a share of the medium's diffusivity inside a cell |
| `sheds(matrix, rate)` | sheds round particles of another strain, at a fraction of its biomass per unit time |
| `dies_when(condition)` | the cell leaves the model |
| `becomes(strain, trigger)` | the cell changes strain, on `ms.on_contact_with(...)` or `ms.when(condition)` |
| `starting_with(symbol, level)`, `with_radius(radius)` | what a founder starts with |

A draw is `ms.uniform(low, high)`, `ms.normal(mean, deviation)`, or a plain number, and takes `.at_least(bound)` and `.at_most(bound)`.

Every rule may read signals, species, and properties. A rate (`expresses`, `secretes`, `consumes`) may read `ms.cell.volume_change_rate`, which exists only inside a step. Every other rule may not.

### Devices

A model that omits `.inside(...)` starts on a substrate. A founder that intersects the floor is raised until its lowest cap touches it. Founders above the floor keep their height. Use `.inside(ms.Chamber())` for free three-dimensional motion, including below zero. An explicitly declared device supplies all its own boundaries.

| Device | Geometry |
| --- | --- |
| `ms.Substrate()` | a floor at z = 0, open above (default) |
| `ms.Dish(radius, height)` | a cylinder that holds the cells |
| `ms.Layout(boxes, size, ports)` | fluid boxes on a common floor |
| `ms.Chamber(planes, boxes, cylinders, lattice, ports)` | walls stated one by one around an optional lattice |

Media enters and leaves a layout or a chamber through its ports. `ms.Port(side, speed=...)` carries a mean speed, positive into the device, and `ms.Port(side)` holds a pressure; each opens its whole side, unless `low` and `high` state a span of a layout's.

Every device takes the same verbs.

| Verb | Meaning |
| --- | --- |
| `carrying(signal, ms.Medium(diffusion, inlet, outlet, initial))` | the medium carries a signal; `inlet` is a number or a schedule such as `ms.pulse(baseline, pulse, start, end)` |
| `removing_cells_where(condition)` | cells leave the model |
| `resolved_at(spacing)` | the spacing of the lattice the signals live on |

### The builder

| Verb | Meaning |
| --- | --- |
| `on(backend)` | `ms.cpu()`, `ms.metal()`, or `ms.cuda()` |
| `seed(n)` | the seed of every random draw |
| `inside(device)` | where the cells live |
| `inoculate(strain, founders)` | a strain and the cells of it the model starts with |
| `mechanics(ms.Mechanics(...))`, `without_mechanics()` | how cells push on each other and the walls |
| `resolving_flow_every(steps, ms.FlowFeedback(...))` | solves the flow again around the colony |
| `reserving(cells)` | room for the colony to grow into |
| `build()` | checks the declaration and returns the model |

## When a declaration is wrong

`build()` raises `ms.ModelError` before anything runs, and the message names what was written. This strain grows on a nutrient that nothing supplies:

```python
ms.Model.builder("broken").inoculate(ms.Strain("E. coli").grows(ms.monod(nutrient))).build()
```

The message is "strain 'E. coli' grows: it reads signal 'nutrient', which no device carries".

It also refuses a model whose equations may have no solution, such as one in which a species drives its own production in proportion to the square of its level. [Well-posedness](engine/well-posedness.md) explains which rates pass.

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

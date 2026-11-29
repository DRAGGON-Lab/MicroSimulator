# Write a model

A model is a short piece of Python: strains say what each kind of cell does, a device says where the cells live, and a builder puts them together. Everything on this page runs as written in a Python session after `uv sync --group dev`. The same types and verbs exist in C++ under the same names; [Models in C++](cpp.md) shows that side.

```python
import microsimulator as ms
```

## The smallest model

```python
colony = ms.Strain("colony").grows(1.0).divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)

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

- A **`Strain`** is a kind of cell. Each verb adds one thing it does and returns the strain, so a strain reads as a sentence: this one grows at rate 1 and divides at a length drawn between 3.2 and 3.8 for every cell.
- A **device** is where the cells live. A `Dish` is a cylinder that holds them.
- The **builder** puts strains in the device with the cells they start from. `build()` checks the whole declaration and returns a `Model`.
- **`run`** advances the model. The library does all of it natively: no Python runs per step or per cell, so a model costs the same to write however large it grows.

## A trap fed by a channel

A model with a nutrient, a device with flow, growth that depends on the nutrient, and a colony that feeds back on the flow:

```python
nutrient = ms.Signal("nutrient")

ecoli = (
    ms.Strain("E. coli")
    .grows(ms.monod(nutrient, rate=1.0, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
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
    .mechanics(ms.Mechanics(flow_drift=True, load=ms.linear_load(200.0)))
    .resolving_flow_every(
        5, ms.FlowFeedback(drag=2.0, max_volume_fraction=0.5, moving_biomass=True)
    )
    .build()
)
```

Read it top to bottom:

1. `nutrient` is a **signal**: a dissolved chemical, named once.
2. The strain grows by Monod kinetics on the nutrient around each cell, takes up nutrient in proportion to the volume it gains, and divides with a small random turn in the plane.
3. The device is a trap 40 deep, 20 wide, and 1.5 high beside a channel 20 wide. Media flows at a mean speed of 20 and carries the nutrient in at concentration 10. Cells carried more than 50 along the channel leave the model. The device lays out its own walls, lattice, and boundaries, and solves its flow when the model is built.
4. The builder inoculates one founder near the back of the trap. Mechanics carries cells with the flow and slows a cell's growth under load, and every 5 steps the flow is solved again around the colony.

[`examples/microfluidic_trap.py`](../../examples/microfluidic_trap.py) is this model with its constants named and explained.

## Run it, save it, look at it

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

`run` can be called again to continue, so a script that wants progress, plots, or its own analysis runs in pieces and looks at the model in between. The accessors return NumPy arrays.

A checkpoint holds the whole model, not only its state:

```python
resumed = ms.Model.load("trap.json", ms.metal())
resumed.run(steps=10, dt=0.02)
```

Loading needs no model code and executes none, and a checkpoint written on one backend continues on another.

## Expressions

Rates and conditions are expressions over named symbols:

| Symbol | What it is |
| --- | --- |
| `ms.Signal("AHL")` | a concentration in the medium, read where each cell is |
| `ms.Species("GFP")` | a concentration inside each cell, which growth dilutes |
| `ms.Property("copies")` | a number each cell carries that only rules change; daughters inherit it |

They combine with numbers and with what a cell knows about itself (`ms.cell.length`, `radius`, `x`, `y`, `z`, `volume`, `surface_area`, `growth_rate`, `volume_change_rate`) using ordinary arithmetic and `ms.min`, `ms.max`, `ms.abs`, `ms.exp`, `ms.log`, `ms.pow`, and `ms.select`:

```python
fed = ms.max(nutrient, 0.0)
growth = fed / (5.0 + fed)
print(growth)  # (max(nutrient, 0) / (5 + max(nutrient, 0)))

gfp = ms.Species("GFP")
bright_and_short = (gfp > 1.0) & (ms.cell.length < 3.0)
upstream_bonus = ms.select(ms.cell.y > 0, 1.0, 0.25) * growth
```

A comparison is one where it holds and zero elsewhere. Conditions combine with `&`, `|`, and `~`; Python's `and`, `or`, and `not` cannot be used on an expression and raise an error that says so. The helpers are expressions too: `ms.monod(nutrient, rate=1.0, half=5.0)` is the `growth` above, and anywhere a helper fits an expression fits.

## A gene circuit

Intracellular species get rates, signals are secreted and degraded, and daughters inherit what their parent held:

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

[`examples/tutorials/danino_clock.py`](../../examples/tutorials/danino_clock.py) puts this circuit in a flowing trap, where the colony oscillates as one.

## Strains that interact

A strain can name another strain in its rules. Here a recipient becomes a transconjugant, with probability 0.1 per step for each donor or transconjugant it touches:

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

A model with no `inside(...)` has no walls: the cells grow in open space.

## What a strain can do

| Verb | Meaning |
| --- | --- |
| `grows(rate)` | elongation rate per unit time, as a fraction of length |
| `expresses(species, rate)` | rate of change of an intracellular concentration |
| `secretes(signal, rate)`, `consumes(signal, rate)` | amount per unit time each cell releases or takes up |
| `degrades(signal, rate)` | first-order removal of a signal where the cell's biomass is |
| `reports(species, value)` | holds a species at a value in place of a rate |
| `divides_at(length, jitter)` | divides on reaching a length drawn for each cell |
| `divides_after_adding(length, jitter)` | divides after growing by a drawn length |
| `divides_when(condition, jitter)` | divides when a condition holds |
| `inheriting(species, factor)` | each daughter takes the parent's level times a draw |
| `partitioning(counts)` | doubles whole counts and deals them between the daughters |
| `anchoring()` | a fixed lineage stays where it was fixed and releases its other daughters |
| `dies_when(condition)` | the cell leaves the model |
| `becomes(strain, trigger)` | the cell changes strain `ms.on_contact_with(...)` others or `ms.when(condition)` |
| `starting_with(symbol, level)`, `with_radius(radius)` | what a founder starts with |

Draws are `ms.uniform(low, high)`, `ms.normal(mean, deviation)`, or a plain number, and take `.at_least(bound)` and `.at_most(bound)`.

A rate (`expresses`, `secretes`, `consumes`) may read `ms.cell.volume_change_rate` and may not read a `Property`. Every other rule may read a `Property` and may not read the volume change rate, which exists only inside a step.

## Devices

| Device | Geometry |
| --- | --- |
| `ms.Dish(radius, height)` | a cylinder that holds the cells |
| `ms.TrapChannel(trap, channel_width, channel_length)` | an open-sided trap beside a straight flow channel |
| `ms.BiopixelTrap(...)` | a shallow monolayer cavity beside a tall channel |
| `ms.Layout(boxes, size, ports)` | fluid boxes on a common floor, with optional ports |
| `ms.Chamber(planes, boxes, cylinders, lattice)` | walls stated one by one around an optional lattice |

Every device takes the same verbs:

| Verb | Meaning |
| --- | --- |
| `flowing(mean_speed)` | media flows through the device |
| `carrying(signal, ms.Medium(diffusion, inlet, outlet, initial))` | the medium carries a signal; `inlet` is a number or a schedule such as `ms.pulse(baseline, pulse, start, end)` |
| `removing_cells_where(condition)`, `washing_out_beyond(distance)` | cells leave the model |
| `resolved_at(spacing)` | the spacing of the lattice the signals live on |

## The builder

| Verb | Meaning |
| --- | --- |
| `on(backend)` | `ms.cpu()`, `ms.metal()`, or `ms.cuda()` |
| `seed(n)` | the seed of every random draw; the same seed repeats a run exactly on a backend |
| `inside(device)` | where the cells live |
| `inoculate(strain, founders)` | a strain and the cells of it the model starts with |
| `mechanics(ms.Mechanics(...))`, `without_mechanics()` | how cells push on each other and the walls |
| `resolving_flow_every(steps, ms.FlowFeedback(...))` | re-solves the flow around the colony |
| `build()` | checks the declaration and returns the model |

## When a declaration is wrong

`build()` raises `ms.ModelError` and names what was written, before anything runs:

```python
ms.Model.builder("broken").inoculate(ms.Strain("E. coli").grows(ms.monod(nutrient))).build()
# ModelError: strain 'E. coli' grows: it reads signal 'nutrient', which no device carries
```

## Model files and the command line

The `microsimulator` command runs a model from a file that defines `build(context)`. The context carries what the command line chose, so one file runs on any backend with any seed and parameters:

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

[`examples/culture_dish.py`](../../examples/culture_dish.py) is a model file of this shape, and runs like any other:

```console
uv run microsimulator run --model examples/culture_dish.py --backend cpu --seed 1 --steps 400 --dt 0.02 --output results/dish.json
```

`--parameter NAME=JSON` sets an entry of `context.parameters`. `--resume results/dish.json` continues a checkpoint with no model file, and the [desktop app](../../desktop/README.md) opens that checkpoint, or a document that `microsimulator export-definition` writes from the file, to watch the run. [Getting started](getting-started.md) walks through running, viewing, and resuming, and [tutorial commands by backend and shell](commands.md#choose-a-shell) has each command for every shell.

## Where to go next

- [Microfluidic devices](microfluidics.md): walls, flow, transport, and washout in the trap, clock, and biopixel models.
- [Growth, division, and cell types](biophysics-and-growth.md), [gene circuits](intracellular-dynamics.md), [signaling](signaling.md), and [plasmids and conjugation](discrete-state-and-contacts.md): each verb in depth, with a runnable model.
- [Models in C++](cpp.md): the same API from a program that links the library.
- [Models declared as data](../architecture/0032-native-model.md): how a declaration becomes a step.

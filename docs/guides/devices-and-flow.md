# Devices and flow

A device is where a model's cells live. It supplies the walls that confine them, the medium that flows past them, and the chemicals the medium carries. This guide works through the nutrient-fed trap and then widens to the other devices: chambers with pillars, a published biopixel cavity, and chips read from a design file. The engine chapter on [flow](../engine/flow.md) has the equations behind what is described here.

## What happens in the trap

[`examples/microfluidic_trap.py`](../../examples/microfluidic_trap.py) models a trap 40 micrometers deep, 20 wide, and 1.5 high, open on one side to a channel 20 micrometers wide. Medium runs down the channel and barely enters the trap, so the trap exchanges with the channel chiefly by diffusion. Nutrient therefore falls off from the mouth toward the back wall once a colony is consuming it.

One founder near the back wall grows into several hundred cells, and the thin cavity holds them as a monolayer. Growth and contact are solved together: cells push each other toward the mouth, and a cell's elongation falls linearly with the axial load on it until it stalls. The cells at the back carry the load of everything between them and the mouth, so they slow and stop. Cells at the mouth keep growing, spill into the channel, and are carried away. At seed 42 and a time step of 0.02 the model reaches about 950 cells by $t = 20$ and then holds between about 800 and 900 with continuous turnover.

Two of the model's constants set this behavior and are choices, not measurements. The stall load decides how much of the colony keeps growing, and the drag coefficient decides how strongly the colony resists the medium.

## One description, every layout

The whole device is one expression:

```python
chip = (
    _layout()
    .carrying(
        nutrient,
        ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
    )
    .removing_cells_where(ms.abs(ms.cell.y - CHANNEL_LENGTH * 0.5) > WASHOUT_Y)
    .resolved_at(SPACING)
)
```

`_layout()` draws the device as two boxes of fluid on a common floor: the channel, from $x = 0$ to its width and along the whole length in y, and the trap beside it, from the channel's wall at $x = 20$ back 40 micrometers and 20 wide about the channel's middle. Both are 1.5 high. Two ports open the window's lower and upper y sides, each across the whole side because it states no span: medium enters through the lower one at a mean speed of `FLOW_SPEED`, and leaves through the upper one, which holds the pressure.

Each verb adds one fact. `carrying` makes the medium carry a signal, and its `Medium` gives the signal's diffusion coefficient, the concentration of medium entering through a port that names none, the concentration held outside such a port where medium leaves, and the concentration the fluid starts with. `removing_cells_where` takes cells out of the model, here those carried more than `WASHOUT_Y` along the channel from the trap. `resolved_at` gives the spacing of the lattice the signals live on. A device without one takes a spacing that puts two sites through its shallowest fluid.

Cells and chemistry need different representations of the same walls. Contact mechanics uses exact geometric shapes, and signal transport uses a mask that marks each lattice site as fluid or solid and closes every face between the two. A device derives both from its one description, so a wall that stops a cell also stops diffusion and advection. When the model is built, the device lays out the walls, the mask, the ports, and the solved flow, on the backend the model runs on.

## The devices

| Device | Geometry | Example |
| --- | --- | --- |
| `Dish` | a cylinder whose barrel and caps hold the cells | [`culture_dish.py`](../../examples/culture_dish.py) |
| `Layout` | fluid boxes standing on a common floor, with optional ports | [`microfluidic_trap.py`](../../examples/microfluidic_trap.py), [`biopixel_trap.py`](../../examples/tutorials/biopixel_trap.py), [`mixer_device.py`](../../examples/mixer_device.py) |
| `Chamber` | walls stated one by one around an optional lattice | [`pillar_channel.py`](../../examples/tutorials/pillar_channel.py) |

A `Chamber` is the general case. It takes lists of planes, spheres, boxes, and cylinders, each with a permitted side, and a `Lattice` for the signals. The pillar channel is one box that keeps cells in and five cylinders that keep them out:

```python
return ms.Chamber(
    boxes=[channel],
    cylinders=pillars,
    lattice=LATTICE,
    walls_block_signals=True,
    ports=[ms.Port(ms.GridFace.Y_LOWER, speed=FLOW_SPEED), ms.Port(ms.GridFace.Y_UPPER)],
)
```

`walls_block_signals` marks every lattice site outside the box or inside a pillar as solid, which gives the chamber the same agreement between walls and mask that the other devices have by construction. Its ports open the lattice's whole lower and upper y sides, as the trap's do. A chamber's port always opens a whole side; a `Layout` takes ports that open part of one. Curved walls become staircases on the lattice, so narrow gaps between pillars need a spacing fine enough to resolve them.

## Flow

A device's flow is steady and free of inertia, and the engine solves it numerically. The default solver is the shallow one. It treats the device as a thin gap and solves for the pressure in it, letting the local height set how easily fluid passes. It suits traps and channels whose fluid stands on a common floor, and it routes flux around obstacles correctly, but it does not resolve the velocity profile between floor and roof. The resolved Stokes solver does, at higher cost, and it is the one to use for fully three-dimensional obstructions or when wall shear matters. In a `Layout` with `resolved_flow=True` it also places each wall where the layout's boxes draw it, so a channel resists by its drawn width even when that width is not a whole number of lattice spacings. The [flow chapter](../engine/flow.md#choosing-a-solver) compares the two.

The flow is solved once when the model is built. A growing colony changes it, and `resolving_flow_every` solves it again at a fixed cadence, with a `FlowFeedback` that says how the cells and the fluid act on each other:

```python
.resolving_flow_every(
    RESOLVE_INTERVAL,
    ms.FlowFeedback(max_volume_fraction=MAX_VOLUME_FRACTION),
)
```

Every cell then exchanges force with the medium. The fluid drags on a cell that it passes, and the cell pushes back on the fluid with the same force, spread over a fixed physical radius, four micrometers unless `averaging_radius` says otherwise, so the result does not change character when the lattice is refined. A cell that moves with the medium exerts nothing on it, a colony held in a trap resists the passing medium, and a colony that moves pushes the medium along with it. Crowding raises the drag on each cell by an amount that `hindrance` scales, and raises it more across a rod than along it. The same forces hold in the shallow solver, the resolved one, and a layout with ports.

The drag on a cell in open fluid is known, and what a colony adds to it is not: `hindrance` and the averaging radius need calibrating against the system being modeled, and the interval between solves needs checking by halving it. `last_step.fluid_force` is the total force on the cells, and `last_step.flow_coupling_residual` says how closely the fluid received its opposite.

## Changing the inlet medium

A `Medium`'s `inlet` is a number for medium of constant composition, or a schedule that gives the concentration as a function of model time. A model can then switch reservoirs, pulse an inducer, or ramp a nutrient as the valves and pumps of an experiment would.

```python
chip = (
    ms.Layout(
        boxes=[((0, 0, 0), (20, 120, 1.5)), ((20, 50, 0), (60, 70, 1.5))],
        size=(60, 120),
        ports=[ms.Port(ms.GridFace.Y_LOWER, speed=20.0), ms.Port(ms.GridFace.Y_UPPER)],
    )
    .carrying(nutrient, ms.Medium(diffusion=40.0, inlet=10.0, initial=10.0))
    .carrying(inducer, ms.Medium(diffusion=40.0, inlet=ms.pulse(0.0, 2.0, 5.0, 8.0)))
)
```

`ms.pulse(baseline, pulse, start, end)` holds the baseline and replaces it with the pulse value between the two times. `ms.InletSchedule(initial, times, values)` holds `initial` until the first time and `values[i]` from `times[i]` on, and with `ramp=True` it varies linearly between the listed times. The schedule is part of the model's definition, so a resumed run continues on the same composition. A change at the inlet reaches a point downstream after the flow's transit time.

## Changing the flow itself

A port's speed or pressure can change during a run as well. `ms.PortSchedule(times, values, ramp=False)` on a `Port` changes the speed the port carries, or the pressure it holds where it states no speed:

```python
ms.Port(
    ms.GridFace.Y_LOWER,
    low=0.0,
    high=10.0,
    speed=40.0,
    schedule=ms.PortSchedule([30.0, 60.0], [10.0, 40.0]),
)
```

This port carries 40 until time 30, 10 until time 60, and 40 again afterwards. With `ramp=True` the value moves linearly from each listed value to the next. Schedules on several ports switch a device between its inlets, pulse one of them, or stop the flow. The flow follows the ports at once, and the engine combines flows it has already solved, so a schedule costs no further solve.

A port that names no `media` takes the `inlet` of each medium where fluid enters through it and the `outlet` where fluid leaves. A port with a `speed` changes from one to the other at once. The flow through a port that holds a `pressure` is a result of the model, and cells that push on the fluid can turn it around. There the concentration outside goes from the outlet's to the inlet's in proportion to the mean speed inward, and reaches the inlet's at 1 µm a minute. That is slow beside the flow of a channel, which runs at tens of micrometers a minute, and it means that a small change in the flow never makes a large change in what enters.

## Reservoirs and recirculation

A port names the media just outside it, and that supply never runs out. A `Reservoir` is a finite supply: a well-mixed volume behind one or more ports, which the device can deplete or feed back.

```python
tank = ms.Reservoir("tank", volume=5.0e7, initial={nutrient: 10.0})
chip = ms.Layout(
    boxes=boxes,
    size=size,
    ports=[
        ms.Port(ms.GridFace.Y_LOWER, 0.0, 20.0, speed=30.0, reservoir="tank"),
        ms.Port(ms.GridFace.Y_UPPER, 0.0, 20.0, reservoir="tank"),
    ],
).with_reservoir(tank)
```

Here the outlet returns to the tank that feeds the inlet, so the colony draws down one fixed stock of nutrient. A reservoir with `feed_flow` and `feed` takes fresh medium at that rate and overflows the excess, which makes it a chemostat. A reservoir's ports must not draw more liquid than its feed and its other ports bring in. `last_step.reservoirs` holds each reservoir's concentrations after a step. Volumes are in cubic micrometers, so a microliter is $10^9$.

## Cells in the flow

A model with mechanics lets the device's flow carry every cell that is not fixed. The fluid drags on a cell as on a spheroid of the cell's length and width, so a cell that nothing else resists moves at the mean velocity of the fluid around it, out to two and a half of its radii, and turns as an elongated body turns in shear. Cells that the flow presses together or against a wall still do not overlap, and the contact that holds a cell back carries the drag of the flow past it. A device's `with_surface(ms.Surface(friction=...))` gives its walls friction on the cells they press on, such as the floor and roof of a trap shallower than a cell is wide. A cell they rub follows a smaller share of the flow, and a cell in a deeper channel, which no wall presses on, follows all of it. A step's `hydrodynamic_forces` are the forces the fluid exerted on each cell.

Cells stick to a device's surfaces where the surface has adhesion: `with_surface(ms.Surface(adhesion=ms.Adhesion(strength=..., binding_rate=..., unbinding_rate=..., force_scale=..., sites=...)))`. A pole that comes within reach of a wall binds links that hold it there, each link lets go sooner the harder the flow pulls on it, and a cell whose links have all let go is carried away. `model.links()` lists what holds each pole and the force it carried. [Adhesion](../engine/mechanics.md#adhesion) gives the rules.

How hard the flow pulls on a surface is its wall shear stress. `model.wall_shear_stress()` returns it in pascals for every site of the lattice, as an array of the lattice's shape that is zero wherever a site touches no wall. It needs a `Layout` with `resolved_flow=True`, because the shallow solver carries no profile across the gap. [`examples/wall_shear.py`](../../examples/wall_shear.py) reads the stress on the floor of a channel that narrows to a throat, where the fluid moves four times as fast and pulls on the floor over four times as hard:

```python
shear = model.wall_shear_stress()
floor = shear[:, :, 1]  # the lowest fluid sites, beside the floor
```

Cells that should stay put whatever pulls on them are fixed. A `Founder(fixed=True)` never moves, and a strain with `anchoring()` attaches each founder at one place along its length, drawn evenly: at each division the daughter on that place's side of the split stays fixed and the other is released into the flow. The pillar channel uses this to keep small attached populations in the wakes of its pillars while their released daughters travel downstream. Anchoring is a prescribed rule and makes no prediction about when real cells detach.

Cells leave the model through removal rules. A device's `removing_cells_where(condition)` takes any condition over a cell, such as `ms.abs(ms.cell.y - 60) > 50` for cells carried more than 50 micrometers along a channel from its middle. A strain's `dies_when(condition)` removes cells of that strain alone. Removal keeps stable identifiers and lineage, so analysis can count washout events and trace the ancestry of cells that are gone, and `model.last_step.removals` counts the removals of the last step.

## Devices from a chip design

A chip drawn in the [`microfluidics` design tool](https://github.com/marpaia/microfluidics) does not have to be described a second time. The tool writes each design as a scene, a JSON document that holds the chip's rectangles by layer, the height of each layer, and the flow the tool solved. `microsimulator.design` reads the scene as plain data, and a `Layout` turns a window of it into a device.

```python
import microsimulator as ms
from microsimulator.design import load_design_scene

scene = load_design_scene("trap_chamber.scene.json")
trap = scene.instance("trap")                 # one placed region, by its path in the design
window = scene.window(trap.low, trap.high)    # its fluid, in coordinates local to the window
along = [ms.Port(ms.GridFace.Y_LOWER, speed=20.0), ms.Port(ms.GridFace.Y_UPPER)]
chip = (
    ms.Layout(boxes=list(window.boxes), size=window.size, ports=along)
    .carrying(nutrient, ms.Medium(diffusion=40.0, inlet=10.0, initial=10.0))
    .resolved_at((5.0, 5.0, 0.825))
)
```

A window is any rectangle of the chip, in the design's micrometers. Its low corner becomes the device's origin and the glass becomes the floor at $z = 0$. Every rectangle is clipped to the window and rises from the floor to its layer's height, and where rectangles overlap the fluid is as high as the tallest. The two ports here open the window's whole lower and upper y sides and run medium along it from one end to the other. Every side a port does not open is wall, so a window should be drawn wide enough to hold everything that matters across the flow.

The scene also records how the design is meant to be run: the flow through each region, the viscosity, and the share of each fed liquid that arrives at each junction. These are physical quantities, and a port takes a speed in model units, so converting them requires choosing how many seconds one unit of model time stands for. The reader accepts scenes of format `0.6`, refuses any other version, and executes nothing.

### Ports and mixers

Where channels meet, each inlet carries its own liquid at its own rate. A `Layout` states this with ports: openings in the window's sides, each with a speed or a pressure and with the medium outside it.

```python
ms.Port(crossing.side, crossing.low, crossing.high, pressure=INLET_PRESSURE, media={dye: 1.0})
ms.Port(outlet.side, outlet.low, outlet.high, speed=-speed)
```

A port with a `speed` carries that mean speed over its open area, positive into the device and negative out of it. A port without one holds a `pressure` and carries whatever flow that pressure draws, and a device needs at least one such port. `media` gives the concentration of each signal just outside the port. A window lists the channels it cuts as `crossings`, which supply each port's side and span. [`examples/mixer_device.py`](../../examples/mixer_device.py) builds a three-inlet mixer this way and recovers the design's 20, 30, and 50 percent split among its liquids to within half a percent.

How far the liquids have mixed is a harder question than how they split, because numerical diffusion can mix streams that physics would keep apart. The default advection scheme is first-order and blends streams at every bend. A mixing study needs the limited second-order scheme, selected with `advecting(ms.SignalAdvectionKind.VAN_LEER)`, and about sixteen lattice sites across the channel. [`scripts/run_mixer_study.py`](../../scripts/run_mixer_study.py) measures the segregation of the streams at three sections of the mixer and compares it with the analytic value, and is the check to repeat for a mixer of your own.

## A biopixel trap from published dimensions

[`examples/tutorials/biopixel_trap.py`](../../examples/tutorials/biopixel_trap.py) models one cavity of the sensing array reported by Prindle et al. in [Nature 481, 39–44 (2012)](https://www.nature.com/articles/nature10722). It is a worked example of keeping three kinds of information apart.

| Basis | Values | Role |
| --- | --- | --- |
| Published methods | trapping region 100 × 85 × 1.65 µm, 25 µm between traps | the modeled cavity |
| Supplied CAD drawing | 496 outlines in a 16 × 31 layout, row pitch 0.125 drawing units | confirms the layout and its scale |
| Model choices | a 100 × 10 × 300 µm channel, 10 µm walls, inlet speed 20, nutrient and drag parameters | a qualitative single-trap run |

The example draws the device as a `Layout` of two boxes: the channel, 100 wide and 10 high, and the cavity off its side halfway along, from its mouth at $x = 100$ back 85 micrometers and 1.65 high. Both stand on the floor at $z = 0$. The model simulates one cavity under one chosen inlet condition. It does not represent the array's manifold or any coupling between traps.

The [drawing](../assets/devices) was supplied with the project, and the repository does not claim that it is the fabrication revision used in the paper. `microsimulator.masks` reads its outlines and returns drawing coordinates unchanged unless the caller supplies a scale:

```python
from microsimulator.masks import extract_rectangles, load_mask_polylines, match_rectangles

polylines = load_mask_polylines("docs/assets/devices/prindle.dxf")
rectangles_um = extract_rectangles(polylines, layer="Layer-2", unit_scale=1000.0)
traps_um = match_rectangles(rectangles_um, 110.0, 100.0)
```

Reading one drawing unit as one millimeter is an inference that the paper supports: the 0.100 outline matches the reported 100 micrometer trap, and the 0.125 pitch matches that plus the reported 25 micrometer spacing. The file's own unit header says inches, which cannot be reconciled with those sizes, so the reader never takes units from the header. The drawing holds 496 outlines where the paper speaks of a nominal 500.

## Units and time scales

Lengths are in micrometers. A model states what one unit of its time lasts with `time_unit`, as seconds, minutes, or hours, and it is minutes unless the model says otherwise. Every rate, speed, and time step is per that unit: the rate a strain `grows` at is the exponential rate of its length, so a rate of 1 doubles length in about 0.69 time units. Concentrations are dimensionless scales set by the inlet values.

A device carries a fluid, which is water at 20 °C unless `with_fluid` states another. `Fluid(viscosity)` takes the viscosity in Pa·s whatever the model's time unit. The viscosity leaves the velocity of a flow driven at a stated speed unchanged and sets its pressures: a pressure port states its pressure in pascals, and `last_step.ports` reports the pressure, flux, and mean speed at each port of a layout after its flow is solved.

The examples compress flow relative to growth to keep runs short. A chip flushed at microliters per minute moves its medium at millimeters per second or more, many orders of magnitude above the speeds used here. The biopixel example's nominal Péclet number, $UL/D = 20 \times 100 / 40 = 50$, describes that model only. Comparing a model with an experiment requires measured boundary conditions and material properties, and a sensitivity analysis over the transport and drag parameters.

## Choosing a time step and a lattice

A few rules keep a device model within what the numerics can deliver.

- Keep the drift per step below a cell radius. The fastest fluid speed times `dt` is the bound, and the report of a flow solve gives `max_speed`. The traps use `dt = 0.02` with a mean channel speed of 20.
- Let the lattice cover every position a cell can reach, with about one site of margin past each wall. Sampling a signal outside the lattice is an error.
- Keep the mechanical walls and the solid mask in agreement. The devices do this for you. A hand-built `Chamber` does it with `walls_block_signals=True`.
- Signals step by backward Euler, which treats transport and first-order losses implicitly and stays stable for stiff steps. Uptake by cells is explicit and still limits the time step.
- Halve the spacing, the time step, and the interval between flow solves in turn, and confirm that the quantity you report holds steady.

The [transport chapter](../engine/transport.md) explains the time step and the advection schemes, and [growth and chemistry](../engine/growth.md) explains how uptake is balanced against growth.

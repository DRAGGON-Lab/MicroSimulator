# Microfluidic devices: walls, flow, and washout

This tutorial connects device geometry, flowing media, and cell biology in runnable MicroSimulator models. The [modeling guide](../microfluidics.md) introduces the workflow and the choice of flow solver. Four examples cover the range:

These models use XY-only division jitter and finite-height 3D confinement. A thin cavity can encourage a monolayer, but it does not force a common center Z or eliminate tilt; walls and neighbors are held apart by contact forces, and a contact overlaps by its force divided by its stiffness, with walls a hundred times stiffer than cells by default. The [dimensionality audit](planarity.md) lists each device and reproduces these distinctions.

For backend selection, PowerShell syntax, quoted JSON parameters, and paths with spaces, see [tutorial commands by backend and shell](commands.md#choose-a-shell). Multiline commands on this page use POSIX shell backslashes; the guide provides the PowerShell equivalents and [explicit CPU, Metal, and CUDA trap launches](commands.md#run-the-same-trap-on-cpu-metal-or-cuda).

The microfluidic-trap, Danino, biopixel, and pillar tutorial founders state centerline length 3.5. A founder longer than the division length drawn for it, here from [3.2, 3.8], starts at that length. Its attachment, position, radius, and concentrations are as stated. A checkpoint restores saved geometry unchanged. See [founder initialization and volume conventions](biophysics-and-growth.md#length-and-volume).

| Model | Device | Demonstrates |
| --- | --- | --- |
| [`examples/culture_dish.py`](../../examples/culture_dish.py) | round dish | a `Dish`: one cylinder that holds the cells |
| [`examples/microfluidic_trap.py`](../../examples/microfluidic_trap.py) | monolayer trap + channel | flow, obstacles, drift, crowding-limited growth, washout |
| [`examples/tutorials/danino_clock.py`](../../examples/tutorials/danino_clock.py) | trap + channel | the full quorum clock in a device |
| [`examples/tutorials/biopixel_trap.py`](../../examples/tutorials/biopixel_trap.py) | biopixel array trap | reported cavity, CAD layout, monolayer model |

A device can also be read from a chip design; see [a device from a chip design](#a-device-from-a-chip-design).

Run any of them live:

In the [desktop app](../../desktop/README.md), open **Microfluidic trap** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.02, then press **Start run** and **Play**.

The trap example is sized to one population: a 40 by 20 micrometer trap, 1.5 micrometers deep, beside a 20 micrometer channel. Several hundred cells fill it as a monolayer. It solves growth and contact together with [contact dynamics](../architecture/0026-contact-dynamics.md): cells push each other toward the mouth with contact forces, and a cell's elongation falls linearly with the axial load on it, stopping at a stall load. The cells at the back carry the load of everything between them and the mouth, so they slow and stall, while cells at the mouth keep growing, spill into the channel, and wash out. At seed 42 and `--dt 0.02` the trap fills to about 510 cells by t = 20 and holds there with continuous turnover. The stall load is a model choice, not a measured mechanical response.

## Walls that cells and chemistry both respect

Mechanical walls are typed external constraints: infinite planes, spheres, axis-aligned
boxes, and z-aligned cylinders, each with an inside or outside permitted region. A round
culture dish is a single inside cylinder whose barrel is the wall and whose caps confine the
monolayer. The `Dish` device states it:

```python
return (
    ms.Model.builder("culture dish")
    .on(context.on)
    .seed(context.seed)
    .inside(ms.Dish(radius=DISH_RADIUS, height=DISH_HEIGHT))
    .inoculate(ecoli, founders)
    .reserving(20_000)
    .build()
)
```

A `Chamber` takes walls stated one by one, as lists of `PlaneConstraintInit`,
`SphereConstraintInit`, `BoxConstraintInit`, and `CylinderConstraintInit`, around an optional
`Lattice` for signals. The [pillar channel](flow-solvers.md) is built this way.

Constraints alone are invisible to signals. The signal grid's obstacle mask closes every
lattice face between fluid and solid voxels, so diffusion and advection stop at walls, and
sampling near a wall renormalizes over fluid sites. Each device lays out its mask from the
same description as its constraints, so the two agree; a `Chamber` does so with
`walls_block_signals=True`.

## Devices from one description

`TrapChannel` describes an open-sided trap fed by a straight channel and lays out every
engine input from that one description. The trap example declares its chip, its strain, and
its model in one `build` function:

```python
import microsimulator as ms

def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    ecoli = (
        ms.Strain("E. coli")
        .with_radius(CELL_RADIUS)
        .grows(ms.monod(nutrient, rate=BASE_GROWTH_RATE, half=NUTRIENT_K))
        .consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))
        .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
    )
    # The device is loaded flooded with fresh media before flow starts.
    chip = (
        ms.TrapChannel(trap=TRAP, channel_width=CHANNEL_WIDTH, channel_length=CHANNEL_LENGTH)
        .flowing(FLOW_SPEED)
        .carrying(
            nutrient,
            ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
        )
        .washing_out_beyond(WASHOUT_Y)
        .resolved_at(SPACING)
    )
    # The founder sits five micrometers in front of the trap's back wall.
    founder = ms.Founder(position=(TRAP[0] - 5.0, 0.0, 0.0), length=3.5)
    return (
        ms.Model.builder("microfluidic trap")
        .on(context.on)
        .seed(context.seed)
        .inside(chip)
        .inoculate(ecoli, [founder])
        .mechanics(ms.Mechanics(flow_drift=True, load=ms.linear_load(GROWTH_STALL_LOAD)))
        .resolving_flow_every(
            RESOLVE_INTERVAL,
            ms.FlowFeedback(
                drag=DRAG_COEFFICIENT,
                max_volume_fraction=MAX_VOLUME_FRACTION,
                moving_biomass=True,
            ),
        )
        .reserving(2_000)
        .build()
    )
```

`trap` is the trap's depth, width, and height. The trap is centered on the x axis with its
open face, the mouth, at `x = 0` and its back wall at `x = trap depth`. The channel runs along
y between `x = -channel_width` and `x = 0` at the trap's height, and media flows along +y. A
`channel_length` of zero stands for six trap widths, and `wall_thickness` sets the solid
blocks that seal the trap's other three sides. The trap example and the Danino clock each
pass their own dimensions.

Each verb says one more thing about the device. `flowing` gives the mean inlet speed.
`carrying` makes the medium carry a signal: a `Medium` gives its diffusion, the concentration
entering at the inlet, the concentration held outside the outlet, and the concentration the
fluid starts at. `resolved_at` gives the lattice spacing; a device without one takes a
spacing that puts two sites through its shallowest fluid. When the model is built, the device
lays out the box walls for mechanics, the solid mask, the fixed inlet and outlet boundaries
on the y axis, and the numerically solved steady device flow on the grid's face-staggered
velocity field (see [numerical flow and drag from cells](#numerical-flow-and-drag-from-cells)).
The solve executes on the backend the model runs on, `context.on` in a model file. Flow runs
through the channel, circulates weakly at the open trap face, and the dead-end trap
exchanges with the channel chiefly by diffusion in this model.

## A device from a chip design

A chip drawn in the [`microfluidics` design tool](https://github.com/marpaia/microfluidics) need not be stated again here. That tool writes each design as a scene, one JSON document holding the chip's rectangles by layer, each layer's height, and the flow it solved. `microsimulator.design` reads the scene as plain data, and a `Layout` makes a window of it a device like those above. The reader is part of the engine: C++ programs call it through [`microsimulator/design.hpp`](../../cpp/include/microsimulator/design.hpp).

```python
import microsimulator as ms
from microsimulator.design import load_design_scene

scene = load_design_scene("trap_chamber.scene.json")
trap = scene.instance("trap")                    # one placed region, by its path in the design
window = scene.window(trap.low, trap.high)       # its fluid, in coordinates local to the window
chip = (
    ms.Layout(boxes=list(window.boxes), size=window.size)
    .flowing(20.0)
    .carrying(nutrient, ms.Medium(diffusion=40.0, inlet=10.0, initial=10.0))
    .resolved_at((5.0, 5.0, 0.825))
)
```

`python -c "import json; from microfluidics.project import Project; print(json.dumps(Project('trap_chamber.py').scene()))"` writes a design's scene with the design tool installed; MicroSimulator needs only the file.

A window is any rectangle of the chip, in the design's micrometers. Its low corner becomes the device's origin and the glass its floor at `z = 0`, so positions stay small beside the chip's own millimeter coordinates; `window.local(x, y)` maps a point of the design, and `window.origin` is the low corner. Every rectangle is clipped to the window and rises from the floor to its layer's height. Of a row of repeated features, such as the trenches of a mother machine, only those that reach the window are placed.

A `Layout` is fluid drawn as boxes standing on a common floor; where boxes overlap, the fluid is as high as the tallest. Without ports, it takes media in through the window face named by `inlet` (the lower y face unless stated; any of the four sides) and out through the face opposite. Both must cut fluid, and the channel continues past them as it meets them. The other two sides are walls: fluid the window cuts there ends there, so a window is drawn wide enough to hold what matters across the flow. [Ports](#several-inlets-ports-and-mixers) state several inlets and outlets on any sides. The lattice's site centers cover the window at the spacing `resolved_at` states, with a voxel of wall beyond each walled side and below the floor.

Walls follow the drawn edges exactly, with the half-voxel staircase of any mask. The window above draws the fluid `BiopixelTrap` states by hand: a channel 100 wide, 300 long, and 10 high beside a cavity 85 deep, 100 wide, and 1.65 high.

The scene also carries what the design says of how the chip is run. `scene.flows_of("trap")` gives the flow through a region with its mean speed in millimeters per second, `scene.viscosity_mpa_s` the viscosity, and `scene.fraction(species, vertex)` the share of a fed species arriving at a vertex of the flow graph, from 0 to 1, which scales a reservoir concentration into an inlet value. These are physical quantities, and the speed `flowing` takes is in model units: converting needs the model's choice of seconds per model time unit. A chip flushed at microliters per minute moves its medium at millimeters to hundreds of millimeters per second, many orders above the speeds these tutorials use, and the limit on drift per step under [numerical guidance](#numerical-guidance) then binds for cells loose in the channel. `scene.passes` reports whether the design passed the design tool's own checks; the reader does not refuse one that did not.

The reader takes scenes of format `0.6`, at patch `0.6.0` or later, and refuses any other version, since a field of another version may mean something else. It reads the fields it names, passes over every other, and executes nothing.

## Several inlets: ports and mixers

Where channels meet, as at the junction of a mixer, each inlet carries its own liquid at its own flow rate. A device states that with ports: openings in the window's sides, each with a speed or a pressure and with the media outside it. A design window lists the channels it cuts as `crossings`, which give each port's side and span. [`examples/mixer_device.py`](../../examples/mixer_device.py) builds a whole mixer chip this way, from a window that cuts each of the chip's four access pads through its middle:

```python
window = window_of(scene)
inlets = sorted(
    (crossing for crossing in window.crossings if crossing.side == ms.GridFace.Y_LOWER),
    key=lambda crossing: crossing.low,
)
(outlet,) = (crossing for crossing in window.crossings if crossing.side == ms.GridFace.X_UPPER)
ports = [
    ms.LayoutPort(
        crossing.side,
        crossing.low,
        crossing.high,
        pressure=INLET_PRESSURE,
        media={
            MARKER: MARKS[inlet],
            **{liquid: float(other == inlet) for other, liquid in enumerate(LIQUIDS)},
        },
    )
    for inlet, crossing in enumerate(inlets)
]
# Microliters per minute to cubic micrometers per second, over the cut pad.
(leaving,) = scene.flows_of(OUTLET)
flux = abs(leaving.flow_ul_min) * 1.0e9 / 60.0
speed = flux / ((outlet.high - outlet.low) * outlet.height)
ports.append(ms.LayoutPort(outlet.side, outlet.low, outlet.high, speed=-speed))
return ms.Layout(
    boxes=list(window.boxes),
    size=window.size,
    ports=ports,
    wall_thickness=WALL_THICKNESS,
    flow_tolerance=FLOW_TOLERANCE,
)
```

A port with a `speed` carries that mean speed over its open area, positive into the device and negative out of it. A port without one holds a `pressure`, zero unless stated, and carries whatever flow that draws; a device needs at least one. `media` names the concentration of each signal in the media just outside the port, which enters where the port's flow runs inward. A signal a port does not name takes its `Medium`'s inlet concentration where the port's flow runs inward and its outlet concentration elsewhere. The geometry continues past the window through each port, and the rest of every side is wall. The lattice has one layer of sites outside each side, so that each port opens through it.

Every side that holds a port is a fixed boundary with a patch at each port carrying that port's media, and the flow through the ports is solved when the model is built. `resolved_flow=True` uses the resolved Stokes solver in place of the shallow one, and `flow_tolerance` is the flow solver's relative residual.

Which crossing is an inlet, at what speed or pressure and with what media is the model's to state. The scene supplies what a design knows: `scene.flows_of(channel)` gives each feeding channel's flow and mean speed, and `scene.fraction(species, vertex)` what arrives at a junction. For a mixer whose liquids are carried through in seconds, the natural model time unit is the second, and a speed in millimeters per second is a thousand model units of micrometers per second.

The design tool takes liquids as fully mixed at every vertex. A simulated junction does not: beside each other in one channel, liquids mix only as fast as they diffuse, and the whole chip can be simulated to see how far. The mixer example holds its three inlets at one pressure and gives the outlet the total flow the design states, so that the split among the liquids is the flow solver's own: 19.7, 29.8 and 50.5 percent at a spacing of 50, against the design's 20, 30 and 50.

How far the liquids have mixed is a harder question than how they split, and the answer depends on the grid and the advection scheme. [`scripts/run_mixer_study.py`](../../scripts/run_mixer_study.py) measures the segregation of the half-share liquid across the mixing channel, 1 for streams side by side and 0 for a blend, at three sections, and compares it with what diffusion alone gives a plug flow in a channel of that width:

| Spacing | Sites across | Scheme | Just joined | After one bend | Serpentine end |
| --- | --- | --- | --- | --- | --- |
| 50 | 4 | upwind | 0.323 | 0.013 | 0.000 |
| 50 | 4 | van Leer | 0.493 | 0.116 | 0.000 |
| 25 | 8 | upwind | 0.449 | 0.059 | 0.000 |
| 25 | 8 | van Leer | 0.586 | 0.252 | 0.009 |
| 12.5 | 16 | upwind | 0.529 | 0.131 | 0.000 |
| 12.5 | 16 | van Leer | 0.621 | 0.296 | 0.019 |
| | | expected | 0.646 | 0.303 | 0.019 |

Three things follow. First-order upwinding blends the streams at each bend, and refinement alone recovers that slowly: at 16 sites across it is still worse than the limited scheme at 8. The limited scheme at 16 sites across reproduces the expected values to within a few percent, and at 8 it is close where the streams are still distinct. And for this mixer the answer itself is that the liquids leave mostly but not wholly mixed: the difference between the streams has fallen to about 14 percent of what it began as, because the serpentine holds the stream for nearly two of diffusion's own time constants across the channel. A mixing question therefore needs the limited scheme, a spacing that puts about sixteen sites across the channel, and this kind of check; four sites across answers the split and nothing about the mixing. Transport and the flow solve [visit the fluid sites alone](../architecture/0029-transport-over-fluid-sites.md), so the fine grid costs what its channels cost and not what the chip's whole box does: each of the study's finest rows takes a few minutes on a laptop CPU, flow solve included. The expected values assume the shallow solver's plug flow; a real channel's velocity profile adds dispersion that neither they nor this solver include.

Underneath, `Simulation.solve_depth_averaged_port_flow` and `Simulation.solve_resolved_port_flow` take a grid and a list of `FlowPort`, each a face of the grid, a `GridFacePatch` of its boundary sites, and a speed or a pressure. A fixed boundary's `patches` give parts of one face their own media, and `Simulation.set_signal_boundary_patch_values(face, patch, values)` changes one. A fixed face is a reservoir wherever fluid touches it, port or not, so a grid that opens ports by hand keeps the rest of each port's face solid, as `Layout` does.

## Changing the inlet media

The media entering at the inlet carries one concentration per signal, and the solved flow
carries that composition down the channel. A `Medium`'s `inlet` is a number for media of
constant composition, or an `InletSchedule` that gives the concentration as a function of
model time, so a model can switch reservoirs, pulse an inducer, or ramp a nutrient as an
experiment's valves and pumps would:

```python
nutrient = ms.Signal("nutrient")
inducer = ms.Signal("inducer")

# The inducer is supplied at concentration 2 from t = 5 until t = 8.
chip = (
    ms.TrapChannel(trap=(40.0, 20.0, 1.5), channel_width=20.0)
    .flowing(20.0)
    .carrying(nutrient, ms.Medium(diffusion=40.0, inlet=10.0, initial=10.0))
    .carrying(inducer, ms.Medium(diffusion=40.0, inlet=ms.pulse(0.0, 2.0, 5.0, 8.0)))
)
```

`ms.pulse(baseline, pulse, start, end)` holds `baseline`, replaced by `pulse` from `start`
until `end`. `ms.InletSchedule(initial, times, values)` holds `initial` until `times[0]` and
`values[i]` from `times[i]`; `ramp=True` varies the concentration linearly between the listed
times instead of switching, and holds the last value afterwards. Each step begins by setting
the inlet to its composition at the present time. The schedule depends only on model time
and is part of the model's definition, which a checkpoint holds, so a resumed run continues
on the same composition.

A change at the inlet reaches a point downstream after the transit time of the flow, and the
first-order upwind transport spreads a sharp switch over a few voxels on the way. On the
engine underneath a model, `Simulation.set_signal_boundary_values(face, values)` replaces the
values of any fixed boundary of the signal grid.

## Flow on signals and on cells

The velocity field advects every signal with conservative upwind face fluxes under all three signal integrators. With `ms.Mechanics(flow_drift=True)`, the model translates each non-fixed cell using the velocity sampled at its center and rotates it with a finite-aspect Jeffery approximation, so escaped cells travel down the channel and rods rotate in shear. That velocity is part of the contact solve, so cells the flow presses together or into a wall do not overlap. The [flow-drift design](../architecture/0021-flow-drift.md) describes this kinematic approximation and its integration limits.

## Washout

Cells that reach the end of the channel leave the model. A trap device states the distance:

```python
WASHOUT_Y = CHANNEL_LENGTH * 0.5 - 10.0

chip = ms.TrapChannel(...).washing_out_beyond(WASHOUT_Y)
```

`washing_out_beyond(distance)` removes cells further than `distance` from the origin along
y, the axis the trap's channel runs along. Every device also takes
`removing_cells_where(condition)`, with any condition over a cell, such as
`ms.abs(ms.cell.y) > WASHOUT_Y`, and a strain's `dies_when(condition)` removes cells of that
strain alone. A step removes cells after its divisions and before growth, and
`model.last_step.removals` counts them.

Removal keeps stable identifiers and lineage history, so analysis can count washout events
and trace removed cells' ancestry from checkpoints.

## Numerical flow and drag from cells

The shallow solver solves `div_xy(H*m*grad_xy(p)) = 0` with one pressure per depth column. The default mobility is proportional to H², so integrated flux has the required H³ gap dependence. Harmonic face conductance and conservative lifting provide the face field used by transport. The shallow solver requires contiguous columns above a common floor; full three-dimensional obstructions require the resolved Stokes solver. Both support a prescribed inlet speed and execute on the selected native backend.

A device's flow is solved once, when the model is built. `resolving_flow_every` solves it again around the colony at a fixed cadence, and a `FlowFeedback` says how the colony resists it:

```python
.resolving_flow_every(
    RESOLVE_INTERVAL, ms.FlowFeedback(drag=DRAG_COEFFICIENT, fixed_cells_only=True)
)
```

The pillar, Danino, and biopixel examples use this stationary closure: only fixed, attached cells lower the mobility of the flow, and free cells do not form a matrix. The trap passes `moving_biomass=True` instead, with every cell and its center velocity from contact mechanics, so the biomass drags the fluid toward its own velocity and not toward rest. A stalled cell resists passing medium, and a moving cell can also drive flow. At the default timestep of 0.02, the trap's interval of five steps refreshes the flow every 0.1 model time units. Biomass is deposited conservatively over the fixed physical `averaging_radius`, four length units unless stated, and only the resistance formula caps density, at `max_volume_fraction`. The drag coefficient and smoothing radius require calibration; grid size and refresh interval require numerical sensitivity checks.

The same operations are methods of the engine underneath a model, `model.simulation`: `solve_depth_averaged_flow` and `solve_resolved_flow` take a grid and return a velocity field with a report, `deposit_biomass` spreads cells over a grid, and `shallow_flow_coupling` turns a deposit into the mobility and body force of the closure. For resolved wall profiles the resolved solver needs adequately resolved gaps. It solves a fixed Stokes-Brinkman block system by flexible GMRES and reports true momentum/block residuals and divergence. `min_gap_voxels` is diagnostic rather than a guarantee. The [flow tutorial](flow-solvers.md) gives the solver assumptions and analytic checks, and [nutrient validation](nutrient-validation.md) measures spatial growth, conservation, and refinement effects.

## A source-backed Prindle biopixel example

The [`prindle.dwg` and `prindle.dxf` files](devices) supplied with this tutorial are associated with the sensing-array project reported by Prindle et al. in [Nature 481, 39–44 (2012)](https://www.nature.com/articles/nature10722). Their provenance is recorded beside the files. The repository does not assert that this drawing is the exact fabrication revision used for the published experiments.

The example deliberately separates three kinds of information:

| Basis | Values used or observed | Role in the example |
| --- | --- | --- |
| Published methods | trapping region 100 x 85 x 1.65 micrometers; 25-micrometer trap spacing; nominal arrays of 500 and 12,000 biopixels | source of the modeled cavity dimensions and context for the array scale |
| Supplied CAD | 496 matching model-space `Layer-2` outlines in a 16 x 31 layout; raw outline size 0.110 x 0.100 drawing units; raw row pitch 0.125 | validates the supplied layout and its source-specific scale, but does not define cavity walls or layer thicknesses |
| Model choices | one 100 x 85 x 1.65 cavity beside a 100 x 10 x 300 micrometer channel; 10-micrometer numerical walls; mean inlet speed 20 micrometers per model time unit; chosen nutrient, drag, and re-solve parameters | defines a qualitative single-trap simulation, not a calibrated reconstruction of the experimental device |

The trapping-region dimensions and spacing come from the [published supplementary methods](https://media.springernature.com/original/springer-static/esm/art%3A10.1038%2Fnature10722/MediaObjects/41586_2012_BFnature10722_MOESM313_ESM.pdf), not from subtracting a guessed wall inset from the CAD. `BiopixelTrap` therefore defaults to a 100 x 85 x 1.65 micrometer cavity, which spans 0 to `trap_depth` in x with its open face at `x = 0` and stands on the floor at `z = 0`. Its channel dimensions and wall thickness remain ordinary keyword arguments, and the example states every one:

```python
chip = (
    ms.BiopixelTrap(
        trap_depth=TRAP_DEPTH,
        trap_width=TRAP_WIDTH,
        trap_height=TRAP_HEIGHT,
        channel_width=CHANNEL_WIDTH,
        channel_height=CHANNEL_HEIGHT,
        channel_length=CHANNEL_LENGTH,
        wall_thickness=WALL_THICKNESS,
    )
    .flowing(FLOW_SPEED)
    .carrying(
        nutrient,
        ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
    )
    .washing_out_beyond(WASHOUT_Y)
    .resolved_at(SPACING)
    .solving(solver)
)
# The founder sits at the middle of the cavity, halfway up it.
founder = ms.Founder(position=(TRAP_DEPTH * 0.5, 0.0, TRAP_HEIGHT * 0.5), length=3.5)
```

### Reading the supplied CAD layout

`microsimulator.masks` is a bounded, data-only reader for model-space `LWPOLYLINE` geometry. It returns drawing coordinates unchanged unless the caller provides an explicit, source-specific `unit_scale`:

```python
from microsimulator.masks import extract_rectangles, load_mask_polylines, match_rectangles

polylines = load_mask_polylines("docs/tutorials/devices/prindle.dxf")
raw_rectangles = extract_rectangles(polylines, layer="Layer-2")
raw_traps = match_rectangles(raw_rectangles, 0.110, 0.100, tolerance=0.001)

rectangles_um = extract_rectangles(polylines, layer="Layer-2", unit_scale=1000.0)
traps_um = match_rectangles(rectangles_um, 110.0, 100.0, tolerance=1.0)
```

For this file, treating one drawing unit as one millimeter is an inference corroborated by the publication: the raw 0.100 outline dimension maps to the reported 100-micrometer trap dimension, and the raw 0.125 row pitch maps to that dimension plus the reported 25-micrometer spacing. The DXF also stores `$INSUNITS=1`; [Autodesk documents `INSUNITS` as automatic insertion-scaling metadata and code 1 as inches](https://help.autodesk.com/cloudhelp/2026/ENU/AutoCAD-Core/files/GUID-A58A87BB-482B-4042-A00A-EEF55A2B4FD8.htm), which does not reconcile with these feature sizes. The reader therefore does not infer physical units from this header or impose the conversion on other drawings.

Both raw and scaled queries yield 496 outlines in a 16 x 31 layout. Their centers span 2.4 x 3.75 millimeters after the inferred conversion; the rows have a 125-micrometer pitch, while column pitches are 135, 160, or 172.5 micrometers. The published device is described nominally as having 500 biopixels, so the documented result preserves the distinction between the paper's nominal count and this file's exact count.

With `include_blocks=True`, the reader also exposes geometry in unplaced block definitions and records each block name. It does not apply `INSERT` transforms. The supplied file contains substantial `Layer-5` block geometry, but without a process map the tutorial does not assign that layer a physical role or infer cross-layer registration from it.

The executable example loads and checks this layout, then simulates one cavity using the independently published dimensions. That single-trap reduction assumes one selected local inlet condition; it does not assert uniform flow across the array, reproduce the array manifold, or include inter-trap coupling. Run it live:

In the [desktop app](../../desktop/README.md), open **Biopixel trap** from the library. Under **Settings**, set the seed to 5 and leave the time step at 0.02, then press **Start run** and **Play**.

## Units and timescales

Model lengths are expressed in micrometers. Only the 100 x 85 x 1.65 trapping region is taken from the published methods; the table above identifies the remaining geometry and transport inputs as model choices.

Time is a model growth scale. The rate a strain `grows` at is the exponential rate of cell length, so `BASE_GROWTH_RATE = 1.0` doubles cylindrical length in `ln 2 ≈ 0.69` model time units. Biochemical biomass includes an end contribution and therefore does not obey that exact exponential law. Mapping that doubling to a biological duration, such as 30 minutes, is illustrative and would make one model time unit about 43 minutes; it is not a calibration performed by this example. Nutrient and AHL levels are dimensionless concentration scales set by their inlet values and coupling parameters.

For the biopixel example's configured channel values, `U = 20`, `L = 100`, and `D = 40` give a nominal channel-scale Péclet number `U L / D = 50`. That number characterizes this model only. Velocity is nonuniform, flow inside the dead-end cavity is much weaker, and no experimental flow or diffusivity measurements are fitted here, so the example makes no claim of experimental Péclet-number fidelity.

The model also does not reproduce an experimentally established separation between transport and growth timescales. Its initial signal field is primed with inlet media, and its transport coefficients are chosen for a tractable tutorial run. Quantitative comparison with an experiment would require measured boundary conditions and material properties, grid and timestep convergence, and sensitivity analysis over the channel, transport, drag, and feedback parameters.

## Numerical guidance

- Choose `dt` so the largest per-step drift, the fastest fluid speed times `dt`, stays below
  a cell radius; the report of a flow solve gives `max_speed`, and the trap examples use
  `dt = 0.02` with a mean channel speed of 20.
- Forward Euler enforces its stability bound from the per-site advective outflow; the trap models select backward Euler for stiff transport and affine losses. Explicit cellular uptake still constrains the timestep.
- Transport upwinds to first order unless the device names another scheme. That blends streams wherever flow crosses the grid at an angle, which matters when the question is how far liquids have mixed and seldom otherwise. `advecting(ms.SignalAdvectionKind.VAN_LEER)`, a verb of the environment a device's other verbs return, selects the [limited second-order scheme](../architecture/0028-limited-advection.md), which keeps a front sharp and never overshoots. Its implicit solve settles only while one step carries the fastest fluid across about six sites or fewer; a longer step is refused with a message that says so. Its explicit stability bound is half as long in its advective part.
- The implicit solve's relative tolerance is the accuracy the step delivers: it asks for
  that reduction of the residual the step starts with, so a model gets what it asked for
  regardless of its concentration scale. These models keep the engine defaults.
- Let the lattice of site centers cover every position a cell can reach, with about a voxel
  of margin past each wall: sampling outside the lattice is an error.
- Keep the mechanics walls enclosing the solid mask. The devices mark a site solid
  when its center lies inside a wall, and the contact solve keeps every cell center about a
  cell radius clear of each wall, so a cell against a wall always has a fluid site to
  sample. A `Chamber` with `walls_block_signals=True` follows the same rule; the
  [pillar channel](flow-solvers.md) shows it for curved walls.
- A sampling position whose whole stencil is solid raises an error rather than returning
  zero.

## Uptake and time integration

The tutorials consume the actual biochemical biomass increment `Delta B / yield`, written `consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))`, where `B = pi*r²*(length + 2*r)`. Division conserves this amount, which is distinct from geometric capsule volume. `growth_rate * B` is not the realized biomass rate under the length-growth law.

Backward Euler is the baseline for their stiff transport and affine losses. Cellular sinks remain explicit; native biological failure restores growth, species, signals, time, and the prior solver report. A model's rules, divisions, and removals run before that step and are separate operations. No rejected step may be counted as successful growth. The Danino circuit is a qualitative example: its AHL secretion uses intracellular concentration times B, and its AiiA loss, declared with `degrades`, uses a conservatively smoothed enzyme amount. Its parameters and oscillations are not experimentally calibrated.

The biopixel model explicitly passes `solving` a `SignalSolveParameters` with absolute residual tolerance `1e-5` because binary32 noise at concentration 10 and its fine depth spacing prevents reliable convergence at `1e-6`. This is a model-scale numerical choice, not a biological accuracy claim.

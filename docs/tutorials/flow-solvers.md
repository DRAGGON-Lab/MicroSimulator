# Solved flow in a pillar channel

The [pillar-channel model](../../examples/tutorials/pillar_channel.py) combines cylindrical walls, a depth-integrated flow calculation, attached founder lineages, and released daughters:

Cells retain three-dimensional mechanics inside the channel walls at Z=±3. XY-only division jitter and depth-integrated flow do not impose a planar cell constraint; fixed founders remain attached while released daughters can move and tilt within the finite-height chamber. See the [dimensionality audit](planarity.md).

For backend selection, PowerShell syntax, quoted JSON parameters, and paths with spaces, see [tutorial commands by backend and shell](commands.md#choose-a-shell). Multiline commands on this page use POSIX shell backslashes; the guide provides the PowerShell equivalents and [explicit CPU, Metal, and CUDA trap launches](commands.md#run-the-same-trap-on-cpu-metal-or-cuda).

In the [desktop app](../../desktop/README.md), open **Pillar channel** from the library. Under **Settings**, set the seed to 7 and leave the time step at 0.01, then press **Start run** and **Play**.

## Geometry and flow

Mechanics uses continuous cylinders. The transport mask classifies voxel centers against those same cylinders, without shrinking their radii. Staircase walls approximate the physical geometry; curved-wall error and narrow gaps require refinement. Fluid-only, face-connected interpolation keeps solid concentrations out of cell exchange. A cell with no fluid sampling support is rejected rather than given artificial access through a wall.

The channel's six-micrometer depth is represented by two three-micrometer fluid layers. The shallow solver uses one pressure per x/y column and depth-integrated conductance `H*m`, with base `m` proportional to `H²`. It routes flux around the pillars and lifts it conservatively to the signal grid.

The model states the walls once, as a `Chamber`: one box that holds the cells in, five cylinders that keep them out, and the lattice the nutrient lives on.

```python
LATTICE = ms.Lattice(origin=(-42.0, -118.0, -4.5), shape=(22, 60, 4), spacing=(4.0, 4.0, 3.0))

def _device() -> ms.Chamber:
    channel = ms.BoxConstraintInit()
    channel.center = ms.Vec3(0.0, 0.0, 0.0)
    channel.half_extents = ms.Vec3(CHANNEL_HALF_WIDTH, CHANNEL_HALF_LENGTH, CHANNEL_HALF_HEIGHT)
    channel.coefficient = 1.0
    channel.allowed_region = ms.ConstraintRegion.INSIDE

    pillars: list[ms.CylinderConstraintInit] = []
    for x, y in PILLARS:
        pillar = ms.CylinderConstraintInit()
        pillar.center = ms.Vec3(x, y, 0.0)
        pillar.radius = PILLAR_RADIUS
        pillar.half_height = CHANNEL_HALF_HEIGHT + 1.0
        pillar.coefficient = 1.0
        pillar.allowed_region = ms.ConstraintRegion.OUTSIDE
        pillars.append(pillar)
    return ms.Chamber(
        boxes=[channel],
        cylinders=pillars,
        lattice=LATTICE,
        walls_block_signals=True,
        y_flow_faces=True,
    )
```

`walls_block_signals` makes every lattice site outside the channel or inside a pillar solid, so the walls the cells feel are the walls the medium feels. `y_flow_faces` makes the lattice's lower and upper y faces the inlet and outlet. The lattice reaches one site past the side walls, the floor, and the roof. The flow and the nutrient are then stated on the device:

```python
channel = (
    _device()
    .flowing(FLOW_SPEED)
    .carrying(
        nutrient,
        ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
    )
    .washing_out_beyond(WASHOUT_Y)
)
```

`flowing` sets the mean inlet speed. The flow is solved when the model is built, on the backend the model runs on.

The shallow approximation requires contiguous depth columns with a common floor. It does not resolve wall shear, flow within the gap, or the in-plane viscous stresses of a full Brinkman model. CPU, Metal, and CUDA implement the numerical solve independently, retaining accelerator vectors on device.

## Attached cells and prescribed shedding

The founders are fixed cells in pillar wakes, and their strain anchors its lineages:

```python
biofilm = (
    ms.Strain("biofilm")
    .with_radius(CELL_RADIUS)
    .grows(ms.monod(nutrient, rate=BASE_GROWTH_RATE, half=NUTRIENT_K))
    .consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))
    .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
    .anchoring()
)
founders = [
    ms.Founder(position=(x, y, 0.0), direction=(0.0, 1.0, 0.0), length=3.5, fixed=True)
    for x, y in FOUNDER_SITES
]
```

A fixed founder remains attached: mechanics never moves a fixed cell. With `anchoring()`, a fixed cell's position when the model is built is its lineage's adhesion site. At division, the daughter nearer that site stays fixed and the farther daughter is released. Anchoring by site, not by daughter order, keeps the attached lineage in its wake; an anchor that walked with every division could end inside a pillar. This is a prescribed attachment rule, not a detachment prediction. Free daughters move at the sampled fluid velocity with a finite-aspect Jeffery orientation approximation inside the contact solve (`ms.Mechanics(flow_drift=True)`), and `washing_out_beyond(WASHOUT_Y)` removes them ten micrometers short of the channel's end.

Drift uses midpoint substeps bounded by grid displacement and angular change. The angular limit bounds each substep and does not clip the total rotation. The full growth/drift/contact split is first order, so reduce the outer timestep and check mechanics convergence for quantitative motion.

Only attached cells contribute stationary porous resistance. Every hundred steps the model solves the flow again against them:

```python
return (
    ms.Model.builder("pillar channel")
    .on(context.on)
    .seed(context.seed)
    .inside(channel)
    .inoculate(biofilm, founders)
    .mechanics(ms.Mechanics(flow_drift=True))
    .resolving_flow_every(
        RESOLVE_INTERVAL, ms.FlowFeedback(drag=DRAG_COEFFICIENT, fixed_cells_only=True)
    )
    .reserving(10_000)
    .build()
)
```

`FlowFeedback` spreads each fixed cell's biomass over `averaging_radius`, four length units unless stated, and lowers the mobility of the flow where the biomass is. The amount-conserving smoothing radius has physical units and stays fixed under grid refinement. The density is capped only inside the empirical resistance formula; biomass itself is conserved. Three small anchors should not be presented as a validated bulk biofilm blockage experiment. Freely advected daughters do not form a stationary matrix.

Nutrient uptake in the tutorial, `consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))`, equals the actual increment of biochemical biomass `B = pi*r²*(length + 2*r)` divided by the chosen yield. Backward Euler treats transport and affine loss implicitly; explicit cell uptake still requires an affordable step, and a rejected native biological step rolls back growth and chemistry.

## Numerical evidence

```console
uv run python scripts/run_flow_benchmarks.py --backend cpu
uv run python scripts/run_flow_benchmarks.py --backend metal
uv run python scripts/run_flow_benchmarks.py --backend cpu --fine
```

The analytic suite checks plane and square ducts, a two-layer Brinkman channel, shallow routing, and agreement in a common thin-gap regime. Resolved flow uses flexible GMRES on a fixed velocity-pressure operator; inexact momentum solves are preconditioners. Its report includes freshly computed momentum and block residuals and physical divergence. Fine binary32 grids may need an explicitly looser tolerance, as the Brinkman benchmark documents.

Use the resolved solver for wall profiles when the mesh resolves the gap: `Layout(resolved_flow=True)` selects it for a device with ports, and `Simulation.solve_resolved_flow` and `Simulation.solve_resolved_port_flow` call it directly on a grid. The report's `min_gap_voxels` identifies poorly resolved passages but does not certify accuracy. The [nutrient validation study](nutrient-validation.md) provides a separate, quantitative attached-population example with nutrient balance and grid, timestep, and flow-refresh sensitivity. It establishes numerical behavior under stated parameters, not biological calibration.

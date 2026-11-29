# Diffusible signals and cell-cell communication

This tutorial introduces extracellular grids, diffusion, cell-grid exchange, sender-receiver communication, and two-strain mutualism. Run the scenarios in `examples/tutorials/signaling.py` with a small time step such as `0.01`.

All scenarios use XY-only division jitter with three-dimensional mechanics. `single_gene` and `communication` have lateral Y walls only; `mutualism` has no mechanical walls. Signal-grid depth does not constrain cell Z or tilt. See [division jitter and out-of-plane motion](planarity.md).

For backend selection, PowerShell syntax, quoted JSON parameters, and paths with spaces, see [tutorial commands by backend and shell](commands.md#choose-a-shell). Multiline commands on this page use POSIX shell backslashes; the guide provides the PowerShell equivalents and [explicit CPU, Metal, and CUDA trap launches](commands.md#run-the-same-trap-on-cpu-metal-or-cuda).

Each founder states a centerline length of 3.5, and a founder longer than the division length drawn for it starts at that length. Its radius, position, cell type, and initial concentrations are as stated. See [founder initialization](biophysics-and-growth.md#length-and-volume).

## Grid geometry and units

A `Signal` is a dissolved chemical, named once. A `Lattice` gives the origin, shape, and spacing of the sites signals live on, and a device's `carrying(signal, ms.Medium(diffusion=...))` makes the medium carry a signal with a diffusion coefficient. Lattice levels are concentrations. A strain exchanges with the lattice through two kinds of rule:

- `expresses(species, rate)` gives one concentration-per-time derivative for an intracellular species; and
- `secretes(signal, rate)` and `consumes(signal, rate)` give an amount per unit time each cell releases into or takes up from the medium.

The engine samples and scatters with the same trilinear weights. It divides an amount by voxel volume while scattering, so a membrane exchange term can be written once and conserved with opposite signs inside and outside.

The tutorial lattices use Crank–Nicolson for transport and no-flux boundaries: a `Chamber`'s lattice faces are closed unless stated otherwise, and one helper selects the integrator and its tolerance.

```python
def _transport(environment: ms.Environment) -> ms.Environment:
    solver = ms.SignalSolveParameters()
    solver.absolute_tolerance = 1.0e-12
    return environment.integrating(ms.SignalIntegrationKind.CRANK_NICOLSON).solving(solver)
```

Cell reactions and cell-grid exchange remain one simultaneous coupled stage. Grid spacing is four and the single-gene production rate is one.

### Optional affine field reactions

The engine's signal grid may also hold a `SignalGridAffineReaction`. A strain's `degrades(signal, rate)` rule fills its loss rates where the strain's biomass is. Its `source_rates` and `loss_rates` arrays have exactly `grid.level_count` entries in the same signal-major layout as the levels. At every lattice site the native signal operator adds

```text
source_rate - loss_rate * concentration.
```

Both coefficient arrays must be finite and non-negative. A relaxation toward a non-negative target `C` at rate `k`, `k(C - c)`, is represented by source `k*C` and loss `k`. Coordinate masks are operations that fill these arrays; the solver reads the arrays and nothing else. The complete arrays are validated and checkpointed, so backend changes and resume cannot alter which sites react.

## 1. A signaling gene in a chamber

In the [desktop app](../../desktop/README.md), open **A signal every cell makes** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.01, then press **Start run** and **Play**.

There is one intracellular pool `x` and one extracellular signal `s`. With cell surface area `A` and voxel volume `Vg = 4^3 = 64`, define the amount flux

```text
J = 0.1 (s - x) A.
```

The coupled equations are

```text
dx/dt = 1 + J / Vg
grid source = -J.
```

The strain states the flux once and uses it on both sides of the membrane:

```python
uptake = 0.1 * (signal - inside) * ms.cell.surface_area
```

```python
cell = (
    _strain("cell", (2.5, 3.0))
    .grows(2.0)
    .expresses(inside, 1.0 + uptake / SITE_VOLUME)
    .consumes(signal, uptake)
)
```

When `x > s`, `J` is negative: the cell loses concentration and the grid gains the corresponding amount. The extracellular output is an amount rate, and the engine performs the grid-volume conversion exactly once.

Two inward-facing planes at `y = -16` and `y = 16` confine cells. The planes and the lattice are separate members of one `Chamber`; matching their extents is a model choice, not an implicit renderer behavior. The lattice's site centers reach one site past each wall, so that a cell pressed against a wall still lies between two rows of sites.

## 2. Sender-receiver communication

In the [desktop app](../../desktop/README.md), open **Senders and receivers** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.01, then press **Start run** and **Play**.

The founders are a `sender` (type 0) at `x = -10` and a `receiver` (type 1) at `x = 10`. The channels are:

|   Channel | Name            | Meaning                        |
| --------: | --------------- | ------------------------------ |
| species 0 | `signal inside` | intracellular signal pool `x0` |
| species 1 | `sender marker` | sender reporter (RFP)          |
| species 2 | `reporter`      | receiver reporter (GFP)        |
|  signal 0 | `signal`        | extracellular signal           |

Type 0 constitutively produces `x0` and species 1. Type 1 imports `x0` and produces species 2 through

```text
x0^2 / (5e-5 + x0^2).
```

```python
receiver = (
    _strain("receiver", (2.5, 3.0))
    .grows(2.0)
    .expresses(inside, uptake / SITE_VOLUME)
    .expresses(reporter, inside * inside / (5.0e-5 + inside * inside))
    .consumes(signal, uptake)
)
```

Color the cells by **Strain** to identify sender and receiver lineages and by **Species level** for a reporter's concentration, and show a slice of the signal for the shared field. A color range follows the values on show unless it is set to **Fixed**; fix it, or export numerical data, before comparing intensity across times or runs.

## 3. Two-strain mutualism

In the [desktop app](../../desktop/README.md), open **Two strains that feed each other** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.01, then press **Start run** and **Play**.

The `alpha maker` strain (type 0) produces alpha and requires beta; the `beta maker` strain (type 1) produces beta and requires alpha. Each chemical has an intracellular pool and an extracellular grid channel. Membrane coefficients and production rates are one in the tutorial.

Each strain's `grows` rule reads the partner’s product inside the cell:

```text
growth = 0.1 + 0.9 partner / (0.1 + partner).
```

```python
def growth(partner: ms.Species) -> ms.Expr:
    return 0.1 + 0.9 * partner / (0.1 + partner)
```

This is a saturating phenomenological mutualism rule, not a biomass or nutrient balance. Compare it against a control with constant growth rates before attributing increased intermixing to cooperation.

## Numerical checks

- Confirm all cells remain inside the closed grid bounds. An out-of-domain cell is a model error: the run stops with a message such as `signal sample is outside the z grid bound`. The strip scenarios have no wall in x or z, so a colony grown long enough leaves the lattice; `communication` at seed 42 and `dt = 0.01` completes 700 steps and stops before step 750, with more than 16,000 cells.
- For Forward Euler grids, obey the documented diffusion/advection/loss stability bound. These lessons select Crank–Nicolson transport, but coupled cell sources are still explicit and can require a smaller `dt`.
- Export `signals.zarr` and inspect named `(frame, channel, x, y, z)` axes. Never infer axis order from flattened storage.
- Check conservation for a model with production disabled: integrated grid amount plus intracellular amount should change only through declared boundaries and numerical tolerance.

## Experiments

- Set the mutualist `grows` rule to a constant one and compare mixing at the same total cell count.
- Give the chamber fixed reservoir faces with `y_flow_faces=True` and state the reservoir concentrations explicitly in each `Medium`'s `inlet` and `outlet`.
- Add advection to the chamber model with `y_flow_faces=True` and `flowing(speed)`. Interpret velocity in physical distance per simulation-time unit and check the upwind stability contribution.
- Change grid spacing without changing a membrane amount flux. Explain why the concentration change per voxel changes with voxel volume.

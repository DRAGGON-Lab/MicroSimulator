# Growth and mechanics

Before a model has flow or chemistry, it has cells that grow, divide, and push on each other. This guide covers the geometry of a cell, the rules that decide when it divides, strains that compete for space, and the walls that confine a colony. Its scenarios are in [`examples/tutorials/biophysics.py`](../../examples/tutorials/biophysics.py), and each one is in the desktop app's library.

| Scenario | In the app | Seed | Time step |
| --- | --- | ---: | ---: |
| `basics` | One strain growing | 42 | 0.05 |
| `two_types` | Two types side by side | 42 | 0.02 |
| `short_cells` | Short, round cells | 42 | 0.01 |
| `competition` | Three types competing | 7 | 0.01 |
| `box` | A colony in an open box | 42 | 0.01 |

From the command line, pass the scenario as a parameter: `--parameter scenario='"basics"'`.

## A cell

A cell is a rod with rounded ends, a capsule. Its `length` is the length of its straight centerline, so the cell measures `length + 2 * radius` from end to end. A strain's `with_radius` sets the radius, and `grows(rate)` gives the rate of elongation per unit time as a fraction of length. Left alone, a cell's length grows exponentially.

A `Founder` is a cell the model starts with. Its `position` is the capsule's center and defaults to the origin, its `direction` defaults to the x axis, and it takes its strain's radius unless it states one.

```python
strain = (
    ms.Strain("cell")
    .with_radius(0.5)
    .grows(1.0)
    .divides_at(ms.uniform(3.5, 4.0))
)
builder.inoculate(strain, [ms.Founder(length=3.5)])
```

Every cell has a stable ID that it keeps for life. Division replaces the parent with two daughters that carry new IDs and record the parent's, which is the lineage that analysis later follows.

## How much cell there is

A cell has a geometric centerline length $\ell$ and a radius $r$. The usual division rules test $\ell$. The capsule occupies a volume of $\pi r^2\ell + \tfrac{4}{3}\pi r^3$.

Compression $c$ shortens the visible cell. Its centerline would have length $R=\ell+c$ at rest. The engine uses this rest length to measure biomass,

$$
B = \pi r^2 (R + 2r).
$$

In an expression, `ms.cell.length` reads $\ell$ and `ms.cell.volume` reads $B$. For example, a cell that recoils after a load is removed can lengthen without gaining biomass. That recoil alone leaves concentrations unchanged and costs no nutrient under `growth_yield`. [Growth and chemistry](../engine/growth.md#biomass) explains how growth, division and uptake use the same measure.

## When a cell divides

A strain has one division rule, chosen from three.

`divides_at(length)` divides a cell when it grows past a length drawn for it. Each cell's division length is drawn exactly once from the strain's distribution, a founder's when the model is built and a daughter's when it is born. The draw is a function of the model's seed and the cell's ID, so it does not depend on the order in which cells are visited. The model stores it as a cell property named `division length`.

`divides_after_adding(length)` draws the amount a cell grows by after its birth instead, which is the adder model of size control. The conjugation example uses `ms.normal(1.9, 0.45).at_least(0.1)`, where a draw below the bound takes the bound.

`divides_when(condition)` divides on any condition and draws nothing. A size rule based on biomass is written this way, as `divides_when(ms.cell.volume > threshold)`.

One detail of `divides_at` affects founders. A founder that states a length greater than the division length drawn for it starts at the drawn length, so that it does not divide before it has grown. The test is the strict comparison `length > division length`, and a founder at its drawn length therefore divides only after growing. A founder that already satisfies a `divides_when` condition divides on the first step.

### Choosing how daughters turn

A row of rods lying exactly along one axis pushes only along that axis, so it would stay a straight line however long it grew. Real colonies never do this, and the straight line is fragile even in the simulation: start the founders at any heading that is not a coordinate axis and rounding error alone bends the row within a few generations. Every model therefore turns each daughter slightly at division. Unless you state another rule, the turn is `ms.surface_colony_turn()`, which is `ms.planar_turn(ms.uniform(-0.001, 0.001), (0, 0, 1))`. Each daughter draws its own angle in radians about the vertical axis from the run seed and its own ID.

The size of the turn is a numerical convention. In the Conjugation tutorial a bound a thousand times smaller spreads the colony about as far, because contact forces amplify whatever asymmetry they are given. [Measurements of sister angles](../development/division-orientation.md) show that no bound in this family reproduces the angles seen between sisters in experiments, so treat the default as a way to break a symmetry and not as a model of how cells turn.

Turning about the vertical keeps a flat colony flat. That suits a colony on a surface, and it is also an assumption: nothing in the default lets a daughter leave the plane of its parent. Where cells should pile up or fill a volume, state an isotropic turn for the whole model.

```python
rod = ms.Strain("rod").grows(1.0).divides_at(3.5)
pile = (
    ms.Model.builder("pile")
    .seed(42)
    .division_orientation(ms.isotropic_turn(ms.uniform(-0.001, 0.001)))
    .inoculate(rod, [ms.Founder(length=2.0)])
    .build()
)
```

A strain can state its own rule with `.division_orientation(...)`, which replaces the model's for that strain. `ms.exact_orientation()` keeps each daughter on its parent's axis and is meant for controlled comparisons with founders along x or y. In the desktop editor, choose **Daughter orientation** under **Mechanics** for the model or under **Division** for a strain. Changing the device leaves the rule alone. See [Daughter orientation](../engine/mechanics.md#daughter-orientation) for the geometry.

## Strains that compete

A cell's type is its strain. `two_types` inoculates two strains that differ only in name, ten micrometers apart. Coloring the cells by **Strain** in the app shows the two lineages meeting and the boundary that forms between them, which isolates the effect of where a lineage started from any difference in rates.

`competition` gives three strains different shapes and speeds:

| Strain | Division length | Growth rate |
| ---: | ---: | ---: |
| 0 | 1.0–1.5 | 2.0 |
| 1 | 2.0–2.5 | 1.1 |
| 2 | 3.5–4.0 | 0.8 |

Short cells grow fast and long cells slowly, and every cell grows at its strain's rate wherever it lies. Growth rate alone does not decide which strain wins. Shape, orientation, the pattern of contacts, and position all affect which lineages reach the edge of the colony, where there is room to expand. Compare abundances at a fixed cell count, since a wall-clock comparison would favor whichever run happened to advance further.

`short_cells` draws division lengths between 1.0 and 1.5 to produce nearly round rods. They are still capsules. The engine has no separate spherical cell.

## Walls and load

Cells and walls push on each other through contact forces that can only repel. Each step solves growth and contact together: every cell tries to elongate, and the solver finds the forces that keep cells from overlapping each other and the walls while they do. No contact table has to be sized in advance, because contacts are found again from the geometry at each step.

Omitting the device gives the colony a substrate at $z = 0$. A horizontal rod of radius 0.5 placed at the origin starts with its center at $z = 0.5$. Cells can grow upward over one another. To let them move freely on either side of zero, use `.inside(ms.Chamber())`.

The `box` scenario confines a colony with five planes, a floor and four sides, in a `Chamber`. Each plane has a point and an inward normal, and cells are permitted on the inward side. The founder starts at $z = 0.5$, so its capsule of radius 0.5 rests on the floor.

The box has no lid, so the colony always has somewhere to go, and growth can ignore load. A closed space is different. Cells that keep elongating at full rate with nowhere to go build up unbounded force, so a model with a closed space states how growth responds to load:

```python
builder.mechanics(ms.Mechanics(load=ms.linear_load(stall_load)))
```

`linear_load` reduces a cell's elongation linearly with the axial force on it, to zero at the stall load. The trap in [Devices and flow](devices-and-flow.md) depends on this. It is the reason the cells at the back of a full trap stop growing while those at the mouth continue.

## Three dimensions, always

Cell mechanics is three-dimensional in every model. A colony that starts flat under the default turn often stays flat, because nothing pushes it out of its plane, but neither the starting positions nor the turn is a constraint. A shallow flow solve or a signal lattice one site deep does not constrain the cells either.

Thin devices hold a monolayer physically. The trap's floor and roof are one and a half cell diameters apart, which leaves no room for a second layer, but a cell between them can still sit slightly high or low and tilt a little. If a study requires every center on one plane and every axis within it, the engine does not provide that, and the [mechanics chapter](../engine/mechanics.md#mechanics-is-always-three-dimensional) lists the ways a flat colony can leave its plane.

## Experiments

- Change the three growth rates in the competition scenario while keeping the division lengths, and compare lineage abundance at a fixed cell count.
- Make growth depend on position, for example `grows(ms.select(ms.cell.y > 0.0, 2.0, 0.5))`, and measure the radial growth profile with the [analysis recipes](analysis.md).
- Add a ceiling plane to close the box, give the model a `linear_load`, and find the stall load at which the colony stops filling the box.
- Run the same seed on CPU and Metal and compare the checkpoints. The cell counts and lineages should match, and positions should agree within the [numerical tolerances](../engine/numerics.md).

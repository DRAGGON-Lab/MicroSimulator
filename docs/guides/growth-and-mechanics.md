# Growth and mechanics

Before a model has flow or chemistry, it has cells that grow, divide, and push on each other. This guide covers the geometry of a cell, the rules that decide when it divides, strains that compete for space, and the walls that confine a colony. Its scenarios are in [`examples/tutorials/biophysics.py`](../../examples/tutorials/biophysics.py), and each one is in the desktop app's library.

| Scenario | In the app | Seed | Time step |
| --- | --- | ---: | ---: |
| `basics` | One strain growing | 42 | 0.05 |
| `two_types` | Two types side by side | 42 | 0.02 |
| `short_cells` | Short, round cells | 42 | 0.01 |
| `cocci` | Cocci in chains and clusters | 42 | 0.02 |
| `competition` | Three types competing | 7 | 0.01 |
| `box` | A colony in an open box | 42 | 0.01 |

From the command line, pass the scenario as a parameter: `--parameter scenario='"basics"'`.

## A cell

A cell is a rod with rounded ends, a capsule. Its `length` is the length of its straight centerline, so the cell measures `length + 2 * radius` from end to end. A strain's `with_radius` sets the radius, which defaults to 0.5, and `grows(rate)` gives the rate per unit time at which the cell's biomass grows as a fraction of itself. Left alone, a cell of any shape doubles its biomass in $\ln 2$ divided by that rate. It does so by getting longer, and its radius stays the same.

A `Founder` is a cell the model starts with. Its `position` is the capsule's center and defaults to the origin, its `direction` defaults to the x axis, its `length` defaults to 3.5, and it takes its strain's radius unless it states one.

```python
strain = (
    ms.Strain("cell")
    .grows(1.0)
    .divides_at(ms.uniform(3.5, 4.0))
)
builder.inoculate(strain, [ms.Founder()])
```

Every cell has a stable ID that it keeps for life. Division replaces the parent with two daughters that carry new IDs and record the parent's, which is the lineage that analysis later follows.

## How much cell there is

Three quantities could be called a cell's size, and the model keeps them apart. Length is what division rules usually test. The geometric volume of the capsule is $\pi r^2 \ell + \tfrac{4}{3}\pi r^3$ for centerline length $\ell$ and radius $r$. The quantity the engine conserves is the biomass

$$
B = \pi r^2 (\ell + 2r),
$$

which is the volume of a cylinder as long as the whole cell. Biomass is what dilutes a concentration as the cell grows, what division splits between the daughters, and what nutrient uptake pays for. In an expression, `ms.cell.volume` is this biomass. [Growth and chemistry](../engine/growth.md) explains why one convention serves all three purposes.

## When a cell divides

A strain has one division rule, chosen from three.

`divides_at(length)` divides a cell when it grows past a length drawn for it. Each cell's division length is drawn exactly once from the strain's distribution, a founder's when the model is built and a daughter's when it is born. The draw is a function of the model's seed and the cell's ID, so it does not depend on the order in which cells are visited. The model stores it as a cell property named `division length`.

`divides_after_adding(length)` draws the amount a cell grows by after its birth instead, which is the adder model of size control. The conjugation example uses `ms.normal(1.9, 0.45).at_least(0.1)`, where a draw below the bound takes the bound.

`divides_when(condition)` divides on any condition and draws nothing. A size rule based on biomass is written this way, as `divides_when(ms.cell.volume > threshold)`.

One detail of `divides_at` affects founders. A founder that states a length greater than the division length drawn for it starts at the drawn length, so that it does not divide before it has grown. The test is the strict comparison `length > division length`, and a founder at its drawn length therefore divides only after growing. A founder that already satisfies a `divides_when` condition divides on the first step.

The second argument of each rule is the jitter, a small random turn applied to each daughter's axis so that a colony does not grow as a perfectly straight line. `ms.Jitter.XY`, the default, turns the axis within the plane, `ms.Jitter.XYZ` in all three directions, and `ms.Jitter.NONE` not at all.

## Strains that compete

A cell's type is its strain. `two_types` inoculates two strains that differ only in name, ten micrometers apart. Coloring the cells by **Strain** in the app shows the two lineages meeting and the boundary that forms between them, which isolates the effect of where a lineage started from any difference in rates.

`competition` gives three strains different shapes and speeds:

| Strain | Division length | Growth rate |
| ---: | ---: | ---: |
| 0 | 1.0–1.5 | 2.0 |
| 1 | 2.0–2.5 | 1.1 |
| 2 | 3.5–4.0 | 0.8 |

Short cells grow fast and long cells slowly, and every cell grows at its strain's rate wherever it lies. Growth rate alone does not decide which strain wins. Shape, orientation, the pattern of contacts, and position all affect which lineages reach the edge of the colony, where there is room to expand. Compare abundances at a fixed cell count, since a wall-clock comparison would favor whichever run happened to advance further.

`short_cells` draws division lengths between 1.0 and 1.5 to produce nearly round rods.

## Round cells

A coccus is a capsule that starts with no cylinder. A founder with `length=0.0` is a sphere, and as it grows its two caps move apart. By the time its centerline is as long as the cell is wide it holds twice the biomass, and dividing there gives two spheres again. With the default radius of 0.5 that length is 1.0, the shortest at which a cell of that radius can divide.

What distinguishes one coccus from another is where the next division plane falls. `reorienting` states it:

```python
chains = ms.Strain("chains").grows(1.0).divides_at(ms.uniform(1.0, 1.1), ms.Jitter.XYZ)
clusters = (
    ms.Strain("clusters")
    .grows(1.0)
    .divides_at(ms.uniform(1.0, 1.1), ms.Jitter.XYZ)
    .reorienting(ms.DivisionAxis.ANY)
)
```

`DivisionAxis.SAME`, which every strain has unless it says otherwise, keeps the parent's axis, so the daughters of a streptococcus line up in a row. `ACROSS` turns the axis by a right angle to a random side, and `ANY` draws it from every direction, which heaps the cells up as staphylococci do. The `cocci` scenario grows a chain and a cluster beside each other. Nothing holds the daughters together except their neighbors, so a growing chain buckles and breaks up, unless the cells stick.

## Cells that stick

Cells of a biofilm hold on to each other. `sticks_to` names a strain whose cells a cell holds on to when it touches them, and the pull in piconewtons that it takes to part two of them. The pull fades to nothing where their surfaces are 0.1 µm apart:

```python
cell = ms.Strain("cell").grows(growth).divides_at(ms.uniform(3.2, 3.8)).anchoring()
cell = cell.sticks_to(cell, 100.0)
```

Here the strain holds on to its own kind. For two strains, either one states the force for both. [`sticky_mat.py`](../../examples/tutorials/sticky_mat.py) puts sixteen such cells on the floor of a channel where a stream flows by. They are fixed and they grow, and since the strain is `anchoring`, every division leaves one daughter in place and lets the other go.

```console
uv run microsimulator run \
  --model examples/tutorials/sticky_mat.py \
  --backend cpu \
  --parameter force=20 \
  --seed 42 \
  --steps 420 \
  --dt 0.5 \
  --output results/sticky-mat.json
```

With `force=0` nothing keeps a free cell, and the stream carries each one off soon after its birth. From 150 to 210 minutes, and over ten seeds, the channel holds 24 cells on average, the sixteen that are fixed and those on their way out. At 20 pN it holds 35 and at 100 pN, which is what the model takes unless told otherwise, 77. The cells then bridge the gaps between the fixed ones, and what leaves is a clump rather than a cell. One run differs a good deal from the next, between 39 and 139 cells at 100 pN, because a clump that tears off takes a large part of the mat with it.

The medium is a thousand times as viscous as water, as a stand-in for the polymers that cells which stick live in. Give a model with sticky cells such a fluid. The drag of water barely resists cells that slide over one another in a clump, and the solver fails on clumps of more than about a hundred cells there. The [mechanics chapter](../engine/mechanics.md#cells-that-hold-on-to-each-other) gives the limits of the force. The stream is solved once, for the empty channel, so a mat feels it and does not slow it.

## Cells that grow in chains

Many rods do not part when they divide. *Bacillus subtilis*, for one, grows into filaments in which a cell stays attached to the one it divided from. `chains` states the pull in piconewtons that parts two such cells:

```python
cell = ms.Strain("cell").grows(growth).divides_at(ms.uniform(3.2, 3.8)).chains(500.0)
```

[`filament.py`](../../examples/tutorials/filament.py) grows one such cell in a plane, in a medium a thousand times as viscous as water:

```console
uv run microsimulator run \
  --model examples/tutorials/filament.py \
  --backend cpu \
  --seed 42 \
  --steps 600 \
  --dt 0.5 \
  --output results/filament.json
```

After 300 minutes there are 1,024 cells in one filament almost 3 mm long, folded into a patch 168 µm across. A filament grows along its whole length, so the longer it is, the faster its ends have to move, and the drag on them presses it together. It is straight for the first two hours, then it buckles, and the loops it makes run into each other and lie side by side. With `--parameter strength=0` the daughters part, and the same number of cells makes a patch 66 µm across.

The joints of this filament carry up to about 50 pN, so a much weaker one breaks: at `strength=50` the same run ends with 12 filaments. `model.joints()` lists the joints that hold, each with its two cells and what it carried over the last step, so the cells of a filament can be followed from one end to the other.

A chain bends freely at its joints until the caps of two cells press on each other. Its cells keep their parent's axis at division and do not tumble. They can be `anchoring`, which leaves a chain tied to the place its first cell was fixed, and they can swim, stick to each other and stick to walls.

## Cells in a matrix

Most bacteria live in biofilms, where the cells sit in a matrix of polymers that they shed. `sheds` describes the matrix as round particles that are cells of another strain. A particle starts where it touches the cell that shed it, takes up space, and moves as the colony pushes it. Beside a wall there is less room, and the deeper a particle would overlap the wall the less likely it is to start there. The second strain says what the matrix is like: here its particles hold on to each other, and oxygen diffuses half as fast inside them as in the medium.

```python
matrix = ms.Strain("matrix").with_radius(0.5).slows_diffusion(0.5)
matrix = matrix.sticks_to(matrix, 20.0)
cell = cell.sheds(matrix, 0.5 * growth).sticks_to(matrix, 20.0).slows_diffusion(0.3)
```

The rate is the biomass of matrix that a cell sheds per unit time, as a fraction of its own. Shedding takes nothing from the cell, so a model in which matrix is costly lowers the cell's growth to match. A strain of matrix can have rules of its own, such as a `dies_when` that breaks it down.

[`biofilm.py`](../../examples/tutorials/biofilm.py) is a slice through a film that grows from a floor on oxygen from the medium above:

```console
uv run microsimulator run \
  --model examples/tutorials/biofilm.py \
  --backend cpu \
  --seed 42 \
  --dt 0.5 \
  --steps 800 \
  --output results/biofilm.json
```

After 400 minutes the film holds 515 cells and 846 particles of matrix, and 95% of them lie within 43 µm of the floor. Without matrix, at `matrix=0`, there are 447 cells and the film reaches 27 µm. The matrix lifts the cells towards the oxygen, and they grow faster for it. It also slows the oxygen on its way down, which falls to 0.26 of its concentration in the medium at the floor. If cells and matrix left diffusion as it is, that would be 0.34.

Each particle is a cell to the engine, so matrix costs what cells do. Larger particles make the same matrix of fewer.

## Walls and load

Cells and walls push on each other through contact forces that only repel, unless the cells stick. Each step solves growth and contact together: every cell tries to elongate, and the solver finds the forces that keep cells from overlapping each other and the walls while they do. No contact table has to be sized in advance, because contacts are found again from the geometry at each step.

Omitting the device gives the colony a substrate at $z = 0$. A horizontal rod of radius 0.5 placed at the origin starts with its center at $z = 0.5$. Cells can grow upward over one another. To let them move freely on either side of zero, use `.inside(ms.Chamber())`.

The `box` scenario confines a colony with five planes, a floor and four sides, in a `Chamber`. Each plane has a point and an inward normal, and cells are permitted on the inward side. The founder starts at $z = 0.5$, so its capsule of radius 0.5 rests on the floor.

The box has no lid, so the colony always has somewhere to go, and growth can ignore load. A closed space is different. Cells that keep elongating at full rate with nowhere to go build up unbounded force, so a model with a closed space states how growth responds to load:

```python
builder.mechanics(ms.Mechanics(load=ms.linear_load(stall_load)))
```

`linear_load` reduces a cell's elongation linearly with the axial force on it, to zero at the stall load. The trap in [Devices and flow](devices-and-flow.md) depends on this. It is the reason the cells at the back of a full trap stop growing while those at the mouth continue.

## Three dimensions, always

Cell mechanics is three-dimensional in every model. A colony that starts flat with `Jitter.XY` often stays flat, because nothing pushes it out of its plane, but neither the starting positions nor the jitter is a constraint. A shallow flow solve or a signal lattice one site deep does not constrain the cells either.

Thin devices hold a monolayer physically. The trap's floor and roof are one and a half cell diameters apart, which leaves no room for a second layer, but a cell between them can still sit slightly high or low and tilt a little. If a study requires every center on one plane and every axis within it, the engine does not provide that, and the [mechanics chapter](../engine/mechanics.md#mechanics-is-always-three-dimensional) lists the ways a flat colony can leave its plane.

## Experiments

- Change the three growth rates in the competition scenario while keeping the division lengths, and compare lineage abundance at a fixed cell count.
- Make growth depend on position, for example `grows(ms.select(ms.cell.y > 0.0, 2.0, 0.5))`, and measure the radial growth profile with the [analysis recipes](analysis.md).
- Add a ceiling plane to close the box, give the model a `linear_load`, and find the stall load at which the colony stops filling the box.
- Run the same seed on CPU and Metal and compare the checkpoints. The cell counts and lineages should match, and positions should agree within the [numerical tolerances](../engine/numerics.md).

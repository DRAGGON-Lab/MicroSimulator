# ADR 0041: cells exchange signals over a fixed physical size

- Status: accepted
- Date: 2026-12-20

## Context

[ADR 0006](0006-grid-signaling.md) has a cell exchange signals with the eight sites around its center, by trilinear weights. Those sites span one voxel, so the region a cell feeds on shrinks with the spacing. In the limit the cell is a point, and the concentration at a point sink in three dimensions falls without bound. Refining the grid therefore does not bring a model closer to an answer: the cell empties its eight sites and its uptake falls toward zero.

A cell in a still box shows it. The cell takes $20c/(1 + c)$ per unit time from a medium at concentration 1 with diffusivity 1, and the table gives what it has taken after half a unit of time.

| Spacing | Eight nearest sites | Fixed size |
| --- | --- | --- |
| 1 | 4.433 | 4.578 |
| 0.5 | 2.785 | 4.506 |
| 0.25 | The step fails: a site is overdrawn | 4.485 |
| 0.125 | The step fails: a site is overdrawn | 4.479 |

Spreading an uptake by weight alone has a second fault. A cell whose weights cover a full site and an empty one takes from both, which drives the empty one negative.

## Decision

**A cell reads and writes signals through a tent of fixed physical size.** It is the kernel that already spreads a cell's drag and biomass ([ADR 0022](0022-brinkman-flow.md)). Its radius is 2.5 cell radii, and follows from the cell, so a model states nothing new. The factor is the one at which the mean of the concentration a cell draws down over its own tent equals the fall at the surface of a rod four times as long as it is wide, which takes up the same amount from a still medium. Over rods from two to five times as long as they are wide the matching factor runs from 1.8 to 2.9.

**A tent is never narrower than the spacing.** Along an axis where the spacing exceeds the tent's radius, the spacing is the radius. The weights are then those of a quadratic B-spline, which vary smoothly with the cell's position and read a uniform gradient exactly. Once the spacing is below the cell's tent, the grid no longer enters the kernel.

**A cell takes in proportion to what is there.** A release is spread by the weights. An uptake is spread by the weights times the levels, normalized, so the sites in a cell's reach lose a common fraction of what they hold and an empty site loses nothing. The total is the cell's amount in both cases.

**One set of kernels weighs cells on each backend.** Deposition and signal exchange use the same weights and the same lists of the cells that reach each site.

## Consequences

- Uptake converges as the grid is refined. A test on every backend requires the change between spacings to shrink.
- Results on a given grid differ from those of the trilinear rule. The difference is small where a cell barely disturbs the medium and large where it depletes it.
- A cell reaches more sites: up to 64 where the spacing is coarser than its tent, and about $(5r/h)^3$ for cell radius $r$ and finer spacing $h$. Memory and the cost of the exchange grow accordingly.
- A cell reaches all the fluid in its tent, also behind a wall that is thinner than the tent. The model that [the formalization](../well-posedness.md) proves well-posed does the same. Keeping to the fluid that is joined to the cell within its tent would separate two pockets, but the weights would then jump as the cell passes the end of the wall between them. A wall that is to separate the cells beside it from the medium behind it has to be thicker than their tents reach. A rule that does both exists: the weight of a place could be the least value of the tent along the best way to it through the fluid, which comes up from zero as the end of a wall comes into reach. It costs a search for every cell and step.
- `sample_signals` reads the field at a point and still interpolates between the eight sites around it.
- The exchange is explicit in time, so an uptake larger than what the cell's surroundings hold is still refused, and needs a shorter step.

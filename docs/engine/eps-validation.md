# Inspecting extracellular matrix in a flowing trap

The [combined trap](../../examples/microfluidic_trap_eps_fragments.py) puts two growing producers at different heights beside a channel. Nutrient is signal 0 and EPS is signal 1. Only dissolved EPS changes viscosity. A coating changes adhesion and can supply the wall film directly or shed discrete fragments. A sphere that binds to a wall keeps its identity.

## Inspect the five states

Start the [desktop app](../desktop-app.md) from the repository root with `MICROSIMULATOR_EXPERIMENTAL_EPS=1 pnpm desktop:dev`. Open a model, select Python in the code editor and replace the source with the [example](../../examples/microfluidic_trap_eps_fragments.py). Use CPU, seed 0, time step 0.01 min and **Stop after steps** 25. Open **Display → Extracellular matrix**. The example uses illustrative parameters, including the original linear viscosity law. The [xanthan presets](eps-viscosity.md) use different units for concentration.

![Top view of two coated rods, liquid EPS, floor film and free and attached fragments](../assets/eps-trap.png)

The desktop WebGL viewer at 0.25 min, zoomed into the trap with device geometry hidden and the dissolved field sampled at z = 0.5 µm. The signal grid includes a halo, so this is slice index 1. Some spheres overlap the rods in projection.

| State | Display | Amount at step 25 |
| --- | --- | ---: |
| Cell coating | Teal shell at the calculated thickness | 0.222239 |
| Dissolved EPS | Existing signal slice, with the usual axis and color range controls | 0.102344 |
| Wall film | Amber patches on the fluid side of the wall | 0.000983 |
| Free fragments | 12 purple spheres | 0.636895 |
| Wall-bound fragments | 6 pink spheres | 0.307813 |
| **Total** | Entire domain in model amount units | **1.270275** |

Toggle the rows independently. The dissolved control uses the same slice as **Signal**. Turn it off to see the film alone. Rotate below the trap to inspect the ceiling. Film color scales with the square root of areal density relative to the current frame's peak. Faces below 0.1% of that peak are hidden to suppress faint diffusion tails. Use the [frame data](../reference/frames.md) for comparisons between times. The totals include hidden faces, all z planes and both sides of the chamber. Changing visibility leaves the simulation unchanged.

## Reproduce the numerical checks

Run these from the repository root with the CPU Python package built from this branch.

```sh
python scripts/check_eps_trap.py
python scripts/check_eps_trails.py
python scripts/check_eps_fragments.py
python -m pytest python/tests/test_eps.py
```

The [trap diagnostic](../../scripts/check_eps_trap.py) compares the sum of the five displayed amounts against the runtime total in 15 runs. It uses seeds 0–4, vertical spacing 1 µm and a flow solve every 0.05 min. Floor area counts lower z faces with at least 0.00001 amount units per µm². This fixed analysis cutoff is illustrative and independent of the display filter. Ranges below are minima and maxima over seeds.

| Horizontal spacing (µm) | Step (min) | Total at 0.25 min | Free count | Attached count | Floor area (µm²) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.01 | 1.270253–1.270279 | 8–12 | 6–10 | 13–16 |
| 1 | 0.005 | 1.268331–1.268350 | 11–14 | 6–9 | 10–16 |
| 0.5 | 0.01 | 1.270231–1.270257 | 8–12 | 6–10 | 10.25–12 |

All frame sums agreed within relative tolerance 1e-12. Halving the step changed the number of shed fragments from 18 to 20. Refining the horizontal grid reduced the measured floor area. Neither observable has demonstrated convergence. The trap has flow, growth, production and decay, so its changing total cannot establish conservation.

The [closed pulse](eps-transfer.md#closed-pulse-with-both-free-and-attached-material) independently integrates the liquid grid. With seed 42 and no decay, maximum drift after production stopped was 2.89 ppm at step 0.01 and below 8 ppm across the three tested steps. Earlier diagnostics rebuilt a Model and thus used the default seed 0 (2.65 ppm at step 0.01). The scripts now carry the Run seed through parameter changes. A timer controls the dose even when collisions slow the producer.

The [CPU tests](../../python/tests/test_eps.py) check live, saved, restored and replayed EPS data, session reset, failed-step rollback, older fragment checkpoints without IDs and ordinary scenes without EPS. Standard validation remains strict. Viewing a recording requires no permission to execute an experimental model.

## What the experimental comparisons establish

The geometry and kinetic rates are illustrative unless identified as fitted. The seed ranges above describe simulation variability. They provide no experimental error bars.

| Published observation | Corresponding check | Remaining discrepancy or missing measurement |
| --- | --- | --- |
| [Ma et al., Fig. 1](https://doi.org/10.1371/journal.ppat.1000354) observed cell-associated Psl with a helical pattern. | With release disabled, 0.1 units stay on the producer after 0.1 min. Its neighbour and liquid receive zero. The shell volume recovers the amount at the stated density. | Localization is imposed by construction. The uniform shell cannot reproduce the helix. |
| [Ducret et al., Fig. 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC3382550/) measured patchy gliding slime up to about 5 nm thick. | In the [trail controls](eps-transfer.md#trail-controls), direct deposition gives peaks of 2.750, 1.384 and 0.694 nm at speeds 1, 2 and 4 µm/min. The stationary control deposits material too. | The heights overlap the observed scale under an assumed hydrated density. The effective width at speed 2 is 0.647 cell diameters, falling to 0.626 on a finer grid. This moment-based width has no matched optical measurement here. |
| [Zhao et al., Fig. 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4109411/) compared visits and Psl deposition. | A passing source leaves 0.00777 units on the floor by direct transfer. Moving it 0.5 µm farther from the floor eliminates this route. Liquid adsorption still deposits material. | These runs test persistence along one path. Repeat visits and preferential residence on previously visited patches remain unmeasured. |
| [Cooley et al.](https://pubmed.ncbi.nlm.nih.gov/23894249/) measured polymer-dependent attachment range and symmetry. | In the reach test, enabling thickness permits wall and pair links across a 0.08 µm core gap. At 0.2 µm neither binds. Flow tests also check rupture. | The gap test uses synthetic rates. No glass force–distance curve or polymer-specific orientation distribution has been fitted. |
| [Multicellular aggregates, Fig. 7](https://www.nature.com/articles/s41522-023-00412-5) retained their size distribution after dilution. | Pair tests distinguish cells with matching coating from uncoated partners. The viewer keeps biological cells separate from shed polymer. | A fragment count cannot measure bacterial cluster size. Comparing connected cell clusters before and after dilution remains open. |
| [Bar-Zeev et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC3384133/) observed deposition of aquatic microgels. | The [flow control](eps-transfer.md#moving-and-dissolving-fragments) separates a retained sphere from one transported downstream. The table above measures molecular film area separately. | The spheres do not merge or spread. Film area excludes the projected area of wall-bound spheres. Neither quantity alone estimates measured microgel coverage. |
| [Japper-Jaafar et al., Table 1](https://doi.org/10.1016/j.jnnfm.2010.07.001) and [Mrokowska and Krztoń-Maziopa, Table T1](https://doi.org/10.1038/s41598-019-44233-z) report xanthan rheology. | The [calibration](eps-viscosity.md) assumes a chain molar mass of 10⁶ g/mol. The dilute and second-study exponential fits have maximum discrepancies of 21.71% and 21.20%. The full-range spline interpolates its input plateaus. Doubling uniform viscosity doubles pressure and drag at fixed speed and halves flux at fixed pressure within 0.2%. | Those data were used for fitting. Independent flow measurements, material-specific chain mass and shear dependence are still needed. |

The numerical checks support the transfer accounting and the direction of several effects. Predicting experimental trail widths, patch coverage or aggregate size will require matched materials, imaging definitions and resolution studies.

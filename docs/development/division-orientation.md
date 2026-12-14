# Daughter orientation and colony geometry

A model that states no division rule turns each daughter about the vertical by at most 0.001 rad. This default breaks a perfectly straight chain in both tutorials. It also leaves the first two cells almost end to end. The measured sister angles at the first three-minute image are substantially narrower than the experimental distribution examined here. These results support the default as a numerical convention that breaks a symmetry. They do not establish a biological distribution of turns.

## Reproduce the measurements

From the repository root, run the CPU benchmark and the event tests.

```sh
uv run python scripts/validate_division_orientation.py
uv run pytest python/tests/test_division_orientation.py
```

The [script](../../scripts/validate_division_orientation.py) writes three CSV files under `build/division`. The tutorial sweep is in `sweep.csv`. The independent geometry benchmark produces one row per division in `events.csv` and one row per simulated colony in `colonies.csv`. Each row includes the seed, step size in minutes and maximum absolute turn in radians. The comparison below uses the CPU backend. Exact trajectories can differ across hardware.

## What is drawn and what is observed

For each division, the [engine](../engine/mechanics.md#daughter-orientation) records the parent axis and both daughter axes at placement and again at the end of the step. The benchmark matches the daughters by cell ID at subsequent image times. In the horizontal plane it represents rod angles modulo $\pi$, so reversing a rod's endpoint labels does not introduce a half-turn. It records the signed opening between sisters and the midpoint of their shorter angular arc relative to the parent. For small daughter deviations $x$ and $y$ these are $y-x$ and $(x+y)/2$.

For independent uniform deviations in $[-a,a]$, the opening has a triangular density on $[-2a,2a]$, standard deviation $a\sqrt{2/3}$ and probability $1/4$ of having magnitude greater than $a$. The common rotation has standard deviation $a/\sqrt{6}$. The [placement tests](../../python/tests/test_division_orientation.py) check these predictions over 2,048 divisions before contact. Other tests cover changing the normal and parent together, isotropic azimuth, unchanged tilt under a planar turn, clearance, checkpoint continuation and identical trajectories over equivalent planes.

The choice $a=0.001$ rad has a numerical precedent of comparable scale in the [CellsMD3D input](https://github.com/elifesciences-publications/CellsMD3D/blob/2a3d0827957fb9dfd57b5ed3663a2eeb73f85e6f/run_sim/in1.txt#L6) and [division code](https://github.com/elifesciences-publications/CellsMD3D/blob/2a3d0827957fb9dfd57b5ed3663a2eeb73f85e6f/grow.cpp#L75-L141). Their perturbations share a magnitude and use separate transverse directions. MicroSimulator draws two independent signed planar angles. The two constructions give different sister statistics.

## Why a turn is the default

Exact inheritance looks like the neutral choice, and it is not one. A chain of rods along a single axis is an equilibrium of the contact forces, and an unstable one. Whether a simulated chain keeps it depends on whether its transverse coordinates are exactly zero in binary32, which is a property of the founders' heading and not of the model.

The Conjugation tutorial shows this at 213 steps of 0.02 minutes with seed 0 on the CPU backend, when it holds 35 cells. The sideways span is the range of cell centers measured across the founders' common axis.

| Rule | Founders' heading (rad) | Sideways span (µm) | Height span (µm) |
| --- | ---: | ---: | ---: |
| Exact | 0 | 0 | 0 |
| Exact | 0.3 | 4.09 | 0 |
| Default, planar ±0.001 rad | 0 | 5.26 | 0 |
| Default, planar ±0.001 rad | 0.3 | 5.26 | 0 |
| Planar ±0.000001 rad | 0 | 4.78 | 0 |
| Isotropic ±0.001 rad | 0 | 4.63 | 0.69 |

Under exact inheritance the same colony is a straight line at one heading and a spread colony at another, and at the second heading the perturbation that seeds the spread is rounding error, which no seed controls. Under the default the span is the same at both headings and the draws come from the run seed. A bound a thousand times smaller changes the span by a tenth, so the magnitude carries little information and 0.001 rad is kept as a convention.

The isotropic row shows what the planar rule assumes. A turn with any component out of the plane lifts cells off the substrate within a few generations. Turning about the vertical preserves each axis's tilt exactly, so a flat colony stays a monolayer by construction. A model that should pile up states the isotropic rule.

## Tutorial sensitivity

The sweep rebuilds each tutorial from its Run document, varying only the division rule and the time step for each of seeds 0 through 11. The table gives median lateral span in µm at 4.26 minutes, measured by the range of cell-center $y$ coordinates. The columns give the time step in minutes.

| Maximum turn (rad) | Conjugation 0.02 | Conjugation 0.01 | Plasmid segregation 0.02 | Plasmid segregation 0.01 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 |
| 0.000005 | 4.61 | 5.06 | 5.40 | 5.56 |
| 0.00001 | 4.67 | 4.95 | 5.60 | 5.67 |
| 0.0005 | 5.12 | 5.36 | 7.19 | 7.09 |
| **0.001** | **5.18** | **5.21** | **7.62** | **7.72** |
| 0.01 | 5.45 | 5.60 | 7.08 | 7.15 |
| 0.05 | 5.17 | 5.22 | 7.18 | 7.19 |
| 0.1 | 5.31 | 5.38 | 7.52 | 7.47 |

A single CPU thread and the default thread count produced byte-identical CSV files for the 384 tutorial runs. All 48 exact runs stayed collinear. All 336 runs with nonzero bounds developed lateral spread. The response is not monotone. Reusing the seeds makes these paired comparisons. Conjugation uses a per-step transition probability, so the time-step comparison here concerns geometry alone.

## Independent comparison at imaging cadence

[Doumic, Hecht and Peurichard (2020), Dataset 1](https://www.aimspress.com/aimspress-data/mbe/2020/6/PDF/mbe-17-06-356.pdf#page=8) describes seven colonies observed every three minutes. We use two external checks without fitting the turn to either of them.

- [Table 5](https://www.aimspress.com/aimspress-data/mbe/2020/6/PDF/mbe-17-06-356.pdf#page=20) reports a mean two-cell alignment $d_2$ of 0.74 with range 0.49 to 0.97. We take the absolute dot product of the first sister's axis with the unit center-to-center vector at the last two-cell image. A value of one means end to end and zero means side by side.
- [Figure 13d](https://www.aimspress.com/aimspress-data/mbe/2020/6/PDF/mbe-17-06-356.pdf#page=21) gives a plotted density of signed sister angles. Integrating the visible experimental trace over $0.1 \le |\Delta\theta| \le 0.5$ rad gives roughly **36%**. This broad band avoids the obscured central peak. It is an estimate from a plotted curve. Individual experimental lineages, per-colony uncertainty and segmentation errors are unavailable from the panel.

The benchmark uses separate seeds 12 through 23 and a single founder. It takes the initial length of 4.45 µm and diameter of 1.40 µm from Table 1, interpreting length as the simulator's centerline length. The rate of 0.029 per minute and added length drawn from a normal distribution with mean 3.5 µm and deviation 0.7 µm approximate the scales in Figure 4. The lower clamp of 1.5 µm keeps the increment above the diameter. These are declared modeling choices. The experiment begins with two visible cells and has variable observation durations. We start one generation earlier to observe the first split and use a common 180-minute horizon, with the engine's default contact mechanics and no adhesion.

Each split occurs at the beginning of a simulation step. The delay to the first scheduled image ranges from one step to three minutes. We keep the actual delay for each pair. Later measurements require both original IDs to survive in the frame. We report the observed fraction pooled over pairs and the arithmetic mean of colony-level $d_2$, aspect ratio and local order. The same seeds recur across conditions. Events within a colony are correlated.

| Step (min) | Bound (rad) | First-image pairs | In angle band | Mean $d_2$ | Aspect ratio | Local order |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0.15 | 0 | 730 | 0% | 1 | 0.005 | 1 |
| 0.15 | 0.001 | 730 | 2.19% | 0.99998 | 0.394 | 0.870 |
| 0.15 | 0.05 | 730 | 6.99% | 0.98567 | 0.441 | 0.867 |
| 0.075 | 0 | 731 | 0% | 1 | 0.005 | 1 |
| 0.075 | 0.001 | 731 | 2.74% | 0.99998 | 0.396 | 0.876 |
| 0.075 | 0.05 | 731 | 6.57% | 0.98539 | 0.439 | 0.854 |

Aspect ratio and order describe the final simulated colonies. We estimate the minor-to-major axis ratio from the area covariance of the projected capsule hull using 256 support directions. Local order averages the largest eigenvalue of the neighborhood mean of $u u^T$, including the focal cell and centers within 1.5 of its end-to-end lengths. Both are geometry diagnostics. Direct comparison with the published time courses would require matching the area bins and segmentation convention.

For the default at the finer step, the median absolute opening was 0.00058 rad at placement, 0.00097 at step end and 0.012 at the first image. At 3, 6 and 12 minutes after that image it reached 0.043, 0.074 and 0.117 rad among 682, 615 and 455 remaining pairs. Substituting a later frame can make agreement appear much better. The first image is the relevant comparison.

The measured discrepancy survives step refinement and a fiftyfold increase in the bound. Raising the turn to match one image would mix together placement, contact forces, observation timing and tracking error. [Duvernoy et al. (2018)](https://doi.org/10.1038/s41467-018-03446-y) show that polar adhesion can drive rearrangement after placement. These aggregate observations cannot identify the instantaneous angular distribution or its correlation between sisters. No experimental fit or held-out experimental accuracy is claimed.

The [sister mechanics comparison](sister-mechanics.md) uses a separate set of 32 tracked colonies to distinguish sliding after division from angular spread at the first image.

### Can a larger turn explain the observations?

At the finer step of 0.075 min, increasing the uniform bound to 0.15 rad matches the pooled fraction of first-image sister openings between 0.1 and 0.5 rad closely. The two subintervals and the independent alignment measurement expose the discrepancy. We count absolute openings, assigning 0.2 rad to the second interval.

| Rule | 0.1–0.2 rad | 0.2–0.5 rad | Entire 0.1–0.5 band | Mean two-cell alignment |
| --- | ---: | ---: | ---: | ---: |
| Experimental observations | ≈15% | ≈21% | ≈36% | 0.74 |
| Default, ±0.001 rad | 2.60% | 0.14% | 2.74% | 0.99998 |
| Diagnostic, ±0.15 rad | 28.86% | 6.57% | 35.43% | 0.96523 |

The experimental fractions are approximate areas from [Figure 13d](https://www.aimspress.com/aimspress-data/mbe/2020/6/PDF/mbe-17-06-356.pdf#page=21). Integrate the same digitized trace separately on either side of 0.2 rad. Alignment comes from [Table 5](https://www.aimspress.com/aimspress-data/mbe/2020/6/PDF/mbe-17-06-356.pdf#page=20). Even the paper's four model variants give means of 0.95–0.99.

The wider rule puts too much weight in the smaller angles. At the coarser 0.15 min step its 0.2–0.5 rad fraction is 5.34%, with mean alignment 0.96544. Delaying the default measurement by six minutes puts 219 of 615 still-visible pairs in the pooled band at the finer step. That changes both the observation time and the cohort. Neither diagnostic determines the turn at division.

Run the following diagnostic with the same seeds as the imaging benchmark. It prints the sample size, the counts in the two subintervals and the mean alignment. The `plus6` rows reuse the two-cell alignment of the original colonies.

```sh
uv run python - <<'WIDE_DIAG'
from statistics import mean
from scripts.validate_division_orientation import colony

for dt in (0.075, 0.15):
    for bound in (0.001, 0.15):
        events = []
        samples = [colony(seed, dt, bound, events) for seed in range(12, 24)]
        for stage in ("first_image", "plus6"):
            angles = [abs(e[stage]) for e in events if e[stage] is not None]
            print(dt, bound, stage, len(angles), sum(0.1 <= x < 0.2 for x in angles),
                  sum(0.2 <= x <= 0.5 for x in angles), mean(c["d2"] for c in samples))
WIDE_DIAG
```

### Reproduce the figure estimate

Download the linked article as `mechanical.pdf`. With Poppler installed, extract the native panels and supply the last panel to the script.

```sh
pdfimages -f 21 -l 21 mechanical.pdf panel
uv run python scripts/validate_division_orientation.py --figure panel-003.ppm
```

The optional reader uses the original 1167 by 875 pixel image. It selects the gray dashed trace (RGB 128 on all channels), takes the median row in each visible column and linearly interpolates gaps. The horizontal scale is 904 pixels over 1.4 radians about column 604. The density axis rises from row 779 by 71.4 pixels per unit. The two trapezoidal integrals are approximately 0.186 and 0.179. Occlusion, interpolation, plot smoothing and pixel resolution limit precision.

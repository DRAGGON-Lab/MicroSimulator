# Why sisters slide past each other

The first two cells often grow longer **while their centers get closer**. MicroSimulator misses that motion even when given the observed directions. Surface attachment concentrated at the inherited ends can recover much of the sliding. The existing engine can generate this asymmetry through inheritance. The evidence for a universal division angle, age multiplier or new attractive force is weak.

Two discrepancies need separate explanations. The [division benchmark](division-orientation.md#independent-comparison-at-imaging-cadence) finds too little angular spread at the first image of one experiment. Here we ask whether the engine can reproduce **subsequent motion** in a second experiment. A change that fixes one can make the other worse.

[The mechanical assessment](mechanical-response.md) tests the length estimator, division pivot and mechanical response of isolated rods. [ADR 0040](decisions/0040-effective-mechanics.md) records the resulting decisions for CPU, CUDA and Metal.

## Reproduce the comparison

Run these commands at the repository root. The first command uses `curl` to fetch missing files from the [Edinburgh DataShare archive](https://doi.org/10.7488/ds/2444). The [manifest](../../scripts/colony_tracks.csv) pins all 32 files by name, bitstream ID and SHA-256. Omit `--download` to reuse verified local files in `build/colony-tracks`. The [offline tests](../../python/tests/test_sister_mechanics.py) use synthetic data.

```sh
uv run python scripts/compare_sister_mechanics.py --download
uv run pytest python/tests/test_sister_mechanics.py
```

The [CPU comparison](../../scripts/compare_sister_mechanics.py) writes `build/sister-mechanics`. Read `cohorts.csv` for exclusions, `caps.csv` and `poles.csv` for measured geometry, `paths.csv` for time series, `folds.csv` for selected controls, `errors.csv` for individual scores and `summary.csv` for their means. `delayed.csv` records later starts and `inheritance.csv` records every mother simulation, seed and endpoint error. Counts and errors below describe these tracks and this implementation. The parameter grids are exploratory.

## What the recordings show

[Dell'Arciprete et al. (2018), Fig. 1 and Methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC6180060/) imaged colonies confined between glass and agarose. The archive records track ID, minute, center and end-to-end vector in µm. It lacks parent IDs, pole ages, forces, widths and heights. This is **Dataset 3** in [Doumic, Hecht and Peurichard (2020), pp. 8–9](https://www.aimspress.com/aimspress-data/mbe/2020/6/PDF/mbe-17-06-356.pdf#page=8). Dataset 1, used for the earlier opening-angle comparison, has seven colonies and a three-minute cadence. We keep the experiments separate.

For each colony, take the last two-cell frame before the first frame with more than two cells. Let $e$ be the unit vector joining the centers and $u_i$ the unit rod axes. The first rod by track ID gives $d_2 = |u_1 \cdot e|$. Its mean over 32 colonies is **0.544**, consistent with **0.54** in [Table 7](https://www.aimspress.com/aimspress-data/mbe/2020/6/PDF/mbe-17-06-356.pdf#page=26). The four models there give 0.83–0.99. This checks a summary statistic, with no guarantee of identical tracking decisions.

For trajectories, require one cell one minute before the first pair and two stable IDs until the next split. Five recordings begin paired, two lack that preceding observation and six change IDs. That leaves **19 colonies, 461 paired frames**. We keep the actual elapsed minutes across gaps. Selection matters. First-rod alignment averages 0.684 in the retained colonies and 0.340 in the excluded ones.

Use both axes symmetrically for replay. Alignment is the mean of $|u_i \cdot e|$, one end to end and zero side by side. Opening is $\arccos |u_1 \cdot u_2|$, zero for parallel rods in either arrangement.

| Mean across 19 pairs | First paired frame | Last paired frame |
| --- | ---: | ---: |
| Center distance (µm) | 3.298 | 2.172 |
| Alignment | 0.991 | 0.685 |
| Opening (rad) | 0.166 | 0.085 |

Both rods lengthen in every pair. In 17 pairs the centers approach. Colonies 1 and 12 separate. Label each outward tip at the first frame and track it by angular continuity. Measure how much the vector joining the two outer tips changes from its initial value, then repeat for the inner tips. This cancels common image translation. Three minutes later, outer motion is smaller in 14 pairs (medians 0.438 versus 0.615 µm). At the end it is smaller in 17 (1.177 versus 4.908 µm). This is a geometric consequence compatible with anchoring. It shares measurements with the distance statistic and cannot independently establish traction.

### Can these measurements describe two rigid capsules?

Take the reported full length minus the assumed diameter $D$ for the straight segment. **All 19 initial pairs have overlapping inner cap spheres**, even at $D=0.8$ µm. Median signed gap between these spheres is −0.288, −0.364 and −0.368 µm for diameters 0.8, 1.0 and 1.2 µm. This bounds the capsule gap from above. These are reconstructions of segmented 2D data. They cannot establish physical interpenetration, a particular septal shape or a contact stiffness.

Use the 1 µm estimate in Doumic et al., Table 1. Keep the midpoint and axes, moving centers equally apart along $e$ just enough to separate the projected support intervals. The median increase is 0.375 µm. We also test the unadjusted positions, rescaled lengths and later starts below.

## Can the engine reproduce sliding?

Start at the first paired image on a flat substrate with mechanics version 2. Match each rod's last measured length by choosing its constant fractional elongation rate over the recorded duration, accounting for the discrete time step of 0.1 min. Check final lengths and planarity. No later centers or axes are supplied. This is a **conditional replay** using future length and duration. A prospective prediction would also have to generate those quantities.

At fixed total stiffness per rod, assign 20 initially unloaded links to the two ends. The outer end proxies the inherited pole. The diagnostic holds counts fixed, checks for link loss and uses 1 pN strength per link. Sweep total stiffness over 0.00001, 0.00005, 0.0002, 0.001 and 0.01 pN/µm. Equal has 10 outer links, inner has zero and outer-biased has 15, 18, 19 or 20. The free control has no links.

For each held-out colony and family, choose settings on the other 18 by mean absolute center-distance error. Average first across observed frames after initialization, then equally across colonies. Score all three quantities on the omitted tracks. The families have different numbers of candidates and were investigated on these same data. This is internal cross-validation, with no untouched experimental test set.

| Replay | Finish closer | Distance MAE (µm) | Alignment MAE | Opening MAE (rad) |
| --- | ---: | ---: | ---: | ---: |
| Hold first measured pose | 0/19 | 0.844 | 0.147 | 0.104 |
| Free | 0/19 | 1.528 | 0.128 | 0.108 |
| Inner only | 0/19 | 1.729 | 0.134 | 0.104 |
| Equal | 0/19 | 1.219 | 0.123 | **0.085** |
| Outer-biased | 19/19 | **0.473** | **0.076** | 0.111 |

The outer-biased control reduces distance error by 69% relative to free motion. It improves 16 individual tracks, losing on 1, 12 and 21. It also overpredicts sliding and worsens opening error. The final-frame alignment error alone falls only from 0.273 to 0.272. All 19 folds select the stiffest candidate and 17 select all links outside. A boundary optimum gives little information about the physical constants.

### Sensitivity to the starting pose and time step

For a common diagnostic away from the edge of the grid, fix 18 outer and two inner links at 0.0002 pN/µm total. This choice is exploratory. Entries are distance MAE in µm.

| Start or perturbation | Free | 18 outer links |
| --- | ---: | ---: |
| Reference | 1.528 | 0.611 |
| Half step | 1.527 | 0.611 |
| Width 0.8 µm | 1.380 | 0.565 |
| Width 1.2 µm | 1.671 | 0.675 |
| Scale full lengths to match initial spacing | 1.181 | 0.416 |
| Raw positions | 1.248 | 0.419 |
| Raw positions from minute 3 | 0.803 | 0.344 |
| Raw positions from minute 6 | 0.572 | 0.232 |
| Seeded teaching angles | 2.310 | 0.789 |

The scale control multiplies both initial and final lengths by initial distance divided by initial mean length. Delayed runs restart at the first available frame at or after the offset, reassign links and score the remaining frames. Compare within rows since later starts shorten the prediction. At minute 6 the two opening errors both round to 0.043 rad. With teaching angles the linked simulation finishes with mean opening 0.003 rad against 0.085 observed.

## Does this require a new pole-age law?

The [engine](../engine/mechanics.md) already [transfers existing links](../../cpp/core/world_state.cpp) to the daughters' inherited poles. [Both ends recruit at the same rate](../../cpp/shared/contact_events.h). Older ends have had more time to bind. [Duvernoy et al. (2018), Figs. 2–4](https://pmc.ncbi.nlm.nih.gov/articles/PMC5856753/) measured stronger old-pole adhesion, tracked heterogeneous substrate stresses and modeled asymmetry from initially bare new poles with equal formation rates. Their [Supplementary Fig. 4](https://pmc-oa-opendata.s3.amazonaws.com/PMC5856753.1/41467_2018_3446_MOESM1_ESM.pdf#page=5) relates sister rearrangement to mother asymmetry. The force measurements and the Edinburgh tracks use different preparations.

To isolate inheritance, start an unbound mother at the first recorded length. Grow to the length required for the measured split over the available mother interval. Use native division, retain the resulting centers and links and set the two directions to either the measured values or a seeded draw from `surface_colony_turn()`. The number of bound links now emerges during growth. Use 20 sites per pole, 0.0002 pN/µm at saturation per pole, no spontaneous release and the same high rupture threshold as above. Repeat positive binding rates with seeds equal to colony ID plus 0, 100 and 200. The angle seed stays fixed per colony.

| Binding per site per minute | Mean inherited count | Mean final alignment | Final distance MAE (µm) | Final alignment MAE | Final opening MAE (rad) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0.998 | 4.277 | 0.312 | 0.076 |
| 0.005 | 8.7 | 0.672 | 1.092 | 0.334 | 0.087 |
| 0.02 | 23.6 | 0.478 | 0.972 | 0.389 | 0.100 |
| 0.1 | 38.0 | 0.520 | 0.949 | 0.363 | 0.104 |
| 1 | 40.0 | 0.779 | 0.895 | 0.272 | 0.093 |

These are version 2 endpoints with teaching angles. At 0.005 the mean alignment approaches the observed 0.685 while individual errors increase relative to zero binding. With measured axes, increasing the rate from 0 to 0.02 lowers final distance error from 2.322 to 0.841 µm and raises alignment error from 0.273 to 0.387. Inheritance can generate sliding. It still leaves the identity of the sliding pairs poorly predicted.

**How links take up load matters.** The `anchor` column of `inheritance.csv` distinguishes the native version 1 law (`legacy`) from version 2 (`effective`). The latter preserves instantaneous force on recruitment by updating the spring centroid. The two runs also differ in event timing, the random draws and the force response to elongation. Use the [isolated probes](mechanical-response.md#what-the-engines-actually-compute) to distinguish those effects. The replay script never moves an existing anchor to correct a force.

## What can we predict from a founder?

The forecast starts from the first measured founder length in each of the same 19 colonies. It supplies no later lengths, angles, centers, division times or duration to the held-out simulation. The founder starts along the x axis on a uniform substrate. Scores use angles relative to the mother. This is internal cross-validation on a previously studied archive. No independent collection was available for an external validation.

For each omitted colony, estimate the median exponential growth rate of the straight length from the other mothers' first and last single-cell frames. Estimate the median length added at division by extending each of these growth curves half an imaging interval. Apply the same growth and added-length laws to both generations. Select the binding rate by the mean of the other colonies' final distance errors in the measured-axis version 2 inheritance controls, averaging seeds within each colony. Every fold selects 0.1 per minute. Hold these parameters fixed for the omitted simulation, including the same 20 sites per pole and 0.0002 pN/µm saturated stiffness used in the inheritance control. No extra pair resistance or gel modulus was fitted.

Track the first two divisions in model time with a 0.25 min step. For 12 seeds, sample at one-minute intervals with imaging phases 0.25 and 0.75 min. Project the straight segment onto the image plane, then add the diameter. Compare this direct length with the [moment ellipse](mechanical-response.md#what-is-identifiable-at-division) using the same 1 µm width. Each estimator is also inverted when reading founder lengths. Require nondegenerate projected axes and center spacing above the declared resolution (default 1 µm, override with `--resolution`). This geometric visibility model assumes separable rods. It has no measured optical transfer function or segmentation error. `forecast_frames.csv` records the physical split time and each visible frame separately. `forecasts.csv` reports fold parameters, visibility, duration, final errors, separation frequency and the angular score by colony.

Profile one normal turn scale shared by both sisters with independent draws clipped at three standard deviations. Use zero, half and all of the training root mean square turn relative to the last mother. For common rotation $c$ and unsigned opening $o$, use the mean of $c^2+o^2/4$ for the squared scale. The archive gives no independent estimate of axis error, so this grid is a sensitivity analysis. It gives no confidence interval or biological default. The angular score is the mean Euclidean error of the joint $(c,o)$ samples minus half their mean pairwise distance. Smaller is better. The final errors average each sample's absolute error, then give each colony equal weight.

| Estimator | Mean scale (rad) | Angular score at first visibility / +3 min (rad) | Final distance MAE (µm) | Alignment MAE | Opening MAE (rad) | Separate |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct | 0 | 0.188 / 0.273 | 5.322 | 0.315 | 0.085 | 19/19 |
| Direct | 0.062 | 0.118 / 0.218 | 1.050 | 0.445 | 0.082 | 0/19 |
| Direct | 0.124 | 0.121 / 0.209 | 1.026 | 0.454 | 0.088 | 0/19 |
| Ellipse | 0 | 0.188 / 0.273 | 4.429 | 0.315 | 0.085 | 19/19 |
| Ellipse | 0.062 | 0.119 / 0.231 | 1.059 | 0.450 | 0.083 | 0/19 |
| Ellipse | 0.124 | 0.123 / 0.223 | 1.039 | 0.461 | 0.089 | 0/19 |

**The forecast fails two important tests.** Both nonzero scales miss separation in colonies 1 and 12 across all sampled seeds and phases. The direct model with the half-scale turn predicts a visible two-cell duration of 42.5 min on average, compared with 23.7 min observed. That duration changes how long the sisters slide. A distance fit obtained by supplying the recorded duration cannot establish the accuracy of the coupled growth, division and adhesion laws.

## Which mechanisms deserve priority?

This targeted review follows the two source experiments, mechanical models of early colonies, measurements of division and evidence from other surface geometries. The ranking weighs agreement with individual trajectories, direct measurements in comparable conditions and the ability to distinguish alternatives. Simulation studies and results from other regimes carry less weight for the first two cells.

1. **Resolve division geometry and measurement together.** Rigid rods separate instantaneously here. [High-speed force mapping, Figs. 2–3](https://pmc.ncbi.nlm.nih.gov/articles/PMC11777186/) shows evolving constriction and local stiffening. [Hardo et al. (2024)](https://doi.org/10.1038/s44303-024-00024-4) quantify biases in image-based size estimates. Compare reconstructed and simulated outlines at matched imaging times, including when two objects first become distinguishable. A residual localized to separation after accounting for segmentation would support finite-time constriction or a transient connection. The observed cap overlap alone cannot select either.
2. **Constrain pole forces and turnover.** Prioritize old and new pole displacements, traction and release times alongside sister motion. Distinguish a persistent adhesion site from independently recruited links by the change in force at fixed extension. Require evidence of a remaining age effect at comparable binding history before adding age-dependent rates. Test a distribution of attachment histories against both the sliding and separating pairs. The archive has no direct measure of those histories.
3. **Represent the actual confinement.** [Su et al. (2010), Fig. 1](https://doi.org/10.1371/journal.pone.0009147) report different daughter arrangements across surfaces. At exactly zero overlap the [contact solver](../../cpp/cpu/kernels/contact_step.hpp) applies no pressure-dependent wall friction. Setting friction to 1 gives the same trajectories as free motion. A rigid gap 0.0002 µm narrower than a 1 µm rod with friction 0.1 gives 1.528 µm distance error and zero approaches. This checks one small imposed compression. [Grant et al. (2014)](https://doi.org/10.1098/rsif.2014.0400) connect gel mechanics and pressure to the later planar-to-bulk transition. A compliant roof needs evidence from vertical displacements, contact loads and buckling onset. Open-fluid drag and a rigid slit leave these quantities unconstrained.
4. **Separate sliding from colony order.** The solver includes anisotropic fluid drag, optional tangential pair resistance and axial compliance. These replays keep pair resistance at zero. They omit bending and attraction between cells. [Doumic et al., §§3–4](https://doi.org/10.3934/mbe.2020356) distinguish friction anisotropy from a torque modeled through a displaced center of mass. The latter is an effective model, with no measured inertial offset here. [Williams (2019), thesis abstract](https://era.ed.ac.uk/items/5b704451-e9a4-4540-a84c-726f431ab143) reports poor agreement for full shape distributions across several interaction models. [Rahbar et al. (2026), simulation study](https://doi.org/10.1088/1478-3975/ae7247) find sensitivity of collective ordering to friction. Evaluate alternatives against relative slip, bending, colony aspect ratio and local order at matched cell counts. This length-conditioned replay cannot assess growth feedback.
5. **Keep mechanisms specific to their physical setting.** [Black et al. (2025)](https://doi.org/10.1038/s41567-025-02965-y) identify capillary attraction at a liquid interface. [Hubert et al. (2024)](https://doi.org/10.1038/s41467-024-49997-1) study flow-dependent adhesion and growth. [Puri and Allison (2024)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161754/) observe coordinated folding in rosettes. A meniscus, imposed flow or the distinctive folding dynamics would each warrant a different comparison. None is established by these planar tracks.

**Decision.** Keep the teaching preset explicit. Treat attachment history and the mapping from cell shape to observed pose as the two strongest leads. For a biological default, freeze parameters before testing independent colonies under comparable conditions, as motivated by [Yip et al. (2022), calibration review](https://doi.org/10.1371/journal.pcbi.1010533). Require improvement over free motion and persistence on distances, openings and the frequency of separation, then test larger colonies and time-step sensitivity. A good average alignment alone has already failed that test.

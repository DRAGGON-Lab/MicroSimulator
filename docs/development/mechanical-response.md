# Which parts of the mechanics explain the discrepancy?

[ADR 0040](decisions/0040-effective-mechanics.md) selects the engine design. This assessment gives the evidence behind it. There are three separate comparisons here. The first asks what the microscope measurements imply about a split. The second tests mechanisms against trajectories. The third isolates physical responses in the solver without fitting to a colony.

## Reproduction

```sh
uv run python scripts/compare_sister_mechanics.py --download
uv run python scripts/assess_mechanics.py
uv run pytest python/tests/test_sister_mechanics.py python/tests/test_mechanical_response.py
```

The [tracking comparison](../../scripts/compare_sister_mechanics.py) verifies the [32 source files](https://doi.org/10.7488/ds/2444). Omit `--download` with the files cached. [Cohort selection and replay](sister-mechanics.md) describe the 19 usable transitions and the replay and forecast tables. `build/sister-mechanics/measurement.csv` adds one row per colony, width and interpretation of length.

The [mechanical probes](../../scripts/assess_mechanics.py) write `build/mechanics/response.csv` for all available backends. Specify `--backend cpu`, `--backend metal` or `--backend cuda` to require a particular backend. The last column gives the analytical target under the current laws. The [diagnostic tests](../../python/tests/test_mechanical_response.py) exercise those limits, including the reciprocal roof response, material balance, clock recovery and a rejected step. The [native comparison](../../tests/conformance/contact_dynamics_conformance_test.cpp) checks signed pole work against a finite difference of elastic energy.

## What is identifiable at division?

**The apparent overlap depends on the length estimator.** In every retained recording the span between the reconstructed outer tips at the first two-cell image is shorter than the length of the single rod one minute earlier. The median loss is 0.377 µm. At width 1 µm the median sum of daughter lengths minus mother length is only +0.001 µm. Treating all the reported lengths as physical tip distances therefore suggests a sudden contraction and substantial overlap.

The [archive](https://datashare.ed.ac.uk/items/8907a304-4cea-41af-9910-8e0d4c91f15d) describes end-to-end vectors. It does not specify an inverse map from the segmented image to a mechanical capsule. The contours of two closely apposed poles are particularly hard to resolve in phase contrast ([Cell Shape Dynamics in Escherichia coli, Figs. 4–8](https://pmc.ncbi.nlm.nih.gov/articles/PMC2134870/)). Test a second plausible measurement, the major axis of an [ellipse matching the region's second moments](https://www.mathworks.com/help/images/ref/regionprops.html). This is a sensitivity analysis. We have no evidence that the archive used this precise estimator.

For a projected capsule of straight length $s$ and radius $r$, integrate the rectangle and its two semicircles. Area $A$, second moment $I$ along the long axis about the center and equivalent major axis $D$ are

$$
A = 2rs + \pi r^2, \qquad
I = \frac{2rs^3}{12} + \frac{\pi r^2(s^2+r^2)}{4} + \frac{4sr^3}{3},
\qquad D = 4\sqrt{I/A}.
$$

Invert $D$ by bisection and use $s+2r$ as full length. The transformation leaves centers, times and directions untouched. The table gives the mean absolute initial inner-cap gap and two center distance errors in µm. The latter use the same projected-start replay, either free or with 18 outer and two inner links at a total stiffness of 0.0002 pN/µm per rod.

| Width (µm) | Length interpretation | Absolute gap | Free MAE | Linked MAE |
| ---: | --- | ---: | ---: | ---: |
| 0.8 | Direct | 0.299 | 1.380 | 0.565 |
| 0.8 | Ellipse | 0.047 | 1.089 | 0.418 |
| 1.0 | Direct | 0.334 | 1.528 | 0.611 |
| 1.0 | Ellipse | 0.071 | 1.246 | 0.466 |
| 1.2 | Direct | 0.354 | 1.671 | 0.675 |
| 1.2 | Ellipse | 0.106 | 1.398 | 0.540 |

At width 1 µm the alternative gives a median change in outer span of +0.059 µm and a median change in summed length of +0.180 µm. Sixteen pairs still have negative inner gaps. Neither reconstruction gives an independent contact stiffness. Changing the estimator cannot create the missing angular spread because it preserves the axes.

**An extra correlation parameter buys little here.** Let $a,b$ be the two observed signed turns from the last mother axis, wrapped modulo $\pi$ into $[-\pi/2,\pi/2)$. Compare equal versus distinct variances of $(a+b)/\sqrt{2}$ and $(a-b)/\sqrt{2}$ under centered Gaussian models. Equal variance corresponds to independent turns of the same variance. For each colony, fit second moments on the other 18 and evaluate the log density on that colony. Two variances win 10 of 19 comparisons and lose 0.005 natural log units per pair on average. The score appears once per width and length convention and must be counted just once per colony. These are distributions at first visibility. They cannot determine the instant of physical separation.

**Changing the pivot makes the first pose worse.** Take the last mother direction and hold the observed daughter lengths and turns fixed. For each candidate, construct the center-to-center vector that would follow a split with touching caps, then rotation about the daughter centers, inner centerline ends or inherited outer centerline ends. The mean Euclidean errors at width 1 µm are 0.425, 0.465 and 0.455 µm with direct lengths, and 0.142, 0.235 and 0.173 µm with the ellipse interpretation. Center rotation wins on average in all six comparisons. The first paired image can include up to a minute of unobserved motion. This calculation tests placement geometry alone and cannot identify the true rotation center.

## Which forces matter after division?

- **Polar adhesion** has a large effect across all six reconstructions. The [inheritance experiment](sister-mechanics.md#does-this-require-a-new-pole-age-law) generates it with equal rates at each end. The outer-biased fit wrongly predicts approach in both separating pairs. A rate assigned solely by pole age would add a parameter before resolving how an existing attachment transmits force. [Duvernoy et al., Figs. 2–4](https://pmc.ncbi.nlm.nih.gov/articles/PMC5856753/) give independent evidence for asymmetric attachment and heterogeneous traction.
- **Confinement** fails as a substitute for adhesion in the rigid slit tested here. No pair approaches. Wall drag needs a normal force and the gel can displace under that force. [Grant et al., §3.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC4208374/) connect compression, friction and vertical invasion in later colonies. A rigid gap cannot describe one load displacing the surface under a neighboring cell.
- **Cell contacts** transmit normal force. Relative tangential resistance can change sliding once relative motion exists. A purely dissipative term vanishes at zero slip and cannot initiate a turn in a perfectly straight, symmetric chain. Curvature cannot be estimated from one end-to-end vector per cell. [Williams, thesis abstract](https://era.ed.ac.uk/items/5b704451-e9a4-4540-a84c-726f431ab143) found that adding cell adhesion did little for colony shape in the examined models. These results favor retaining rigid straight axes and testing tangential dissipation separately against slip and order in larger colonies.
- **Environmental forces** have distinct signatures. [Black et al.](https://pubmed.ncbi.nlm.nih.gov/40881805/) report attraction across a gap in a thin liquid film. [Hubert et al.](https://doi.org/10.1038/s41467-024-49997-1) examine adhesion in flowing liquid. The glass and agarose tracks contain neither meniscus profiles nor imposed flow measurements. They cannot calibrate either effect. Isotropic cell attraction would also act in fully flooded devices.

## What the engines actually compute

Here the tests concern symmetry, force balance and material accounting. They do not require knowing how strongly real cells adhere. The CPU and Metal runs agreed to the precision shown. The CUDA column of the source audit below identifies the corresponding operations. CUDA hardware was unavailable.

| Controlled case | Before, CPU and Metal | CPU | Metal | Analytical target |
| --- | ---: | ---: | ---: | ---: |
| Tension at 0° with a 1 pN limit (pN) | 1.000 | 1.000 | 1.000 | 1.000 |
| Same problem rotated 45° (pN) | 1.414 | 1.000 | 1.000 | 1.000 |
| Increase on adding three links at rest (pN) | 1.500 | 0 | 0 | 0 |
| Growth against two springs, first load (pN) | 0 | 0.455 | 0.455 | 0.455 |
| Unbalanced load after stopping growth (pN) | 1.000 | 0 | 0 | 0 |
| Normal recoil with surface friction (µm) | 0.002857 | 0.005000 | 0.005000 | 0.005000 |
| Medium uptake on elastic release, unit yield | 0.1571 | 0 | 0 | 0 |
| Medium uptake on compression, unit yield | −0.0783 | 0 | 0 | 0 |

The historical measurements use [revision `a360c9a`](https://github.com/DRAGGON-Lab/MicroSimulator/commit/a360c9a16df25c39585bdd12d824ba46c4390d2f). Running the script today produces the current response and analytical target. The test suite also exercises the vector projection with 2,050 springs loaded by growth after placement. The rotated overextended spring alone tests immediate release.

### What failed in the baseline

1. A fixed rod pulled with an unconstrained spring force of 2 pN. Clamping Cartesian components independently admits a diagonal vector of length $\sqrt{2}$ pN in the plane. In both orientations the group released, but the reported force depended on its direction.
2. A stationary pole holds one link stretched by 0.25 µm at 2 pN/µm. Under the original rule three arrivals took that same extension and raised the tension from 0.5 to 2 pN. Recruitment at zero extension would leave the force unchanged. This distinguishes two physical models. The net-force choice loses the distribution of individual bond energies.
3. Two identical springs initially hold opposite ends of a straight rod. In the linear growth regime with zero free-load threshold, symmetry gives $2F/k=h g R(1-F/F_s)-R F/K$. Each spring carries $F$, and both half-length levers contribute to the compressive load. For $R=2$ µm, $g=0.1$ per minute, $k=100$ pN/µm, $K=100$ pN and $F_s=5$ pN, steps of 0.1, 0.05 and 0.025 min predict 0.455, 0.238 and 0.122 pN. The baseline reported zero at all three step sizes. Stopping growth revealed stored extension in the next solve, still with zero axial load. The current CPU and Metal results agree with all three targets to the precision shown.
4. A rod initially penetrates a horizontal plane by 0.005 µm. Its only motion is normal recoil. At 0.01 min and surface friction 1, the baseline reduced recoil by 43% relative to zero friction. A tangential law does no work on this motion.
5. A single rod in a closed voxel has zero growth. Its rest length stays constant to 0.000001 µm in each trial. Geometric length changes under release or compression. The baseline charged unit-yield exchange against that change, reversing sign under compression. Both elastic motions now give zero growth-linked exchange.

### Where the behavior originates

| Operation | CPU | CUDA | Metal |
| --- | --- | --- | --- |
| Pole rows and wall resistance | [contact_step.hpp](../../cpp/cpu/kernels/contact_step.hpp) | [contact_step.cuh](../../cpp/cuda/kernels/contact_step.cuh) | [contact_step_kernels.metal](../../cpp/metal/kernels/contact_step_kernels.metal) |
| Multiplier projection, load and length rate | [contact_solve.hpp](../../cpp/cpu/kernels/contact_solve.hpp) | [contact_solve.cuh](../../cpp/cuda/kernels/contact_solve.cuh) | [contact_solve.metal](../../cpp/metal/kernels/contact_solve.metal) |
| Volume in exchange and dilution | [cpu_coupled.cpp](../../cpp/cpu/cpu_coupled.cpp) | [coupled_rates.cu](../../cpp/cuda/kernels/coupled_rates.cu) | [coupled_rates.metal](../../cpp/metal/kernels/coupled_rates.metal) |

The original implementation set the pole length coefficient to zero, bounded each force component separately, added scalar wall resistance and advanced links at the end of an external step. The native row builders and solver now apply the corrected equations on every run. The three backends compile the shared [block projection and roof kernel](../../cpp/shared/contact_blocks.h), [slip stages](../../cpp/shared/contact_surface.h) and [attachment clocks](../../cpp/shared/contact_events.h). [The host](../../cpp/core/contact_dynamics.cpp) selects a shorter trial on a threshold crossing. [The simulation](../../cpp/core/simulation.cpp) passes accepted rest-length increments to chemistry and restores the state on failure. The [founder forecasts](sister-mechanics.md#what-can-we-predict-from-a-founder) assess the remaining discrepancy against observations.

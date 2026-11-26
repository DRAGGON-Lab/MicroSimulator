# Reproducing published microfluidic growth experiments

## Native models and independent predictions

Cells grow biochemical volume exponentially. The native nutrient step allocates substrate across each rod’s footprint and charges the realized growth under load. The trap and dish examples use birth-conditioned division. All fitted coefficients and their domain of application are specified in the study reports. The frozen comparisons at commit `07c5e79` remain available below. [Native model API and equations](../../docs/architecture/nutrient-growth.md)

| Study | What transfers across experiments |
| --- | --- |
| Taheri-Araghi and Wang | Birth-conditioned division improves the added-length slope across seven held-out media. Sampling on Wang’s camera clock reduces the median added-length error. Measured partition variability improves the upper birth decile on held-out dates. [Lineage results](mother_machine_transfer.md) |
| Dal Co, Yang and Smaluch | The recalibrated load model passes the mesh and time-step checks at 800 µM. All three independent Dal Co acquisitions favor nutrient-only growth. Yang’s separate channel-length assay supports load sensitivity in confinement. Batch glucose yield changes across the concentration range. [Glucose and confinement results](predictive_dal_co.md) |
| Hornung and Lindemann | A channel-fitted PCA physiology predicts growth too slowly in low-feed chamber movies and misses the independent dose response. The area deficit appears within four hours. The first divisions are late in a low-feed movie despite faster simulated elongation for the traced founder. [PCA results](hornung-predictive.md) |

The CPU and Metal suites and the CUDA compile check are recorded with their source revision. [Backend verification](evidence/predictive/backend-checks.json)

Growth rate has the same biomass-specific meaning in every simulation. Strain, medium, feed and mechanical environment determine the inputs to each comparison. No single strain-independent set of division, load and uptake coefficients passed the joint prediction checks.

## Earlier measurements and simulation results

These CPU studies compare MicroSimulator with three experimental datasets. The strongest agreement is in the division-size relation of laboratory *E. coli* and the thickness of the growing layer at low glucose. Matching the glucose layer at one feed gives limited information about elongation elsewhere in the chamber. The channel-to-chamber study measures how much a fitted physiology transfers to another device in the same organism. Each study reports measurements, model outputs, units and the data used for fitting.

## Division across seven media

Taheri-Araghi et al. measured birth length, division length, added length, elongation rate and generation time in the mother machine. Within each medium, even-numbered fields supply the fit and odd-numbered fields supply the test. Across the seven media this gives 40,853 training cycles and 42,632 test cycles after excluding nonpositive growth rates, durations and increments. The training and test fields share the medium. A claim about transfer to a new medium would require another split. [Experimental data and paper](https://jun.ucsd.edu/mother_machine.php) · [Cycle driver](mother_machine.py) · [Results by field, medium and policy](evidence/mother-machine.json)

| Division rule in generated lineages | Mean absolute error in the added-length versus birth-length slope, equal weight per medium |
| --- | ---: |
| Absolute division size sampled from the training distribution | 0.890 |
| Added length sampled from the training distribution | 0.135 |
| Added length with a fitted linear dependence on birth length | 0.060 |

In glucose the measured slope was −0.129, with a field-bootstrap interval of −0.192 to −0.069. The birth-dependent model produced −0.060, with a lineage-bootstrap interval of −0.158 to +0.024. Median cycle times were 38 min measured and 37 min simulated. The intervals describe sampling across the observed fields or simulated lineages. They exclude uncertainty in the training fit.

![Measured and predicted size-control slopes across the seven media](evidence/division.png)

There are two tests per medium. The conditional test supplies each held-out birth size and predicts its next division. The generative test starts 32 lineages at training birth sizes, follows one daughter for 40 generations and discards the first eight. Only this second test produced the table above. The driver advances native rod growth every 0.25 min, converts the archived rate in doublings/min to pole-to-pole elongation and invokes native equal division. Each cycle samples growth rate and its corresponding target or residual from one training row. The absolute rule has the example model's form with its target distribution fitted to this dataset. The archive lacks cell widths, so the model assumes a radius of 0.35 µm. The lineage calculation omits device contacts, old-pole aging, correlations in successive growth rates and division asymmetry. The evidence directly concerns division control under a measured growth-rate distribution.

## Growth as a function of glucose and chamber depth

Dal Co et al. measured single-cell elongation in a 60 × 40 × 0.76 µm cavity. The feed sweep provides ten chambers per concentration, all within one experimental run at each feed. Three separately inoculated flow channels provide another 28 chambers at 800 µM. We used the two intermediate feeds to choose model coefficients, then froze those coefficients for the two outer feeds and the separate 800 µM series. The split is retrospective. The outer-feed data had been inspected during feasibility work. [Paper](https://doi.org/10.1098/rstb.2019.0080) · [Experimental archive and authors’ analysis](https://doi.org/10.5683/SP2/CBVYXB) · [Comparison driver](dal_co.py) · [Model and observations](evidence/dal-co.json)

| Glucose (µM) | Role | Measured mean depth ± chamber SD (µm) | Nutrient and load, five seeds (µm) | Profile RMSE (h⁻¹) |
| ---: | --- | ---: | ---: | ---: |
| 200 | Reserved | 22.12 ± 1.7 | 22.31–22.51 | 0.016–0.018 |
| 500 | Calibration | 31.24 ± 0.9 | 31.95–32.28 | 0.113–0.119 |
| 800 | Calibration | 41.82 ± 3.6 | 38.09–38.42 | 0.082–0.084 |
| 1,100 | Reserved | 46.50 ± 2.4 | 43.24–43.83 | 0.142–0.144 |

![Four measured and simulated glucose growth profiles with the within-run 10th to 90th chamber percentiles shaded](evidence/glucose-profiles.png)

The 200 µM prediction agrees well with both the measured profile and depth. At 1,100 µM the model underestimates penetration and adding load gives a similar or slightly worse profile RMSE than the nutrient-only model. At 800 µM and 25 µm depth, the load-sensitive model gives 0.191 h⁻¹ for seed 42, compared with 0.203 in the feed sweep. The three independent channel means are 0.363, 0.301 and 0.234 h⁻¹. Over the independent profiles the load-sensitive RMSE is 0.143–0.171 h⁻¹ for this seed, while the nutrient-only model achieves 0.080–0.094. The ranking reverses relative to the calibration data. These observations limit any inference about the physical cause of inhibited growth.

**Simulation.** Mobile native rods grow, divide, contact each other and the device walls, and leave through the opening. A 23 µm high cropped supply channel abuts the cavity. The model prescribes the reservoir concentration at the mouth. A width-averaged, double-precision finite-volume field implemented in NumPy supplies substrate to the rods. For each time step it reserves uptake jointly for all rods in a depth bin using a nonlinear backward-Euler Monod solve. Trial native mechanics advances from a checkpoint. Actual rod elongation determines uptake and the remaining allocation is returned through the diffusion operator. The field and trial rods are accepted together. This is an experimental coupling implemented in the driver. It approximates the supply flow, solute variation across the width and uptake along extended rods. [Coupled simulation](chamber.py)

The maximal pole-length elongation is 0.66 h⁻¹ and the glucose half-saturation concentration is 2.7 µM. We assume a dry-mass yield of 0.40 g/g, a dry density of 0.20 pg/µm³ and a radius of 0.35 µm. Saturation, yield, packing and diffusion affect penetration jointly. A nine-point grid used effective diffusivities of 150, 300 and 600 µm²/s crossed with load-independent growth or a linear response with stall loads of 50 and 200 model force units. Equal-weight mean interior profile RMSE at 500 and 800 µM selected 150 µm²/s without load and 300 µm²/s with a stall load of 200. The grid only ranks these candidates. The absolute force scale and effective glucose diffusivity remain independently unmeasured here. [Physiological measurements](https://doi.org/10.1002/elsc.202100157)

**Observation.** A dense inoculum relaxes for two hours. During the next hour, frames at two-minute intervals supply seven-frame log pole-length slopes for stable cell IDs. The middle frame locates each cell. Width-averaged rates use a 31-pixel depth window on the experimental 0.066 µm pixel lattice with at least 20 model trajectory windows. The depth statistic is the deepest window over 0.05 h⁻¹ in the authors’ first-720-pixel mask, averaged over chambers for the measurements. RMSE uses available measured pixels from 15 to 55 µm and requires a simulated value at each of them. Overlapping spatial and temporal windows are correlated. The profile figure shows the scored 15–55 µm region. Its shaded bands describe variation between chambers within one run. Simulation seed ranges characterize a different source of variation.

**Numerics.** At 800 µM, separately halving the time step to one minute, halving depth spacing to 1 µm and doubling the warm-up gave depths of 38.35, 38.15 and 37.76 µm, respectively, compared with 38.42 µm in the reference run. Across the selected-model production and sensitivity runs, relative nutrient ledger error stayed below 1.1 × 10⁻¹⁴ and biochemical volume error below 1.8 × 10⁻⁸, including division and export. Regression fixtures check a shared depleted site, two mobile contacting rods, mechanically stalled and nutrient-rich limits, rejected allocation and refinement. These are checks on the numerical coupling. [Tests](test_reproduction.py)

## PCA in a growth channel and a two-opening chamber

Hornung et al. measured *Corynebacterium glutamicum* ATCC 13032 growing on protocatechuic acid (PCA). This organism and carbon source have their own fitted physiology. We used final experimental PIV vector fields and original preprocessed TIFF sequences from the deposit. It also contains the authors’ simulated particle trajectories and nutrient fields, which are excluded from the comparisons. [Paper](https://doi.org/10.1098/rsif.2017.0713) · [Experimental archive](https://doi.org/10.5281/zenodo.998797) · [Channel driver](hornung_channel.py) · [Chamber driver](hornung_chamber.py)

**Channel.** The 40 × 75 × 1 µm device has two open ends. We used all 1,348 final frame pairs in the 12 archived PIV series. For each pair we take first-peak vectors with quality flag zero, use the axial image component, convert displacements with that TIFF's pixel and frame calibration, average across the width and fold the two halves about the image midline. Pairs have equal weight within a recording. A fixed window 1–28 µm from the center excludes outlet artifacts. The measured velocity is the displacement of bacterial biomass. It differs physically from solvent velocity.

Three recordings at 390 µM determine the parameters of a uniform-density, steady Monod model. Its diffusion–uptake equation sets the concentration, and integrating the local growth rate from the symmetry plane gives the bacterial velocity. Equal-weight least squares estimates a maximal rate of 0.205 h⁻¹, a nutrient length scale of 2.91 µm and a half-saturation concentration of 9.68 µM. Omitting each training series in turn gives 0.200–0.208 h⁻¹, 2.80–3.07 µm and 8.63–10.75 µM. The authors reported 0.26 h⁻¹, 3.78 µm and 19.9 µM with a different fitting protocol including series-specific centers and central concentrations. Our boundary values and midlines stay fixed across series.

The fit uses a double-precision one-dimensional reference. For the scored velocities, the native CPU signal-grid backend independently evolves an initially uniform field with backward Euler and lagged Monod loss to stationarity at each feed. Maximum disagreement between the two velocity profiles is 0.0013 µm/h. The model's per-recording RMSE is 0.068–0.120 µm/h at 390 µM, 0.201–0.239 at 48.75 µM, 0.070–0.104 at 97.5 µM, and 0.203–0.449 at 585 µM. At 28 µm the model underpredicts the lowest-feed measurements and overpredicts the highest-feed measurements. [Channel data, native checks and fit](evidence/hornung-channel.json)

**Chamber.** The same fitted coefficients drive a 2D quasi-steady diffusion and uptake field (SciPy) coupled to native mobile, growing and dividing rods. Nutrient enters through two 10 µm openings in an approximately 50 × 60 µm cavity measured from Fig. 1c. Each rod distributes uptake over quadrature points on its cylindrical projection and both end caps. Bilinear weights conserve its projected area on the grid. The same weights average the local Monod activity that drives its elongation. The calculation assumes equal diffusivity in the free medium and colony, a 0.43 µm radius, equal division and no load-induced inhibition. The chamber data supply first-frame colony coordinates and areas. We estimate founder counts from area and use seeded orientations. This leaves uncertainty in the initial number of rods and their arrangement.

Each preprocessed TIFF supplies its own spatial resolution and roughly 30-minute acquisition interval. First-frame landmarks register visible walls or centerline openings. When a crop lacks a landmark along an axis, we center it on that axis. Segmentation uses dark local contrast, removes stationary background features, follows components from first-frame colonies, closes small gaps and fills holes. Measured and simulated footprints share the observable crop and a 1 µm wall exclusion. Native capsules are rasterized at 0.20 µm. The original paper aligned simulations to the last observed area. Here the first image fixes time zero and all remaining frames contribute to each movie's area RMSE. Movie-level errors include initialization, registration and image analysis as well as model error. [Per-movie trajectories](evidence/hornung-chamber.json) · [Threshold and refinement checks](evidence/hornung-checks.json)

![Bacterial displacement in the channel and absolute-time footprint predictions in the chamber](evidence/hornung-transfer.png)

| Chamber feed | Movies | Median per-movie area RMSE (µm²) | Final simulated area as a fraction of measured area |
| ---: | ---: | ---: | ---: |
| 195 µM | 7 | 142 | 0.77–1.37 |
| 19.5 µM | 3 | 292 | 0.41–0.44 |

The higher-feed movies show errors in both directions. The largest error is in movie 032, where the simulation fills nearly the whole observable chamber and reaches 2,784 µm² against 2,035 µm² measured. At 19.5 µM the model consistently grows too slowly. All three experiments reach 500 µm² within 28–42.5 h, and none of their simulations reaches it during the approximately 49.5 h recording. Thus the channel coefficients recover the broad ordering by nutrient level, while a quantitative prediction of low-feed spreading remains open.

In one movie at each feed we separately halved the time step from 7.5 to 3.75 min and the nutrient-grid spacing from 2 to 1 µm. For movie 009 the reference, smaller-step and finer-grid final areas were 1,714, 1,722 and 1,753 µm². For movie 165 they were 241, 240 and 242 µm². Changing the image contrast threshold from 0.25 to 0.20 or 0.30 of the initial colony dark contrast changed final measured area by less than 1% in both movies. These checks support the low-feed discrepancy. They leave founder physiology, transport under the observed packing, initialization and geometric registration as possible explanations.

The red contours show our measured masks in the first, middle and last frame of each movie. These are derived excerpts of the microscopy data by Hornung et al., licensed under CC BY 4.0. [Footprint overlays](evidence/hornung-footprints.png) · [Original data and license](https://zenodo.org/records/998797)

## What the comparisons establish

The division measurements favor birth-conditioned addition over an absolute size threshold in each medium. The glucose sweep supports a concentration-dependent growth depth. The separate 800 µM recordings show that a model favored on the sweep can lose to a simpler model in another inoculation. The PCA experiment tests the harder question of transferring parameters to a new geometry on an absolute clock. These datasets constrain combinations of parameters. Independent cell widths, inoculum packing and local nutrient or uptake measurements would help distinguish delivery from cellular response. Absolute contact pressure, individual wall forces, resolved solvent velocities and GPU equivalence are outside the experimental endpoints assessed here.

## Running the studies

From the repository root, use the project's supported Python 3.12 toolchain, curl and a CPU build. The two Hornung source archives occupy 5.34 GB together (decimal). Inputs are verified against pinned digests before analysis. The Jun and Dal Co drivers need only the regular package dependencies. The Hornung and plotting commands also need the pinned analysis packages. Set the thread count for reproducibility. [Input sources and checksums](inputs.py) · [Analysis dependencies](requirements.txt)

```sh
uv sync --frozen --group dev
uv pip install --python .venv/bin/python -r experiments/reproduction/requirements.txt
export MICROSIMULATOR_NUM_THREADS=2
export OPENBLAS_NUM_THREADS=1
export MPLBACKEND=Agg
study=experiments/reproduction
data=build/reproduction
results=build/reproduction/results
mkdir -p "$results"
.venv/bin/python "$study/inputs.py" "$data" jun dal-co hornung
.venv/bin/python "$study/mother_machine.py" "$data" "$results/mother-machine.json"
.venv/bin/python "$study/dal_co.py" "$data" "$results/dal-co.json"
.venv/bin/python "$study/hornung_channel.py" "$data" "$results/hornung-channel.json"
.venv/bin/python "$study/hornung_chamber.py" "$data" "$results/hornung-channel.json" "$results/hornung-chamber.json"
.venv/bin/python "$study/hornung_checks.py" "$data" "$results"
.venv/bin/python "$study/figures.py" "$results"
.venv/bin/pytest -q experiments/reproduction
```

These studies use the CPU backend at simulator base revision `d83c780ebe3ab1edfac14039a2ad0ffbb904bdd4`. Evidence files contain JSON numbers in the units identified in their keys and study descriptions. Raw downloads and intermediate builds belong under the ignored build directory.

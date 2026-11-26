# Transfer of PCA growth physiology across devices and studies

Three comparisons share the same frozen coefficients from the three 390 µM training recordings in Hornung et al. The maximal biochemical-volume growth rate is 0.20471 h⁻¹, the half-saturation concentration is 9.6794 µM and the nutrient length scale is 2.9143 µm. The original measurements, fit, legacy chamber trajectories and optical calibration remain in the parent evidence directory. [Training evidence](evidence/hornung-channel.json) · [Scoring protocol](evidence/predictive/hornung-protocol.md) · [Experimental archive](https://doi.org/10.5281/zenodo.998797)

**Independent physiology.** Lindemann et al. measured growth in a second device with the same organism and sole carbon source. Their Fig. 5 gives population growth rates derived from generation-time distributions. Black circles are experimental means. Fig. 6 identifies the independent replicate concentrations. The colored curves attributed to Hornung are excluded. We digitized marker centers against two axis ticks in the checksum-verified original image. Two pixels correspond to 0.0021 h⁻¹. The authors report substantial gradients at and below 0.05 mM. The primary uniform-feed comparison therefore uses 13 means from 0.1 through 100 mM. Zero marks indicate inactivity over the acquisition window. The 30 mM mean pools growing and inactive runs. The data do not identify an individual live-cell growth curve in that regime. [Original study, Figs. 5–6 and methods](https://doi.org/10.1039/C9RA02454A) · [Original figure](https://pmc-oa-opendata.s3.amazonaws.com/PMC9064036.1/c9ra02454a-f5.jpg)

The native well-mixed simulation starts a single rod in a 1 µL reservoir at the specified feed and follows its pole length for six minutes. Doubling time is calculated as log(2) divided by the population growth rate. The native rates give **0.1274 h⁻¹ RMSE** across the 13 concentrations. On the three concentrations inside the original channel feed range, the descriptive RMSE is 0.0375 h⁻¹. At 6 mM the frozen model predicts 0.204 h⁻¹ (3.39 h doubling), while the paper reports 0.40 ± 0.04 h⁻¹ (about 1.73 h). The same model predicts sustained growth at 50 and 100 mM. Both cultures were inactive in the experiment. The leave-one-training-recording susceptibility in the evidence measures fit sensitivity. It does not estimate biological variation in the new study. [Independent dose response](evidence/predictive/lindemann-transfer.json)

**Chamber founders.** Each first image is processed with the archived contrast-based segmentation at 0.20, 0.25 and 0.30. Within each connected component the deterministic fit compares candidate rods of radius 0.43 µm at twelve orientations and five lengths. It selects rods by reduction in pixel mismatches, rejects rods outside the chamber and rejects exact geometric intersections with accepted rods. The first-frame fits at 0.25 contain one to nine rods, with zero overlap and intersection-over-union of 0.58–0.78. These are image-constrained initial conditions. Internal cell boundaries remain uncertain, especially in touching clusters. In movie 009 the resolved rod accounts for only 58% of the mask. Holding the earlier field model fixed and replacing its row-placed founders raises median movie area RMSE from 142 to 226 µm² at 195 µM and from 292 to 301 µm² at 19.5 µM. Correcting founder overlap alone does not recover the low-feed trajectories. [Initial rods and optical sensitivity](evidence/predictive/hornung-founders.json) · [Founder-only ablation](evidence/predictive/hornung-founder-ablation.json)

Across all 20 alternative founder simulations, the largest effect of a 20% contrast change occurs in movie 025. The higher threshold resolves three founders instead of two and changes its area RMSE from 271.9 to 202.2 µm² under the original field model. In the low-feed movies the span of RMSE across all three thresholds is 0.0, 1.3 and 10.9 µm², respectively. This perturbation cannot account for the low-feed discrepancy. [First-frame contrast trajectory sensitivity](evidence/predictive/hornung-founder-sensitivity.json)

**Native chamber model.** The growth and uptake calculation uses the engine's nutrient reservation, biomass growth, mechanical step and settlement on the selected backend. The nutrient grid is a 50 × 60 × 1 µm chamber. The finite-volume flux at each site adjacent to either 10 µm opening is 2D(cfeed − c)/h², implemented through the native implicit affine reaction. All other exterior faces have zero flux. Mechanical outlet channels extend past those openings. Growth and uptake share the actual volume increase at fixed radius. The division thresholds and random seed follow the frozen control. Projected area is measured at the original timestamps with the original crop and rasterization.

The channel fit only determines the ratio between diffusion and the volumetric uptake capacity. At full projected coverage a reference rod with centerline 1.4 µm occupies a biochemical volume fraction φ = πr²(L+2r)/[(2rL+πr²) × depth]. With D = 500 µm²/s, the chamber uses effective yield Y = µmax φ λ²/(D K) = 7.34 × 10⁻⁸ µm³/(µM µm³). This combines the channel fit with an assumed diffusivity and packing fraction. The physical sensitivity run uses 280 µm²/s for aqueous PCA, cited by Lindemann, and scales the implied yield consistently. [Lindemann §3.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC9064036/)

**Numerical checks.** For the 12 channel recordings the largest native discrepancy from the double-precision stationary reference across four feeds and 28 axial positions was 0.00127 µm/h on CPU and 0.00115 µm/h on Metal. CPU and Metal agree with each other within 0.00012 µm/h. In the independent well-mixed study they agree within 5.2 × 10⁻⁷ h⁻¹. [CPU channel](evidence/predictive/hornung-channel-cpu.json) · [Metal channel](evidence/predictive/hornung-channel-metal.json) · [Independent Metal check](evidence/predictive/lindemann-transfer-metal.json)

The two native backends advanced the first-frame scenes of movies 009 and 165 through 1, 5, 60 and 450 seconds. At 195 µM the measured pole-growth rates ranged from 0.1931 to 0.1938 h⁻¹. At 19.5 µM they ranged from 0.1239 to 0.1279 h⁻¹. These are different transient intervals from the same initially uniform field. CPU and Metal rates differed by at most 3.5 × 10⁻⁷ h⁻¹. The 2 µm grid selected the direct banded solver for every probe. Each step took 0.24–0.32 ms on CPU and 56–85 ms on Metal. The previous Jacobi implementation needed 1,193–5,189 CPU sweeps and 0.33–1.61 s on these same probes. The two sets of illustrative timings were collected while other validations ran. [CPU first-step checks](evidence/predictive/hornung-probe-cpu.json) · [Metal first-step checks](evidence/predictive/hornung-probe-metal.json) · [Matched comparison with the earlier native solver](evidence/predictive/hornung-solver-comparison.json)

For movies 009 and 165, the first four hours were simulated on both devices with half the timestep, a finer 1⅔ µm grid, and PCA diffusivity set to 280 µm²/s with the implied yield scaled accordingly. Each perturbation yielded the same area at the 0.2 µm raster resolution across these early frames. A separate 1 µm CPU refinement exceeds the direct-solver workload threshold and uses the general iterative grid path. Early agreement leaves long-horizon discretization error open. The complete Metal trajectories for 009 and 165 span 39.5 and 49.5 h. Their RMSEs were 272.63 and 208.53 µm², versus 274.10 and 208.49 on CPU. The maximum area difference at any frame was 11.8 and 1.0 µm². Full Metal runtimes were 36.1 and 26.1 s. [CPU refinements](evidence/predictive/hornung-refinement.json) · [Metal trajectories and refinements](evidence/predictive/hornung-metal-crosscheck.json)

## Absolute-time chamber predictions

| Feed | Movies | Historical median area RMSE (µm²) | New native median area RMSE (µm²) | Native final area / observed |
| ---: | ---: | ---: | ---: | ---: |
| 19.5 µM | 3 | 291.6 | 302.1 | 0.390–0.435 |
| 195 µM | 7 | 142.2 | 221.1 | 0.683–1.368 |

The full CPU simulations cover all 795 recorded frames. Each movie contributes one RMSE. Movies from the same recording series can share chip or batch effects. At 16 h all three low-feed movies spread to about three times the native footprint. The experiments reach 500 µm² at 28.0–42.5 h. Every simulation remained below that area at the last image (~49.5 h). At 195 µM the direction of error varies by recording. An independent implementation of conservative native coupling and image-constrained founders therefore leaves a substantial transfer error for sparse, low-feed colonies. Neither the 390 µM training channel nor these movies separately determine diffusivity, biochemical volume yield, the single-cell uptake distribution or growth inhibition. The ten banded CPU runs took 1.06–118.65 s per movie and 178 s in aggregate under concurrent workloads. The earlier Jacobi runs took 1,458 s in aggregate. Changing the numerical solver changed each movie RMSE by at most 2.38 µm². [Per-movie native trajectories](evidence/predictive/hornung-chamber-cpu.json) · [Movie-level comparison](evidence/predictive/hornung-transfer.json)

## When does the low-feed chamber error appear?

We compared the first nine exposures (about four hours) in all ten chamber movies. At the original contrast threshold, the measured areas reproduce the scored archive in every frame. A second pass at contrasts 0.20 and 0.30 checks sensitivity. The simulated rods were rasterized at the measured binned-image spacing and cropped to the same visible chamber region. Each entry below is the area at four hours divided by its own first-frame area, so initial differences in absolute footprint do not set the comparison.

| Movie at 19.5 µM | Observed fold increase, three thresholds | Native fold increase |
| --- | ---: | ---: |
| 165 | 1.91–1.94 | 1.82 |
| 184 | 1.98–2.00 | 1.63 |
| 214 | 2.14–2.17 | 1.58 |

The low-feed area deficit is already visible by four hours in all three movies. The colony-outline segmentation merges touching cells. Across the nine frames and three thresholds, no observed rod-shaped component survived the three-frame tracking criterion. The archived counts of these components and their slopes show which measurements that method can support. We therefore inspected original camera pixels for an individual-cell check. [CPU frame data](evidence/predictive/hornung-early-cpu.json) · [Metal frame data](evidence/predictive/hornung-early-metal.json)

In movie 165 we visually counted two founders, three cells at 1 h and four at 3 h. The figure marks the lower founder through its last intact exposure at 2.5 h. At each frame a manually located centerline guide brackets both poles. We interpolate the two crossings of its raw intensity profile at 35%, 50% and 65% between the 10th and 90th percentile intensities on that guide. Fitting log pole length against time gives 0.093–0.101 h⁻¹ across thresholds, with 0.097 h⁻¹ at half contrast. The two native seed-42 founders elongated at 0.131 h⁻¹ over the same interval. Across seeds 42–54 the native third cell first appeared at 1.5–4 h, and four of thirteen runs reached four cells by 4 h. CPU and Metal agreed on each recorded count. One visually traced rod gives a check on the direction of error in that cell. It cannot establish the population elongation rate. The model’s initial rod sizes and remaining length to first division are plausible sources of the delay. A global growth-rate increase would worsen the measured elongation error for this founder.

![First nine exposures of Hornung movie 165 with visible counts and pole measurements for the lower founder before division.](evidence/predictive/hornung-165-poles.png)

Image crops and annotations derived from Hornung et al.’s phase-contrast TIFF, licensed under CC BY 4.0. The scale bar is 1 µm. The evidence records the measured pole coordinates and native founder lengths for inspection. [Original movies and license](https://zenodo.org/records/998797)

## Reproduce

Install the experiment dependencies from the reproduction README and run the following from the worktree root. DATA contains the original checksummed Hornung archives. The output directories in these commands already exist in the repository.

```sh
study=experiments/reproduction
evidence=$study/evidence
python $study/hornung_founders.py "$DATA" $evidence/predictive/hornung-founders.json
python $study/hornung_predictive.py channel $evidence/predictive/hornung-channel-cpu.json
python $study/hornung_predictive.py chamber $evidence/predictive/hornung-chamber-cpu.json
python $study/hornung_results.py $evidence $evidence/predictive/hornung-transfer.json
python $study/hornung_predictive.py founder-ablation $evidence/predictive/hornung-founder-ablation.json
python $study/hornung_predictive.py probe $evidence/predictive/hornung-probe-cpu.json --series 009 165
curl -fsSL https://pmc-oa-opendata.s3.amazonaws.com/PMC9064036.1/c9ra02454a-f5.jpg -o "$DATA/lindemann-fig5.jpg"
python $study/lindemann.py "$DATA/lindemann-fig5.jpg" $evidence/hornung-channel.json $evidence/predictive/lindemann-transfer.json
```

Use `--backend metal` or `--backend cuda` and `--device-index N` for a specific native device. The channel runner reuses the archived profiles from the original 1,348 PIV pairs. Running `hornung_channel.py` rebuilds them from the original images and fields. For sensitivity, run the chamber with `--series 009 165 --max-frames 9` and one of `--steps-per-frame 8`, `--spacing 1.6666666666666667`, or `--diffusivity 280`. The additional `--spacing 1` CPU run checks the general iterative grid. The output file records counts, predicted areas, elapsed time and comparison against the same frames of the historical control.

To repeat the optical sensitivity, run the founder ablation at both `--contrast 0.20` and `--contrast 0.30` against the same measured trajectories. Only the initial condition changes.

The early comparison accepts the checksummed original chamber archive and runs all ten movies. The optional figure shows the nine annotated microscope exposures.

```sh
python experiments/reproduction/hornung_early.py build/reproduction build/hornung-early-cpu.json --backend cpu --founder-figure build/hornung-165-poles.png
```

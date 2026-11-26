# Glucose-dependent growth and confinement

Dal Co et al. measured growth versus depth in a 60 × 40 × 0.76 µm chamber. Compare profile predictions with the 500 and 800 µM calibration feeds, the two reserved feeds and the three separately inoculated WT channels at 800 µM. The original branch already scored those channels. They test transfer across acquisitions retrospectively. [Experimental dataset](https://doi.org/10.5683/SP2/CBVYXB) · [Protocol](evidence/predictive/dal-co-protocol.md) · [Machine-readable results](evidence/predictive/dal-co.json)

The importer joins chamber IDs, acquisition IDs and pixel labels across mean, count and SEM tables. At each depth it weights chamber means by their observed cell counts and reconstructs the authors’ confidence intervals from their within-chamber variances. The published MATLAB helper calculates a strict-majority mask but applies an any-chamber mask. The strict-majority mask exactly reproduces the deposited Figure 2C values and missingness, including both confidence limits across all four feeds. The three WT acquisitions are processed independently. The 1,000 chamber-level bootstrap draws retain spatial correlations within a chamber. Their RMSE intervals quantify precision within an inoculation. [MATLAB helper](https://borealisdata.ca/api/access/datafile/75592) · [Figure 2C data](https://borealisdata.ca/api/access/datafile/75501)

The predictor uses the historical study's chamber geometry, cells, division and export rules, random seed, warmup and observation operator. The field spans the one-sided chamber, with a prescribed concentration at its open mouth and a reflecting wall at its blind end. A width-averaged grid and a grid with multiple bins across the width both use physical voxel volumes. Glucose diffusivity is specified in µm²/s and converted to µm²/h for integration. Growth rates are natural log slopes per hour. Each slope is a least-squares estimate from seven successive images spaced two minutes apart, requiring a stable identity. Native rods divide and are exported during the measurement.

Historical predictions include the original growth depth at 0.05/h and the profiles retained on a 1 µm grid. Linearly interpolating these archived predictions back to experimental pixel centers introduces a small smoothing difference. The calibration acquisition at 800 µM gives historical profile RMSE of 0.143/h using nutrient alone and 0.074/h adding load. On the three independent acquisitions the same forecasts score 0.079–0.101/h and 0.141–0.166/h respectively. The calibration and independent acquisitions favor different model classes even after reproducing the paper's weighting. The separate Yang assay directly observes the effect of confinement. [Independent physiology checks](evidence/predictive/dal-physiology.md)

## Native results

The CPU width-averaged runs below transfer the parameters trained by the historical benchmark into the native model. They use seed 42. The numerical results depend on the choice of observed endpoint.

| Feed (µM) | Experiment depth (µm) | Nutrient alone (µm) | Nutrient + load (µm) | Nutrient profile RMSE (/h) | Nutrient + load profile RMSE (/h) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 200 | 22.12 | 16.37 | 28.32 | 0.097 | 0.052 |
| 500 | 31.24 | 23.96 | 38.95 | 0.149 | 0.186 |
| 800 | 41.82 | 29.11 | 44.82 | 0.140 | 0.105 |
| 1,100 | 46.50 | 32.81 | 57.23 | 0.142 | 0.169 |

On the independent 800 µM acquisitions, nutrient alone scores 0.077–0.096/h and the coupled load model scores 0.169–0.200/h. Adding load improves the 800 µM calibration profile and worsens each independent profile at the same feed. Across all eight paired seed-42 feed/model combinations, the native CPU and physical Metal runs differ by at most 0.0051/h in RMS interior growth and 0.264 µm in crossing depth. Their maximum integrated absolute nutrient closure error is below 1.9 × 10⁻⁶ of uptake. Single-run wall times in the concurrently executed eight-case comparison were 5.6–17.2 s for CPU and 26.2–56.8 s for Metal. A repeat of the loaded 800 µM case under lower concurrent load took 2.13 s for CPU and 8.72 s for Metal. The loaded 800 µM crossing ranges from 43.24 to 46.27 µm over five CPU seeds. Changing the half-saturation constant over 1.4–4.0 µM changes the interior profile by at most 0.0034/h RMS. Halving yield and doubling diffusivity together changes it by 0.0030/h RMS. The sweep provides little leverage for separating those parameters. Changing dry mass density alone from 0.20 to 0.28 pg/µm³ moves the crossing from 44.82 to 39.67 µm.

Halving the timestep changes the loaded 800 µM crossing by 0.46 µm. Halving the depth spacing changes the interior profile by just 0.0030/h RMS but moves the deepest above-threshold estimate from 44.82 to 59.93 µm. Seven rear-wall pixels exceed the cutoff at the finer resolution, reaching 0.05255/h. The biological crossing is the furthest such pixel. It fails the 3.58 µm mesh-refinement limit even though the interior profile passes its 0.0374/h limit. The original 2D Jacobi solve missed the budget tolerance at 0.00162 of uptake. Repeating the same 30 × 10 width-resolved calculation with the direct banded solver reduces the error to 6.59 × 10⁻⁷ on CPU and 7.39 × 10⁻⁷ on Metal. The two processors give depths 44.03 and 45.28 µm respectively. About 35% of reserved glucose is returned during mechanical settlement. This numerical correction preserves nonnegativity and closes the 2D budget. The deepest-above-threshold observable remains sensitive to fine-scale rear-wall estimates. [Solver comparison](evidence/predictive/dal-transport-diagnostics.json) [Numerical and experimental scores](evidence/predictive/dal-co.json)

## Native calibration and transfer

We reran all nine combinations in the historical candidate grid at 500 and 800 µM and minimized mean profile RMSE across those two acquisitions. The native nutrient-only optimum remains D = 150 µm²/s, with mean training RMSE 0.1442/h. The native load model selects D = 150 µm²/s and a stall/drag ratio of 200, giving 0.1409/h. Both classes select the low edge of the historical diffusivity grid. For the recalibrated loaded model at 800 µM, halving the timestep or doubling the depth resolution changes the crossing by 0.53 µm, and the RMS difference between predicted interior profiles stays below 0.003/h. Both refinement gates pass. The loss difference is 0.0033/h. The coefficients were saved before the prediction stage and the prediction file includes their SHA-256 digest. [Training grid and frozen coefficients](evidence/predictive/dal-native-fit.json)

At 200 µM, the recalibrated loaded model predicts a 19.67 µm crossing versus 22.12 µm observed. At 1,100 µM it predicts 39.80 µm versus 46.50 µm observed. Relative to nutrient alone, loading reduces profile RMSE at the low feed (0.077 vs 0.097/h) and increases it at the high feed (0.170 vs 0.142/h). In all three independent 800 µM acquisitions the loaded model remains less accurate, with profile RMSE 0.165–0.197/h versus 0.077–0.096/h. Those acquisitions were scored in earlier work; the native reanalysis therefore provides a retrospective check. [Held-out native predictions](evidence/predictive/dal-native-transfer.json)

## Running the comparisons

From the project root with the experimental requirements installed, the following commands fetch and verify the observations, simulate one case, and score it with the stored historical predictions.

```sh
d=build/reproduction
p=experiments/reproduction
python "$p/inputs.py" "$d" dal-co
python "$p/predictive_dal_co.py" simulate "$d/800-load-cpu.json" --feed 800 --class nutrient_and_load --backend cpu
python "$p/predictive_dal_co.py" score "$d" "$d/dal-comparison.json" "$d/800-load-cpu.json"
python "$p/predictive_dal_co.py" suite "$d" "$d/native-comparison" --backend cpu
python "$p/predictive_dal_fit.py" fit "$d" "$d/native-fit" "$d/frozen-model.json" --workers 3
python "$p/predictive_dal_fit.py" predict "$d" "$d/native-predictions" "$d/frozen-model.json" --predictions "$d/transfer.json" --workers 3
python "$p/predictive_dal_physiology.py" "$d/yang.json" --study yang --backend cpu
python "$p/predictive_dal_physiology.py" "$d/smaluch.json" --study smaluch --backend cpu
```

Use the same flags for the second model class (`nutrient`), the other feeds (200, 500, 1,100 µM), and the Metal or CUDA backend. The `--device-index` option selects the hardware device. The base calculation has 30 depth bins, one bin across the width, and a two-minute timestep. For convergence repeat 800 µM with `--bins 60` and with `--dt-minutes 1`, changing one quantity at a time. Use `--width-bins 10` to resolve transverse concentration differences. Each run records its actual geometry, coefficients, budget, full native depth profile and elapsed time. The scoring command accepts multiple run paths.

## Numerical acceptance

For each native step the driver independently sums cell volume gain from each stable rod's old and accepted lengths, computes the field inventory change over fluid voxels, and integrates the inlet diffusive flux through the native lattice boundary. It tracks exported biomass separately across the full movie. A run is eligible for biological scoring only when both the integrated absolute nutrient closure error and the growth/export closure error are within one part in 10,000 of total uptake or growth, respectively. The concentration must stay between zero and the inlet value up to numerical rounding. The reservoir is the sole source and the chamber starts at the inlet concentration. The output records every rejected run with its measured error, and includes separate uncertainty estimates for the eligible observations.

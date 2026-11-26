# Lineage transfer across media and studies

A `BirthConditionedDivision` policy draws a target when a native rod is born. If the pole-to-pole birth length is (b), the expected increment is `mean_added + slope * (b - reference_birth)`. A mean-preserving lognormal multiplier supplies positive variation with the configured coefficient of variation. The zero-slope case is an adder. Each target is stored by native cell identity in the controller checkpoint. The controller removes parent targets and independently assigns targets to the actual daughters. The policy respects the minimum centerline length required for endpoint-preserving division. Outside a calibrated range a nonpositive conditional mean raises an error. Rate is specific biomass growth per minute.

For Taheri-Araghi et al., every medium is predicted from the six remaining media. Only the mean elongation rate from the held-out medium enters the model. This is a conditional transfer of size control. The variance estimates, slope and size calibration are learned entirely from the training media. The absolute-size control draws a uniform division size with the training coefficient of variation. The protocols for selecting, scoring and clustering observations are frozen alongside the results. [Protocol](evidence/predictive/lineage-protocol.md) · [Taheri-Araghi et al. and supplementary methods](https://jun.ucsd.edu/files/publications/Taheri-Araghi_CurrBiol_2014-print.pdf)

For Wang et al., the seven training media contain NCM3722 grown at 37 °C. The test data follow MG1655 old-pole mothers at 37 °C in LB. We use the TSB growth rate from the training archive as a proxy for LB. This makes the comparison a cross-strain and cross-medium prediction. Taheri-Araghi et al. also discussed earlier Wang observations, so the independent-record test evaluates a new simulation against previously unscored records from a known study. [Wang et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC2902570/) · [Archive provenance](https://jun.ucsd.edu/repository.php) · [Data notes](https://jun.ucsd.edu/files/mothermachine/note%20for%20the%20data.pdf)

The Wang archive marks the first frame after each division. The first marked length is the measured birth size. The frame immediately preceding the next division supplies the measured division size. The elapsed time between the flags gives generation time. One pixel spans 0.0645 µm and one acquisition interval spans one minute. Each complete cycle therefore has a last observed division length up to one frame before the unobserved event. The authors describe pole segmentation shifts of 1–2 pixels at the closed end. We retain old-pole mothers from all six acquisition dates, discard eight initial complete cycles per trajectory, exclude gaps and invalid measurements, and collapse identical copies of tracks in the archive. Wang et al.'s own steady-state analysis discarded ten generations. Date-level bootstrap intervals include variation between runs, with six sampling units.

On each simulated lineage the first daughter retains the parent's negative-axis endpoint. At constant radius and rate, pole length grows exponentially until its threshold is crossed. The driver advances the **selected native backend** to the first 0.25 min tick above target and checks the exported geometry against the policy before dividing. The independent lognormal cycle-rate and added-size draws, equal division, absence of intergenerational memory, and constant 0.35 µm radius are explicit assumptions. Prediction intervals from repeated lineages reflect simulation sampling variation with the fitted coefficients held fixed.

## Results

Across the seven leave-one-medium-out predictions, the mean absolute error in the added-versus-birth slope is **0.886** for the absolute threshold, **0.147** for an adder and **0.106** for birth-conditioned division. The conditioned slope falls inside the experimental field-bootstrap interval for one of seven media. None of the seven predictions captures all three experimental quantiles for birth size, added size, division size or generation time under the frozen criterion. The median birth-size errors span −0.31 to +0.31 µm and the median generation-time errors span −1.25 to +3.25 min. CPU and Metal agree across every policy and held-out medium to within 0.000005 µm for size quantiles and 0.0000007 for slopes. Generation-time quantiles coincide. [Native CPU results](evidence/predictive/lineage-cpu.json) · [Apple M4 Max results](evidence/predictive/lineage-metal.json)

The Wang archive yields **92,100 complete eligible cycles** from 957 distinct mother trajectories across six acquisition dates. We exclude 257 cycles with gaps or nonfinite measurements, 4,413 with nonpositive lengths or increments, and 141 with nonpositive fitted log-length slopes. Resampling dates gives a 95% measured slope interval of **−0.112 to +0.036**, which includes both the conditioned prediction and zero. The generating mechanism cannot be distinguished from a plain adder by this external slope alone. All three predicted medians of birth size, added size and generation time fall outside their experimental intervals. The birth-size upper decile is 4.67 µm predicted and 5.82 µm measured even as the model overpredicts median size. This narrower predicted spread also limits the interpretation of the median offset as a single size-scale error. [Wang CPU score](evidence/predictive/wang-cpu.json) · [Wang Metal score](evidence/predictive/wang-metal.json)

| Observable | Predicted | Measured |
| --- | ---: | ---: |
| Added-versus-birth slope | −0.038 | −0.049 |
| Median birth length (µm) | 4.00 | 3.49 |
| Median added length (µm) | 3.97 | 2.84 |
| Median division length (µm) | 8.00 | 6.41 |
| Median generation time (min) | 17.5 | 20.0 |

## Reproduce

Install the simulation and the reproduction requirements, then run from the repository root. The Wang scorer verifies the original archive SHA-256. It records the hash of the prediction file and has no fitting step. Change `--backend` to select a native backend. A requested backend must be available.

```sh
python experiments/reproduction/inputs.py build/reproduction jun
curl -fsSL 'https://jun.ucsd.edu/files/mothermachine/complete%20data%20Curr%20Biol%2020,%201099-1103%20(2010).zip' -o build/reproduction/wang.zip
python experiments/reproduction/mother_machine_transfer.py build/reproduction build/lineage-cpu.json --backend cpu
python experiments/reproduction/wang.py build/reproduction/wang.zip build/lineage-cpu.json build/wang-cpu.json
```

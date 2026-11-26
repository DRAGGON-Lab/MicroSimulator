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

## Sampling native lineages on Wang’s camera clock

We compared each native lineage with two measurements of the same divisions. The first uses native event lengths. The second takes one exposure per minute on a continuous clock with a seeded, uniformly distributed phase per lineage. Between division events the driver interpolates log pole length between the native endpoints. This follows the model’s constant within-cycle specific growth rate exactly up to native rounding. An exposure coincident with division sees the daughter. The experimental and simulated frames pass through the same routine for the first daughter length, last intact parent length, flag-to-flag duration, gaps and positive log-length slope. The Wang files contain subpixel lengths, so the scorer preserves fractional pixels. The camera comparison isolates sampling time. It does not model optical segmentation.

The table uses recorded cycles 9–40 within each mother’s track, counted before eligibility filtering. There are 26,965 eligible experimental cycles and 1,024 simulated cycles at seed 42. For the rate-matched diagnostic the mean within-cycle log-length slope from those experimental frames is 0.031108/min. The size-versus-rate relationship still comes from Taheri-Araghi’s seven media. Supplying this Wang rate is a retrospective conditional comparison.

| Cycles 9–40 | Wang frames | TSB proxy, camera | Wang rate, native events | Wang rate, camera |
| --- | ---: | ---: | ---: | ---: |
| Median birth (µm) | 3.232 | 4.086 | 3.233 | 3.285 |
| Median added (µm) | 2.777 | 3.721 | 3.197 | 3.053 |
| Median duration (min) | 21.0 | 18.0 | 22.25 | 22.0 |
| Upper birth decile (µm) | 4.717 | 4.768 | 3.768 | 3.832 |

Sampling reduced the added-length error from 0.420 to 0.276 µm. It moved the added-versus-birth slope from −0.039 to −0.088, against −0.041 measured. Event timing partly explains size errors and can also make an apparently accurate slope less accurate. [CPU measurements and predictions](evidence/predictive/wang-camera-cpu.json) · [Metal measurements and predictions](evidence/predictive/wang-camera-metal.json)

### Can measured division asymmetry explain the upper tail?

We paired the old-pole mother and young-pole daughter on the same flagged exposure in the same channel. We required exactly one flagged sister at that time, a preceding parent frame one minute earlier, positive lengths and a combined daughter length between 0.8 and 1.25 times the preceding parent length. This last screen removes gross tracking inconsistencies and can also exclude genuine extremes. We obtained 95,698 pairs across all ages. The share is old-pole length divided by the sum of the two newborn lengths. Each native daughter receives a diameter plus its share of the available cylindrical length, so the simulation converts a measured pole-length share to the appropriate native division fraction. [Authors’ description of the tracks and optical offsets](https://jun.ucsd.edu/files/mothermachine/note%20for%20the%20data.pdf)

For each of six acquisition dates, we used only the other five dates to estimate the mean early-cycle growth rate and partition shares. We compared equal partition, the age-group mean share and independent draws from the measured shares. The training pools cover recorded births 1–50 and 51–82. The test windows 9–40 and 51–82 each span 32 cycles. The held-out date supplies the comparison observations only. The dates were previously viewed in pooled analyses. These are retrospective tests of transfer within Wang’s experiment.

| Mean absolute error in upper birth decile across test dates (µm), seed 42 | Equal division | Mean share only | Measured shares |
| --- | ---: | ---: | ---: |
| Cycles 9–40 | 0.81 | 0.75 | 0.65 |
| Cycles 51–82 | 1.61 | 1.45 | 1.21 |

Measured shares improved the late upper decile on six of six dates, and the early upper decile on five. The early median birth error rose from 0.13 to 0.18 µm. The ordering of all three models by upper-decile error held for seeds 42, 142 and 242. The maximum CPU–Metal difference in held-out size quantiles at seed 42 was 0.000012 µm or less. Acquisition dates, shared optics and survival to later generations limit generalization. The mean old-pole training share was only 0.506–0.508 early and 0.511–0.513 late. A systematic pole offset of one or two camera pixels can affect estimates this close to one half. The result supports measuring partition variability and testing it in other experiments before adopting a species-wide default.

## Reproduce

Install the simulation and the reproduction requirements, then run from the repository root. The Wang scorer verifies the original archive SHA-256. It records the hash of the prediction file and has no fitting step. Change `--backend` to select a native backend. A requested backend must be available.

```sh
python experiments/reproduction/inputs.py build/reproduction jun
curl -fsSL 'https://jun.ucsd.edu/files/mothermachine/complete%20data%20Curr%20Biol%2020,%201099-1103%20(2010).zip' -o build/reproduction/wang.zip
python experiments/reproduction/mother_machine_transfer.py build/reproduction build/lineage-cpu.json --backend cpu
python experiments/reproduction/wang.py build/reproduction/wang.zip build/lineage-cpu.json build/wang-cpu.json
```
The matched camera and leave-one-date-out comparisons share one entry point. Run once per backend with the same source archives.

```sh
python experiments/reproduction/wang_camera.py build/reproduction build/wang-camera-cpu.json --backend cpu
```

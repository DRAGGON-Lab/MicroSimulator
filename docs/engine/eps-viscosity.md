# Viscosity from mobile EPS

On the experimental CPU backend, one coated signal can change the viscosity of the fluid. Pass a function of **mobile polymer concentration in µM** to `with_viscosity`. Its result is a dimensionless multiplier of the solvent viscosity. A value of 2 doubles the viscosity at that location. Material on a cell or wall contributes only after it returns to the mobile pool.

## A model in molecule units

This example sets the initial mobile concentration to 0.5 µM. Each producer adds 20 chains per unit of model time to its coating. The production and surface parameters illustrate the units and have no experimental calibration.

```python
import microsimulator as ms

per_um = ms.viscosity.MOLECULES_PER_UM3_PER_MICROMOLAR
eps = (
    ms.Signal("EPS")
    .with_coating(
        density=1000,          # chains per µm³ of hydrated coating
        half_density=30,       # chains per µm²
        decay_rate=0.1,
        adsorption=ms.Adsorption(
            binding_rate=0.1,
            release_rate=0.5,
            saturation_density=300,  # chains per µm²
        ),
    )
    .with_viscosity(ms.viscosity.xanthan_jaafar_dilute)
)
producer = ms.Strain("producer").secretes(eps, 20)
device = (
    ms.Layout(boxes=[((0, 0, 0), (10, 10, 2))], size=(10, 10))
    .carrying(eps, ms.Medium(diffusion=0.1, initial=0.5 * per_um))
    .resolved_at((1, 1, 1))
)
model = (
    ms.Model.builder("mobile EPS")
    .on(ms.cpu(experimental_eps=True))
    .inside(device)
    .inoculate(producer, [ms.Founder(position=(5, 5, 1))])
    .build()
)
model.step(0.01)
micromolar = model.field(eps) / per_um
```

In the [flowing trap](../../examples/microfluidic_trap_eps.py) the illustrative linear expression `.with_viscosity(1 + 300 * mobile_eps)` uses a slope of 300 per µM. This is equivalent to the Python callable `.with_viscosity(lambda c: 1 + 300 * c)`. When adopting a molecular calibration for an existing model, convert its initial, inlet and outlet concentrations, production rates, coating density, surface densities and amounts together. Changing only the viscosity function does not establish a molecule count for an arbitrary amount unit.

### From chain counts to µM

One molecule means one polymer chain. The continuous transport and exchange solvers can carry fractional numbers of chains. A voxel with $N$ mobile chains and storage volume $V$ in µm³ has a field level $q=N/V$. The viscosity evaluator uses

$$
c_{\mu M}=\frac{q}{602.214076},\qquad
602.214076=6.02214076\times10^{23}\times10^{-6}\times10^{-15}.
$$

The factors convert from mol to molecules, µM to mol/L, and µm³ to L. One µM therefore gives 602.214076 chains per µm³. Production still uses amount per model time. The [signal grid](transport.md) uses the full geometric volume of a fluid voxel in this CPU path. Solid sites are excluded. The flow feedback volume fraction does not subtract a cell's volume from solute storage. Applying that correction only in the viscosity calculation would give the same signal two different concentrations.

### A custom law

A symbolic function runs once when the model is declared. Use arithmetic and expression operations such as `ms.exp`, `ms.log` and `ms.select`. The CPU compiles the resulting expression and uses it for every flow site and cell contact. The only input is this signal's mobile concentration.

```python
def relative_viscosity(c: ms.Expr) -> ms.Expr:
    return 1 + 4 * c**2

eps = eps.with_viscosity(relative_viscosity)
```

At 0.5 µM the example returns 2. For an ordinary numerical Python function, choose concentrations at which to sample it. The following law is an illustration with a chosen range of 0 to 1 µM.

```python
import math

law = ms.viscosity.interpolate(math.exp, [0, 0.25, 0.5, 0.75, 1])
eps = eps.with_viscosity(law)
```

Use the returned signal when building the strain and device. A new declaration replaces the previous law on that copy. Sampling calls the supplied function at the knots once. Between knots the model uses a cubic Hermite interpolant of the log ratio. Check the approximation between knots and add samples where needed. Model documents and checkpoints store the [expression](../../spec/v1alpha1/model.md#expressions), so loading one requires no Python callback or SciPy. The desktop source editor can express the saved law as `with_viscosity(law=...)`. Author Python functions and preset calls in the Python SDK.

### Numerical checks

The CPU checks the law at zero when building or loading a model and requires a ratio of exactly 1 there. At every evaluation, each intermediate value must be finite in single precision and the final ratio must be at least 1. Presets and sampled laws also reject concentrations above their upper bound.

Both branches of `ms.select` are evaluated. For a law that rises logarithmically above 1 µM, use `1 + ms.log(ms.select(c > 1, c, 1))`. This gives the logarithm a positive input even at zero. Writing `ms.select(c > 1, 1 + ms.log(c), 1)` would evaluate `log(0)` during the initial check and fail. Errors identify the operation and the concentration in µM.

The solver uses $\mu_f r(c)$ for drag and adds $12[r(c)-1]/H^2$ to solvent-normalized resistance in the [shallow flow solver](flow.md#shallow-flow). The multiplier depends on concentration alone. The resolved flow solver and GPU backends do not support these laws.

## Calibration and assumptions

The presets approximate **zero-shear xanthan viscosity**. The reported plateaus come from fits to shear measurements. A flowing channel may have lower apparent viscosity from shear thinning. Cell-associated EPS, polymer mixtures and other solvents may have different rheology. Changing the reference fluid scales the predicted viscosities proportionally, an additional modeling assumption.

| Function in `ms.viscosity` | First positive point to upper bound (µM) | Method | Largest relative discrepancy at reported points |
| --- | ---: | --- | ---: |
| `xanthan_jaafar_dilute` | 0.1 to 1 | Shifted exponential, seven points | 21.71% |
| `xanthan_jaafar` | 0.1 to 7.5 | Log-PCHIP, thirteen points | Interpolates the fitted plateaus |
| `xanthan_mrokowska` | 0.25 to 1.4 | Shifted exponential, six points | 21.20% |

All three curves include an assumed solvent point of 0.001 Pa·s at zero concentration. The segment below the first positive point relies on this assumption. The discrepancies describe the fit and give no experimental confidence interval.

![Water-anchored exponentials compared with the measured xanthan plateaus and the Jaafar spline](../assets/eps-viscosity.png)

The orange curves show a separate exponential fit for each range. The full-range exponential on the right misses several Jaafar plateaus by large margins, so the full-range preset uses the green spline. The horizontal axis shows the source mass concentrations in g/L.

### Converting the literature data

For mass concentration $w$ in g/L and number-average chain molar mass $M_n$ in g/mol, $c_{\mu M}=10^6 w/M_n$. We assume **$M_n=10^6$ g/mol** for both samples, making the numerical values in g/L and µM equal. This assumption enters only when mapping experimental concentrations to calibration knots. The chain-count conversion in the engine uses Avogadro's constant independently of molar mass.

- [Japper-Jaafar et al. (2010), Table 1](https://doi.org/10.1016/j.jnnfm.2010.07.001) reports Carreau–Yasuda plateaus in tap water at 20 °C. The authors report a supplier value above one million g/mol for Kelco xanthan. The precise number average is unknown. Assuming solution density 1 kg/L, multiply the numerical weight percentage by 10 to get g/L. For example, 0.05 wt% gives 0.5 g/L, hence 0.5 µM under our assumption. The full table is transcribed in [viscosity.py](../../python/src/microsimulator/viscosity.py).
- [Mrokowska and Krztoń-Maziopa (2019), supplementary Table T1](https://doi.org/10.1038/s41598-019-44233-z) reports Cross plateaus in distilled water at 21 °C. The paper gives no chain molar mass for its commercial powder. Concentrations in g/L were 0.25, 0.5, 0.75, 1, 1.25 and 1.4. Corresponding plateaus in Pa·s were 0.173, 0.381, 0.708, 1.276, 3.383 and 5.216.

The two studies remain separate because their viscosities at the same mass concentration differ substantially. If a better chain mass is available for the same sample, rescale the concentration axis. A different polymer or chain-length distribution may require new rheological measurements.

### Reproducing the fits

Divide each plateau by 0.001 Pa·s to obtain $r_i$. Fit $r(c)=1+A[\exp(Bc)-1]$ by minimizing $\max_i |r(c_i)/r_i-1|$ for positive $A,B$. For fixed $B$, each point bounds $A$ between $[(1\pm\epsilon)r_i-1]/[\exp(Bc_i)-1]$. Find the smallest tolerance giving overlapping intervals, then minimize it over $B$. The dilute Jaafar fit gives $(A,B)=(1.65790348,5.10942076)$ and the Mrokowska fit gives $(176.174418,2.27960855)$ with $B$ in inverse µM.

For the full Jaafar series, add $(0,1)$ and interpolate $\log r_i$ against linear concentration using shape-preserving piecewise cubic Hermite interpolation (PCHIP). Exponentiate the interpolated value. Holding out each of the eleven interior positive concentrations in turn, keeping both positive endpoints and water, gave a mean absolute relative prediction error of 21.9%. This is an internal check on interpolation. Validation in a particular device requires independent concentration and viscosity measurements.

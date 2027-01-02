# Extracellular matrix on the CPU

**Experimental implementation.** Use `ms.cpu(experimental_eps=True)` for a model builder or a checkpoint restore. When a Python script receives a context, set the flag on `ms.ModelContext`. Standard validation stays strict under [ADR 0042](decisions/0042-well-posed-models.md). A saved model cannot grant permission. Protein adhesion still requires its own opt-in when both mechanisms are used.

## Rationale and evidence

A cell can carry polymer, leave some behind, and encounter material released by another cell. The questions here are how much polymer stays on the producer, how long a trail persists, and whether a later cell can attach. One named EPS material owns the amounts in each state. See [EPS transfer and the closed-chamber check](../engine/eps-transfer.md) for the optional contact and fragment rules.

**Production → cell coating ⇄ mobile EPS ⇄ wall deposit**

**Optional transfers from the coating → wall deposit or shed fragment**

- [Ma et al. (2009)](https://doi.org/10.1371/journal.ppat.1000354) visualized cell-associated Psl and material retained on a substrate after release. [Zhao et al. (2013)](https://www.nature.com/articles/nature12155) observed Psl trails that influenced subsequent cell traffic. These observations motivate a coating and a persistent wall record. The default route goes through the liquid. An optional direct route deposits coating over a swept contact footprint. Trail following is not prescribed.
- [Kreft and Wimpenny (2001)](https://pubmed.ncbi.nlm.nih.gov/11381959/) explored growth-dependent and growth-independent EPS production. The example uses biomass-proportional production so a cell can secrete while its volume stays constant. [Langmuir kinetics](https://pmc.ncbi.nlm.nih.gov/articles/PMC5324968/) motivate reversible uptake with finite surface capacity. Molecular adsorption transfers material. A mechanical bond carries load and transfers no material.
- The leading dilute term of the [Huggins relation](https://goldbook.iupac.org/terms/view/H02869) motivates a local increase in solvent viscosity. [Bell (1978)](https://pubmed.ncbi.nlm.nih.gov/347575/) motivates force-sensitive bond dissociation. Both are approximations. The coverage response, partner rules, shared decay rate and combination of direct and trail capture are modeling choices. The example parameters have no polymer-specific experimental calibration.

The model leaves sorting to transport and mechanics. It prescribes no phase separation, lineage exclusion or direct growth penalty.

## Run the examples

### Inspect the microfluidic trap in the desktop app

Launch the desktop app from the repository root with `MICROSIMULATOR_EXPERIMENTAL_EPS=1 pnpm desktop:dev`. Select CPU and paste [the EPS trap](../../examples/microfluidic_trap_eps.py) into the Python editor. Set the seed to 42 and the time step to 0.02. In Display, select **EPS** for the signal slice and **Streamlines** for fluid flow. Pause around step 400 (eight simulated minutes). The color scale shows mobile concentration. To inspect the coating, wall deposits and occupied links, save a checkpoint and read it in Python.

```python
import microsimulator as ms

model = ms.Model.load("trap.json", ms.cpu(experimental_eps=True))
state = model.matrix_state(ms.Signal("EPS"))
print(sum(state["bound_amount"]), state["mobile_amount"], sum(state["wall_amount"]))
print(sum(b.count for b in model.cell_bonds()), sum(link.count for link in model.links()))
```

The trap keeps the nutrient supply and geometry of the adhesin example. Production is proportional to biomass. The common first-order decay rate is 0.1 per minute. The wall capture range of 0.35 µm spans the 0.25 µm gap between a centered founder and the floor or ceiling. The transport, viscosity and adhesion parameters are illustrative.

### Compare matching coatings and deposition

From the repository root with the rebuilt Python extension, run `python docs/development/examples/eps_same_coating.py` to print amounts in all three pools and occupied link counts over four minutes. The [four-cell example](../../examples/eps_same_coating.py) exercises selective adhesion in flow. The [trail example](../../examples/eps_trail.py) isolates wall deposition with mechanical capture switched off.

```python
import microsimulator as ms

context = ms.ModelContext(ms.BackendKind.CPU, 0, seed=42, experimental_eps=True)
model, _ = ms.build_model("examples/eps_trail.py", context)
model.run(steps=150, dt=0.05)
eps = ms.Signal("EPS")
state = model.matrix_state(eps)
print(model.cell_count, sum(state["wall_amount"]), state["mobile_amount"])
```

The moving cell leaves the channel at the removal threshold. Its coat leaves with it. Deposits remain on the wall and can release EPS back into the fluid.

| Readout | Interpretation |
|---|---|
| `model.field(eps)` | Mobile concentration in the existing signal grid. |
| `bound_amount`, `surface_density`, `activity`, `thickness` | Entries in `model.matrix_state(eps)` ordered like `model.ids()`. |
| `wall_amount`, `wall_density`, `wall_faces` | Parallel lists. For a face key, `divmod(key, 6)` gives the adjacent liquid site in flattened XYZ order and side number. Sides 0–5 are lower and upper X, Y, then Z. Ports stay open. |
| `mobile_amount` | Sum of mobile concentration times voxel volume. Add all cell and wall amounts to recover total material inside the device. |
| `model.cell_bonds()` | EPS groups use the name `EPS:<signal name>` and expose live counts and tension. |
| `model.links()` | A wall link's `material` is zero for basal adhesion and one plus the signal index for EPS. |

## Design

| Question | Implementation |
|---|---|
| Who defines a material? | One named `Signal` carries the coating, adsorption, viscosity and adhesion rules. Strains set production. The device sets transport and solvent conditions. |
| Where does EPS go? | Production enters a cell coating. Cells and walls exchange with the same mobile field. A coating may also deposit directly on a wall and shed fragments. |
| What makes a cell compatible? | The bound surface density of the same polymer. A nonproducer can adsorb EPS. A producer can lose its coating. Lineage and expression flags play no part. |
| How does it stick? | Use `ms.Adhesion` for stochastic multi-link attachment at both interfaces. Distinguish polymer transfer from mechanical bond formation. |
| How does fluid respond? | Mobile concentration changes local viscosity, flow and drag. Preserve the existing growth law and core shape. There is no prescribed segregation, exclusion barrier or phase transition. |
| What stays compatible? | Ordinary signals, particle shedding, protein bonds, basal wall links and strain cohesion keep their existing behavior. Start on CPU with explicit experimental authorization and strict standard validation. |

```text
production → cell coating ⇄ mobile EPS ⇄ wall deposit
             cell coating → wall deposit or shed fragment (optional)
             mobile EPS ⇄ fragment (free or wall-bound)
                               ↕
                  transport and fluid feedback
```

A mechanical link between a coated cell and a clean wall can form without transferring polymer. A wall can accumulate polymer even if no cell touches it.

## Ordinary signals

A [Signal](../../cpp/include/microsimulator/expression.hpp) holds a name and optional coating properties. The [Python binding](../../cpp/python/model_bindings.cpp) exposes it as a read-only attribute and supports expressions. [Secretion](../../cpp/core/strain.cpp) sets a signed exchange rate, and [carrying](../../cpp/core/environment.cpp) registers the medium by signal name. For example, a conventional signal uses the existing secretion and medium APIs.

```python
import microsimulator as ms

signal = ms.Signal("signal")
producer = ms.Strain("producer").secretes(signal, 0.1 * ms.cell.volume)
lattice = ms.Lattice(origin=(0, 0, 0), shape=(20, 60, 2), spacing=(1, 1, 1))
device = ms.Chamber(lattice=lattice).carrying(signal, ms.Medium(diffusion=0.1))
```

## EPS signals

This excerpt from the [full model](../../examples/eps_same_coating.py) follows the value-returning `Species.with_cell_adhesion` pattern. The same parameters are used on both surfaces for illustration. Supply separate instances if the surfaces differ. Values are illustrative, in minutes, µm, pN, Pa·s and an arbitrary amount unit M.

```python
import microsimulator as ms

adsorption = ms.Adsorption(
    binding_rate=0.1,
    release_rate=0.02,
    saturation_density=0.5,
)
adhesion = ms.Adhesion(
    binding_rate=2.0,
    unbinding_rate=0.05,
    sites=4,
    reach=0.05,
    stiffness=10.0,
    strength=0.6,
    force_scale=0.3,
)
mobile_eps = ms.Signal("EPS")
eps = (
    mobile_eps.with_coating(
        extends_reach=True,
        density=1.0,
        half_density=0.05,
        decay_rate=0.01,
        adsorption=adsorption,
    )
    .with_viscosity(1 + 300 * mobile_eps)
    .with_wall_adhesion(adhesion, adsorption=adsorption)
    .with_cell_adhesion(adhesion, partners=ms.MatrixPartners.SAME_COATING)
)

fast = ms.Strain("fast producer").secretes(eps, 0.1 * ms.cell.volume)
slow = ms.Strain("slow producer").secretes(eps, 0.05 * ms.cell.volume)
nonproducer = ms.Strain("nonproducer")
```

The existing layout continues to use `.carrying(eps, ms.Medium(diffusion=0.1))` and `.with_fluid(ms.Fluid(viscosity=0.001))`. Initial and inlet concentrations populate the mobile field. The expression `eps` reads local mobile concentration. Bound amount, surface density, wall deposits and bond counts need separate diagnostics.

The four-cell comparison starts with two touching pairs on a clean floor. All cells start bare. The two producers on the left can acquire matching coats directly from production. On the right the nonproducer must first acquire the same polymer from the fluid for selective capture. Compare with `ANY_CELL` by changing only the enum. For a permanently bare control set the **cell** adsorption binding rate to zero while leaving release active and the wall rule unchanged. Do not mutate a shared rule object.

## 1. Amount, adsorption and release

For the fast producer $P_i=0.1 V_{b,i}$, where $V_b=\pi r^2(L_{rest}+2r)$ is the [engine biomass volume](../../cpp/core/rate_plan.cpp). The coefficient 0.1 has units M/(µm³ min). The zero-growth example uses only the biomass-proportional part of a Luedeking–Piret production rule. Other expressions can reference a reporter species, signal or accepted volume change. [Kreft & Wimpenny](https://pubmed.ncbi.nlm.nih.gov/11381959/) used growth-dependent and growth-independent production terms for EPS.

Track $B_s$ per stable cell or solid boundary face, total area $A_s$, accessible area $A_s^{acc}$, and adjacent mobile concentration $c_s$. Define $J_s$ positive from liquid to surface, in M/(µm² min). For fixed geometry during an exchange step,

$$
\sigma_s=B_s/A_s,\qquad
J_s=k_{a,s}c_s\max(0,1-\sigma_s/\sigma_{\mathrm{sat},s})-k_{r,s}\sigma_s,
\qquad
\dot B_s=P_s+A_s^{acc}J_s-k_d B_s.
$$

| Parameter | Role |
|---|---|
| `Adsorption.binding_rate` | $k_a$ in µm/min. Multiplies the adjacent mobile concentration. |
| `Adsorption.release_rate` | $k_r$ in 1/min. Returns bound material to the adjacent fluid. |
| `Adsorption.saturation_density` | $\sigma_{\mathrm{sat}}$ in M/µm². The limit for adsorption only. Production or a smaller surface can raise density above it. Retain all excess and allow release. |
| `with_coating(decay_rate=...)` | Common $k_d$ in 1/min for every pool, including fragments. It removes material. Release conserves it. |
| `Strain.secretes(eps, rate)` | Positive signed exchange enters the producing cell exactly once. $P_s=0$ for walls and nonproducers. Negative signed exchange draws from the mobile field as today. Account for consumption separately. |

For cells, the [CPU rate step](../../cpp/cpu/cpu_coupled.cpp) uses [biomass deposition weights](../../cpp/cpu/cpu_deposition.cpp) for reversible exchange. The tent extends one cell diameter from the sampling point along each coordinate and includes only connected liquid. This is a finite footprint approximation to the coating. A point source reabsorbs too much polymer as grid spacing shrinks. The [signal transport](decisions/0028-limited-advection.md) then advances the mobile field. With $W_i$ a unit-integral stencil and $\mathbf n$ outward from the fluid, the exchange and transport equations in the absence of explicit consumption are

$$
\partial_t c+\nabla\cdot(c\mathbf u-D\nabla c)
=-\sum_i A_i^{acc} J_i W_i-k_d c,
\qquad
(c\mathbf u-D\nabla c)\cdot\mathbf n=J_w\quad\text{on solid faces}.
$$

Use accessible area for exchange and total area for density. Normalize liquid weights over accessible sites. With no liquid access, skip exchange. Apply a wall flux once per solid face, including floor and ceiling, excluding open ports. Keep opposite walls separate in shallow channels. $D$ is `Medium.diffusion` in µm²/min. [Viel et al.](https://pubmed.ncbi.nlm.nih.gov/14606917/) motivate polymer-dependent diffusivity.

**Wall sampling.** A grid voxel stores a center concentration $c_v$. The wall lies a distance $d$ of half a voxel away. For free fraction $f=\max(0,1-\sigma_w/\sigma_{\rm sat})$, equating $D(c_v-c_w)/d$ with $k_a f c_w-k_r\sigma_w$ gives

$$
J_w=\frac{k_a f c_v-k_r\sigma_w}{1+d k_a f/D}.
$$

This accounts for diffusion from the voxel center to the wall. The CPU step freezes $f$ in the denominator during each exchange.

**Conservation check.** Track $M=\sum_i B_i+\sum_v V_v c_v+\sum_w B_w+\sum_p m_p$ using liquid volumes and each shed fragment amount $m_p$. Its change equals production plus inflow minus consumption, degradation, outflow and bound material removed with cells. For competing sinks, accumulate withdrawals per liquid site, limit them together by available amount and credit exactly the accepted transfers. A release must debit the surface by exactly the amount credited to liquid. Avoid order-dependent withdrawals and silent clipping.

[Ma et al.](https://doi.org/10.1371/journal.ppat.1000354) observed cell-associated polymer and substrate attachment after release. [Zhao et al.](https://www.nature.com/articles/nature12155) observed deposited trails. Those observations motivate persistent surface state. Reversible adsorption, equal decay rates and the sufficiency of mobile transport alone are hypotheses for this model. Refine the grid and time step before interpreting a measured trail width.

### From amount to geometry and binding

$$
V(L,r)=\pi r^2L+4\pi r^3/3,\quad A=2\pi rL+4\pi r^2,\quad
B=\rho\,[V(L,r+h)-V(L,r)].
$$

Here $L$ is the current cylinder length, $r$ the biological radius and $h$ the equivalent uniform hydrated thickness. `density` is $\rho$ in M/µm³ of coating. This is a geometric identity for a uniform shell. [NUFEB-2](https://github.com/nufeb/NUFEB-2/blob/e408dd01810aad117f232f16a98be0ab1ec58a5a/src/NUFEB/fix_growth_het.cpp#L163-L181) uses the spherical limit. The solver reports $h$ and uses it for contact deposition, fragment shedding and EPS binding reach. Set `extends_reach=False` in `with_coating` to exclude thickness from binding range. Core geometry, growth and protein density stay unchanged. There is no hard shell or extra displacement of fluid in this approximation.

$$
\sigma_i=B_i/A_i,\qquad \theta_i=\sigma_i/(K+\sigma_i).
$$

`half_density` is $K$ in M/µm² of cell surface. $\theta$ is an effective activity between zero and one. This saturating law borrows the shape of a [one-site binding curve](https://www.structbio.vanderbilt.edu/sanders/Binding_Principles_2017.pdf). This approximation for surface availability applies to both cells and wall deposits. It requires calibration for a specific polymer.

At division use the actual daughter biomass fraction $f$ and assign $B_1=fB$, $B_2=B-B_1$. This conserves amount, as in [NUFEB-2 division](https://github.com/nufeb/NUFEB-2/blob/e408dd01810aad117f232f16a98be0ab1ec58a5a/src/NUFEB/fix_divide_coccus.cpp#L80-L128). Recompute area after division. Bound amount survives a strain change and leaves with a removed cell. The signal grid stays in place. No identity or lineage test enters attachment.

## 2. Fluid feedback

$$
\mu(c)=\mu_0 R(c),\qquad
\bar{\mathbf u}=-\frac{b^2}{12\mu(c)}\nabla p
$$

$\mu_0$ is `Fluid.viscosity` in Pa·s. The linear example sets $R(c)=1+\alpha c$ with $c$ in µM and $\alpha=300$ per µM. This is the leading dilute term of the [Huggins relation](https://goldbook.iupac.org/terms/view/H02869). [Wyatt & Liberatore](https://doi.org/10.1002/app.31093) show when concentration and shear can make that approximation inadequate. [Alves et al.](https://doi.org/10.1016/j.carbpol.2010.03.048) measured changes in culture viscosity during polymer production.

For a function such as `with_viscosity(ms.viscosity.xanthan_jaafar_dilute)`, count polymer chains as the amount unit. The CPU divides the grid level in chains per µm³ by 602.214076 and passes the result in µM to the function, which returns the relative viscosity $R$. Use the [viscosity guide](../engine/eps-viscosity.md) for the custom API, measured xanthan data, molar mass assumptions and calibration limits.

The second equation is the [Hele–Shaw limit](https://doi.org/10.1140/epje/s10189-023-00390-8) for a local gap $b$ with no additional forcing. It is the baseline for the [shallow solver](../../cpp/core/flow_depth_system.hpp). Use the local viscosity in the mobility alongside existing cell drag. At prescribed flow, doubling uniform viscosity doubles the required pressure difference. At fixed pressure, flow halves. The CPU supports variable viscosity in shallow flow. It rejects resolved flow with this option because that solver would also need local stress divergence and wall shear. A final pressure rescaling cannot redirect flow through regions with different resistance.

Sample the same viscosity for the existing [spheroid resistance](../engine/mechanics.md) on each cell. For a sphere, $\mathbf F_d=6\pi\mu r(\mathbf u-\mathbf v)$, with the [rod correction](https://doi.org/10.1016/C2013-0-04644-0) already in the solver. Recompute flow when the field changes on the configured cadence, including cached port solutions. No extra growth penalty is introduced.

## 3. Mechanical bonds

The [protein API](../../cpp/include/microsimulator/expression.hpp) already converts a protein rule into an `Adhesion` through `CellAdhesion::links()`. Reuse [kinetics](../../cpp/core/link_kinetics.hpp) and [gap weighting](../../cpp/core/nearness.hpp). Keep [cell pairs](../../cpp/core/cell_bonds.cpp) as tensile tethers between moving anchors and [wall links](../../cpp/core/links.cpp) as pole attachments to fixed anchors. A shared parameter type does not imply identical force geometry.

| Partner mode | Pair activity $a_{ij}$ for one named polymer | Consequence |
|---|---|---|
| `SAME_COATING` | $\min(\theta_i,\theta_j)$ | Both partners need the polymer. The less covered partner limits capture. |
| `ANY_CELL` | $\max(\theta_i,\theta_j)$ | One coated partner suffices. |

With $w(g)=\mathrm{clamp}(1-g/\ell,0,1)$ for positive reach $\ell$ and contact only at zero reach, use

$$
k_{on}=k_b a\,w(g),\qquad p(k)=1-e^{-k\Delta t},\qquad
k_{off}=k_u\exp\left(\frac{F}{nF_s}\right)\quad (n>0,\ F_s>0).
$$

| `Adhesion` parameter | Interpretation |
|---|---|
| `binding_rate`, `reach` | $k_b$ in 1/min per open site at full activity and contact. $\ell$ in µm sets capture range. |
| `unbinding_rate`, `force_scale` | $k_u$ in 1/min per occupied site at zero force. $F_s$ in pN sets load sensitivity. Use constant $k_u$ at zero scale. $F$ is total group tension. |
| `sites`, `stiffness`, `strength` | With $n$ occupied sites, group stiffness is $n$ times the per-link stiffness in pN/µm and rupture load is $n$ times per-link strength in pN. |

Apply the on-probability to free sites and the off-probability to occupied sites. Use existing group rupture handling. [Bell (1978)](https://pubmed.ncbi.nlm.nih.gov/347575/) motivates force-dependent release. Activity changes capture. The model lets existing links persist until release or rupture. Formation and rupture transfer no polymer.

**Numerical check.** With activities 0.8 and 0.3 at contact, the example gives rates of 0.6/min and 1.6/min for selective and inclusive capture. Per free site over 0.1 min the probabilities are 5.82% and 14.79%. Four live links give 40 pN/µm and 2.4 pN rupture load in either mode. With a bare partner the selective capture probability is zero.

### Wall capture

A clean wall must allow a coated cell to attach. A previously deposited trail should give a compatible cell an additional capture opportunity. A bare cell can attach via a deposit in inclusive mode. Basal wall adhesion stays independent.

**Shared site count.** Use a single EPS group per pole and polymer. For a coating of activity $x$ and wall deposit of activity $y$, use the direct activity $x$ and a trail contribution $t$ on the remaining fraction,

$$
a_{iw}=x+(1-x)t,\qquad
t=\begin{cases}
\min(x,y)&\text{SAME_COATING},\\
y&\text{ANY_CELL}.
\end{cases}
$$

This rule keeps activity between zero and one. It preserves the clean-wall response, limits the combined rate to $k_b$, and keeps the same site count. With $x=0.5$ and $y=0.8$ it gives 0.75 and 0.90. Distinct EPS and basal groups must coexist even on the same pole. A wall-only declaration gives direct coat attachment and reversible deposition. A cell adhesion rule supplies the partner mode for additional trail capture.

## Verification

[CPU regression tests](../../python/tests/test_eps.py) exercise source and decay balances, surface exchange, saturation, nonproducer uptake, movement, division, removal, rollback and checkpoint replay. Mechanical checks cover matching polymers, capture probability, rupture under flow, wall trails and coexistence with basal and protein adhesion. Flow checks cover uniform viscosity under fixed speed and pressure, drag and flow redistribution across a lateral gradient.

### Numerical scope

- [Surface exchange](../../cpp/core/matrix.cpp) samples the mobile field at the start of a rate step. It integrates opposing adsorption and release rates at frozen concentration and limits competing withdrawals together. Positive production is integrated at constant rate over the step with first-order release and decay. Freshly released material can adsorb in the next step. This split requires step refinement for rapid exchange.
- Wall storage follows the signal lattice's solid faces, including the floor and ceiling. Represent internal walls on the signal lattice. Independent mechanical constraints that do not block signals have no separate deposition surface. Pole contacts use the dominant face normal.
- The CPU supports one viscosity law per model, on shallow flow. The extra solvent-normalized wall resistance is $12[R(c)-1]/b^2$. Cell drag samples the local viscosity. Viscosity-driven flow refreshes every step by default, or on the model's feedback cadence when configured.
- The example rates are illustrative. The xanthan presets fit published zero-shear plateaus. Their transfer to secreted EPS under flow still needs validation. GPU support and Lean coverage remain future work.

### Trail refinement check

Run `python -m pytest -q python/tests/test_eps.py` for the CPU checks. The following longer sweep keeps the duration at 7.5 minutes and the step at 0.0125 min. It measures all wall faces after the producer has departed.

```python
import microsimulator as ms

context = ms.ModelContext(ms.BackendKind.CPU, 0, seed=42, experimental_eps=True)
document = ms.build_model("examples/eps_trail.py", context)[0].definition
for h in (1.0, 0.5, 0.25, 0.125):
    document["spec"]["numerics"]["lattice"]["spacing"] = [h, h, h]
    model = ms.Model.from_definition(document, context.on)
    model.run(steps=600, dt=0.0125)
    state = model.matrix_state(ms.Signal("EPS"))
    print(h, sum(state["wall_amount"]), state["mobile_amount"])
```

| Grid spacing (µm) | Deposited amount (M) | Mobile amount (M) |
|---:|---:|---:|
| 1.0 | 0.53734 | 0.68502 |
| 0.5 | 0.61610 | 0.60222 |
| 0.25 | 0.63661 | 0.58027 |
| 0.125 | 0.64175 | 0.57504 |

The last two grids differ by about 0.8% in total deposited amount for this example. This check addresses integrated deposition. Local trail width, peak density and stochastic bond counts require their own convergence checks.

## Comparison with other matrix models

| Model | What that representation does well | Trade-off for this PR |
|---|---|---|
| [MicroSimulator sphere tutorial](../../examples/tutorials/biofilm.py#L72-L81) and [shedding](../../cpp/core/shedding.hpp) | `matrix` is a strain. `.sheds(matrix, share * growth)` creates round agents with a chosen radius. They occupy space, push, stick via `.sticks_to` and can slow solute diffusion via `.slows_diffusion`. Spheres are convenient parcels for the existing contact solver. | The signal tracks continuous amounts. Optional fragments derive their radii from amount and density and require no second strain. It costs grid and surface storage. Its reported thickness adds no excluded volume, bulk pushing or automatic solute hindrance. Both APIs remain available. |
| [NUFEB-2 secretion](https://nufeb.readthedocs.io/en/master/fix_eps_secretion.html) and [EPS adhesion](https://github.com/nufeb/NUFEB-2/blob/e408dd01810aad117f232f16a98be0ab1ec58a5a/src/NUFEB/fix_adhesion_eps.cpp#L142-L193) | In the documented coccus model, a growing outer shell crosses an outer/core radius threshold and 40–60% of its mass becomes a separate particle. Shell overlap and particle contacts give matrix material a mechanical footprint. | We combine continuous release and readsorption with optional shedding above an absolute thickness. Flow can redistribute polymer to distant walls. The hydrated coating affects binding reach. Shed particles participate in contact mechanics. |
| [iDynoMiCS 2 cumulative excretion](https://github.com/kreft/iDynoMiCS-2/blob/c88f5d7fe33d6bcd061682d90b3cf408f536e824/src/aspect/event/ExcreteEPSCumulative.java#L66-L178) | Transfers excess EPS to a suitable nearby particle or creates one. Reusing a particle lets a local aggregate accumulate mass. | A field avoids searching for a recipient and allows several cells to compete for the same mobile material. Field detail depends on mesh resolution. Free and wall-bound fragments exchange with the same field. Fragments do not merge. |
| [Alpkvist et al. (2006)](https://pubmed.ncbi.nlm.nih.gov/16615160/) | Couples discrete cells to an incompressible viscous EPS continuum that can expand or retract. This supports questions about consolidation and bulk deformation. | We reuse the solvent velocity and add local resistance. This gives a simpler transport and attachment model for shallow devices. It cannot predict independent matrix motion, swelling, elasticity or yielding. |

Use the sphere model when matrix volume and contact forces drive the question. Use the EPS signal when the observables are coating density, washout, deposits and attachment under flow. Enabling both requires allocating production between them explicitly to avoid counting the same material twice.

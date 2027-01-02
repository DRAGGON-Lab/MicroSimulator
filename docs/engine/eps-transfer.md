# EPS transfer and the closed-chamber check

[Stages 2–8 of issue #143](https://github.com/DRAGGON-Lab/MicroSimulator/issues/143) use one signal for a cell coating, dissolved polymer, a wall film and shed fragments. Only the dissolved concentration drives [viscosity](eps-viscosity.md). Fragments move, interact mechanically and can exchange material with liquid. Binding changes their attachment state while preserving their identity and amount.

See the [trap example, viewer controls and scientific comparisons](eps-validation.md) for an integrated run.

Run the [closed chamber](../../examples/eps_material_balance.py) with a Python build of the experimental CPU backend. The [diagnostic](../../scripts/check_eps_trails.py) runs it with three solver or release settings and then runs the trail controls.

```sh
python scripts/check_eps_trails.py
```

The example has a 20 × 8 × 2 µm closed chamber, seed 42, no decay, no cell removal and one producer secreting one unit per unit time. Its wall links have zero binding rate. This keeps it moving while it deposits polymer. The illustrative rates below use the model time unit.

## What the code transfers

A strain uses `.secretes(eps, rate)`. The signal owns the transfer rules. The closed chamber uses the following material.

```python
eps = (
    ms.Signal("EPS")
    .with_coating(
        density=2,
        half_density=0.05,
        decay_rate=0,
        extends_reach=True,
        adsorption=ms.Adsorption(binding_rate=0.2, release_rate=0.6, saturation_density=0.5),
    )
    .with_wall_adhesion(
        ms.Adhesion(binding_rate=0, strength=1),
        adsorption=ms.Adsorption(binding_rate=1, release_rate=0.1, saturation_density=0.5),
        deposition_rate=2,
    )
    .with_aggregation(shedding_thickness=0.018, shedding_fraction=0.5)
)
```

The coating extends the adhesive range by default. Set `extends_reach=False` to measure the gap between bare cores while retaining coating exchange, deposition and shedding. In Rust the optional deposition rate is a separate `.with_deposition(2.0)` after `.with_wall_adhesion(...)`.

**Coating reach.** For a rod of cylindrical length $L$, core radius $r$, bound amount $B$ and hydrated density $\rho$, solve the monotone equation

$$
B/\rho = \pi [2r(L+2r)h + (L+4r)h^2 + 4h^3/3].
$$

This is the difference of two capsule volumes. With `extends_reach=True`, the EPS bond calculation uses $g-h_i-h_j$ for a pair and $g-h_i$ for a wall, where $g$ is the core gap. Candidate searches expand accordingly. The original density-dependent activity, protein bonds, cell volume and hard contact geometry stay unchanged. Reach uses the coating available when links form. New secretion affects subsequent binding.

**Direct deposition.** The [exchange step](../../cpp/core/matrix.cpp) handles reversible adsorption, release, production and decay. The [transfer step](../../cpp/core/matrix_transfer.cpp) uses the remaining coating after liquid exchange and transport. A positive `deposition_rate` enables direct transfer even with zero release or no mechanical bond. Direct transfer always uses the hydrated footprint, independently of the binding reach switch.

Let $A_{if}$ be the time-averaged area of wall face $f$ covered by the moving capsule of radius $r_i+h_i$. The algorithm interpolates the two axis endpoints over the step, using midpoints spaced at most half the smaller of the radius and minimum grid spacing. It subdivides ambiguous rectangles down to 1/32 of each face dimension. The wall table excludes open ports. With remaining film capacity $C_f-W_f$, where $C_f$ is face area times wall saturation density, define

$$
w_{if}=A_{if}\max(0,1-W_f/C_f),\quad
w_i=\sum_f w_{if},\quad
D_{if}=B_i(1-e^{-k_{dep}\Delta t\,w_i/S_i})\,w_{if}/w_i .
$$

Here $S_i=2\pi r_i(L_i+2r_i)$ and $k_{dep}$ is `deposition_rate`. Skip zero weights. When requests exceed remaining capacity, scale all requests to that face proportionally. Debit only the accepted amount and credit the same amount to the film. Liquid adsorption therefore has first use of wall capacity. This split freezes the post-exchange shell over the sweep. Refine the step for fast production, rotation or wall saturation.

**Fragments.** Once per positive step, after deposition, a coat thicker than `shedding_thickness` can transfer $m=fB$ where $f$ is `shedding_fraction`. Its spherical radius is $(3m/(4\pi\rho))^{1/3}$. The [placement routine](../../cpp/core/shedding.hpp) draws up to eight candidates for the material, cell and step. A failed placement leaves the entire amount on the cell for a later attempt. Existing fragments decay with the same first-order rate as the other states. Checkpoints store amount and position, and the radius follows from the density.

[NUFEB-2](https://github.com/nufeb/NUFEB-2/blob/e408dd01810aad117f232f16a98be0ab1ec58a5a/src/NUFEB/fix_eps_secretion.cpp#L114-L177) inspired the shell-to-particle transfer. Here the threshold is an absolute thickness in µm and the transferred fraction is fixed. The sphere represents an equivalent volume. The separate fixed-radius strain mechanism in the [biofilm example](../../examples/tutorials/biofilm.py) still has its own dynamics. Fragment placement currently scans cells and existing fragments. It targets small verification cases.

## Checking conservation

For one material, sum the four amounts returned by `model.matrix_state(eps)` independently.

$$
M=\sum_i B_i+\sum_v V_v c_v+\sum_f W_f+\sum_p m_p .
$$

The terms are the sum of `bound_amount`, `mobile_amount`, the sum of `wall_amount` and the sum of each fragment's `amount` in `aggregates`. The last sum is also `aggregate_amount`. Compare $M$ with `total_amount`. The liquid uses the transport solver's geometric voxel volume ([#141](https://github.com/DRAGGON-Lab/MicroSimulator/issues/141)). A wall-bound molecule belongs only to the film. A shed fragment leaves the coating immediately on placement.

For constant production $P$ and common decay $k$, a closed chamber initially free of EPS has $M(t)=P(1-e^{-kt})/k$ or $Pt$ at zero decay. In an open device include inflow, outflow, consumption, degradation and coating removed with cells. No correction rescales the amounts to force agreement.

The following CPU results use 100 steps of 0.01. The last column is the difference from one unit. Numbers are rounded.

| Run | Coat | Liquid | Film | Fragments | Count | Error |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Default | 0.34144222 | 0.10954866 | 0.02165136 | 0.52736480 | 3 | +7.04e-6 |
| Absolute tolerance 1e-10, relative 5e-7 | 0.34143531 | 0.10955084 | 0.02165642 | 0.52735733 | 3 | −1.13e-7 |
| Cell and wall release off | 0.27256225 | 0 | 0.02520209 | 0.70223564 | 4 | −2.24e-8 |

In the last row the error relative to the actual binary32 time step times 100 is below 1e-12. The comparison isolates sensitivity to liquid transport tolerances. These values describe this run only.

The [regressions](../../python/tests/test_eps.py) also turn production off after a one-unit pulse. From time 1 to 4 the total went from 1.00000035 to 0.99999916 as film and liquid increased. Other checks include common decay, saturation under competing donors, division, failed placement, rollback and replay. For a freely shedding rod with $r=0.5$, $L=2$, $\rho=2$, $P=1$ and $h_c=0.01$, the first event occurred within one step of the analytic crossing at each of five step sizes from 0.125 to 0.0078125. Blocked placements can delay events longer.

## Moving and dissolving fragments

The [flow example](../../examples/eps_fragments.py) uses two fixed producers in a 10 × 30 × 2 µm channel. The medium enters at 5 µm/s. The timer stops secretion even if a cell sticks to the wall. Run it on the experimental CPU backend from the repository root.

```python
from pathlib import Path
import microsimulator as ms

context = ms.ModelContext(ms.BackendKind.CPU, 0, 0, experimental_eps=True)
model, _ = ms.build_model(Path("examples/eps_fragments.py"), context)
model.run(steps=100, dt=0.01)
state = model.matrix_state(ms.Signal("EPS"))
for p in state["aggregates"]:
    print(p["id"], p["position"], p["radius"], p["amount"], p["wall_links"])
```

With seed 0 at 0.25 s, one fragment is free and the other is held by four wall links. By 1 s the free fragment has moved from y = 7.53 to 11.07 µm. The attached fragment stays near y = 14.1 µm. Their amounts fall from about 0.089 to 0.049 each. This channel has open liquid ports, so use the closed test below for conservation.

**Mechanical step.** The [mechanical world](../../cpp/core/matrix_motion.cpp) temporarily adds each fragment as a zero-length rod with radius $R_p$, zero growth, zero swimming and no strain cohesion. The CPU contact solver resolves the cells and fragments together, including their drag, hard contacts, wall links and pair springs. Flow feedback includes both. The simulation copies the accepted poses and links back before cell rates run. There is no extra strain, cell count, lineage or gene expression. Constructing this temporary state costs a copy of the live population each step with fragments.

The particle's own material supplies its wall and pair adhesion. A sphere has one wall binding site group. Its activity uses $m_p/(4\pi R_p^2)$ and the coating's half density. The particle radius already includes its EPS. Shell thickness extends only the cell side of a contact. `SAME_COATING` requires matching material on both sides. `ANY_CELL` allows a bare cell to bind. A fragment of another material stays incompatible in both modes. Protein bonds and basal wall links remain specific to cells.

`wall_links` is the number of bonds in the group and `wall_tension` is its last load in pN. A positive count classifies the same fragment as attached. Release and rupture use the wall link kinetics, including the possibility of rebinding within a step. No mass changes hands on attachment or detachment. Pair bonds reported by `model.cell_bonds()` can name fragment IDs, which are separate from biological cell IDs. Checkpoints preserve those IDs, anchors and bonds. Fragment checkpoints require a stable ID on every sphere and a material-level `lastFragment` counter.

**Liquid exchange.** Add an optional `adsorption` argument to the signal's existing aggregation rule. In Rust follow `with_aggregation` with `with_aggregate_adsorption`. Omitting this rule gives zero exchange with fragments. Common decay still applies.

```python
eps = eps.with_aggregation(
    shedding_thickness=0.01,
    shedding_fraction=0.5,
    adsorption=ms.Adsorption(binding_rate=0.2, release_rate=0.8, saturation_density=0.5),
)
```

Use the same constitutive law as the cell coating. During a step freeze the radius and use the [CPU deposition weights](../../cpp/cpu/cpu_deposition.cpp) over connected liquid to sample $q_p=\sum_v w_{pv}q_v$ and distribute release. Here $A_p=4\pi R_p^2$, $q_v$ is amount per µm³ and $[x]_+=\max(x,0)$.

$$
\frac{dm_p}{dt} = k_a q_p [A_p-m_p/\Gamma_{sat}]_+ - k_r m_p - k_d m_p.
$$

The fragment's `binding_rate` is $k_a$ in µm per time unit, `release_rate` is $k_r$ per time unit and `saturation_density` is $\Gamma_{sat}$ in amount per µm². The coating supplies $k_d$ and $\rho$. Both free and attached fragments use the full spherical area, ignoring any area occluded by a contact. A fragment is fully hydrated and retains a spherical geometry as its amount changes.

The solver uses the existing frozen-concentration integration for capture and release. Every liquid site limits requests from cells, walls and fragments together. If a shrinking radius falls below 0.001 times the smallest lattice spacing, return its remaining amount to the same liquid sites before decay and remove its links. This is a numerical cutoff. It has no experimental calibration. Update the radius from the surviving amount. The next mechanical solve resolves changes in contact geometry. Newly shed fragments begin moving and exchanging on the following step.

### Closed pulse with both free and attached material

```sh
python scripts/check_eps_fragments.py > fragments.csv
```

The [diagnostic](../../scripts/check_eps_fragments.py) uses the closed chamber and seed 42, with a time-controlled production pulse $P(t)=2[1-t]_+$, a wall binding rate of 300, reach 0.35 µm and the fragment adsorption parameters above. It independently integrates the grid and sums fragment amounts by attachment. Each fragment contributes to exactly one column. `aggregate_amount` already includes both columns.

| Time | Coating | Liquid | Film | Free | Attached | Total |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.320505 | 0.304133 | 0.051985 | 0.216092 | 0.107285 | 1.00000018 |
| 4 | 0.130739 | 0.474309 | 0.355723 | 0.025701 | 0.013526 | 0.99999729 |

Time step 0.01, zero decay, absolute solver tolerance 1e-10 and relative tolerance 5e-7. Maximum total drift after secretion stopped was 2.19, 2.89 and 7.16 ppm for steps 0.02, 0.01 and 0.005 respectively. These are conservation checks. Smaller steps accumulate more transport solves, and stochastic adhesion and discrete shedding change the realized trajectory. Individual state amounts have not demonstrated time-step convergence. With common decay 0.2 and step 0.01 the largest absolute discrepancy from $M(1)e^{-0.2(t-1)}$ was 1.29e-6.

The tests also cover wall rupture, collision with a second cell, shared liquid depletion, radius growth and shrinkage, a disappearing bound fragment, checkpoint replay and compatibility across materials. These checks establish numerical behavior. Quantitative comparison with experimental aggregate transport, geometry and binding rates remains open.

## Trail controls

The diagnostic starts from [eps_trail.py](../../examples/eps_trail.py), switches off decay and wall release, and delivers a one-unit pulse over the first 2 µm of travel. A stationary control receives one unit over one time unit. Direct deposition uses 0.01 per time unit and the liquid route uses cell release of 0.1 per time unit. The cell is 1 µm in diameter. The following moving cases use speed 2 µm per time unit, step 0.025 and grid spacing (0.25, 0.125, 0.5) µm.

| Route | Cell centre z (µm) | Floor amount | Ceiling amount | Peak film (nm) | Width (µm) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct | 0.5 | 0.00777 | 0 | 1.384 | 0.647 |
| Liquid | 0.5 | 0.11249 | 0.02290 | 7.470 | 2.072 |
| Both | 0.5 | 0.11777 | 0.02286 | 8.489 | 2.024 |
| Direct | 1 | 0 | 0 | 0 | — |
| Liquid or both | 1 | 0.06033 | 0.06033 | 3.572 | 2.175 |

Film height is areal amount divided by the assumed hydrated density. The profile averages floor faces from x = 7 to 11 µm. Width is the width of a uniform strip with the same second moment about the path, $\sqrt{12\langle(y-4)^2\rangle}$. Halving transverse spacing to 0.0625 µm changed direct width to 0.626 µm and peak height to 1.390 nm. Halving the time step changed the total floor deposit by about 0.13%. Width is more sensitive to spatial resolution than total amount.

[Ducret et al., Fig. 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC3382550/) motivates a residence-time check. The stationary cell deposited 0.000682 units. At speeds 1, 2 and 4 the direct peak fell from 2.750 to 1.384 to 0.694 nm. [Zhao et al., Fig. 1e–f](https://pmc.ncbi.nlm.nih.gov/articles/PMC4109411/) motivates comparing a path with retained polymer. The simulated direct trail follows the path and disappears outside contact range. These are qualitative tests of the proposed mechanism. The rates and hydrated density are illustrative. Matching measured heights or fluorescence, repeat visits and preferential attachment requires further experimental comparison.

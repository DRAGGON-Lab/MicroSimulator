# SimBOL circuit examples

SimBOL connects an SBOL 3 design to simulator-specific code through a summarized JSON representation. This tutorial presents MicroSimulator models of six BioBrick circuit examples and a spatial quorum-sensing clock, each declared as a strain's rate expressions.

The six circuit models start in XY and use XY-only division jitter without mechanical walls. The Danino clock uses a finite-height trap. Both retain three-dimensional mechanics; see [division jitter, confinement, and out-of-plane motion](planarity.md).

For backend selection, PowerShell syntax, quoted JSON parameters, and paths with spaces, see [tutorial commands by backend and shell](commands.md#choose-a-shell). Multiline commands on this page use POSIX shell backslashes; the guide provides the PowerShell equivalents and [explicit CPU, Metal, and CUDA trap launches](commands.md#run-the-same-trap-on-cpu-metal-or-cuda).

These are explicit example models, not a general SBOL import path.

## Run the six circuits

Use one model and select a circuit:

In the [desktop app](../../desktop/README.md), open **BioBrick 0001: a reporter** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.01, then press **Start run** and **Play**.

Allowed names are `bba_0001`, `bba_0002`, `bba_0003`, `bba_0004`, `bba_0005`, and `bba_i5200`. The library holds each of them. Color the cells by **Species level** and choose the reporter listed below. A model's species take the order its strain first names them in.

| Circuit | Ordered species channels | Reporter channel | Additional input |
| --- | --- | --: | --- |
| BBa_0001 | GFP | 0 | none |
| BBa_0002 | RFP, TetR | 0 | `inducer_concentration`, default 0 aTc |
| BBa_0003 | LuxR, GFP, LuxI, LuxR–AHL pool | 1 | `precursor_concentration`, default 5 |
| BBa_0004 | LacI, GFP | 1 | `inducer_concentration`, default 1 IPTG |
| BBa_0005 | TetR, GFP, cI, LacI | 1 | `inducer_concentration`, default 1 aTc |
| BBa_I5200 | cI, GFP, LacI, TetR | 1 | none |

Parameters are JSON numbers:

```console
uv run microsimulator run \
  --model examples/tutorials/simbol_circuits.py \
  --backend cpu \
  --parameter circuit='"bba_0004"' \
  --parameter inducer_concentration=4.0 \
  --seed 42 \
  --steps 500 \
  --dt 0.01 \
  --output results/bba-0004.json
```

## Circuit equations

Every circuit shares one strain, which grows at rate one and divides at very nearly one length, so the colony's divisions stay in step:

```python
strain = (
    ms.Strain("cell")
    .with_radius(0.5)
    .grows(1.0)
    .divides_at(ms.uniform(3.5, 3.505), ms.Jitter.XY)
)
```

A circuit adds its species to that strain. Each species is a `ms.Species`, each equation an `expresses` rule whose rate is an expression over the species, and `starting_with` gives the level a founder starts at. The examples use the generated scripts’ default production, degradation, threshold, and Hill-coefficient values. With

```text
repress(r) = 2^4 / (2^4 + r^4),
```

written once as

```python
def _repression(repressor: ms.Expr | ms.Species) -> ms.Expr:
    return 16.0 / (16.0 + repressor**4.0)
```

the non-signaling models are:

### BBa_0001: constitutive GFP

```text
dGFP/dt = 1 - 0.05 GFP.
```

### BBa_0002: TetR-repressed RFP

```text
active_TetR = TetR repress(aTc)
dRFP/dt  = repress(active_TetR) - 0.05 RFP
dTetR/dt = 1 - 0.05 TetR.
```

The model file states the same two equations. The inducer is a number fixed when the model is built, so the active fraction is a constant that scales the repressor:

```python
active_tetr = tetr * _activity_fraction(_number(parameters, "inducer_concentration", 0.0))
return (
    _levels(strain, {rfp: 2.0, tetr: 1.0})
    .expresses(rfp, _repression(active_tetr) - 0.05 * rfp)
    .expresses(tetr, 1.0 - 0.05 * tetr)
)
```

### BBa_0004: LacI-repressed GFP

```text
active_LacI = LacI repress(IPTG)
dLacI/dt = 2 - 0.1 LacI
dGFP/dt  = 2 repress(active_LacI) - 0.1 GFP.
```

For BBa_0004, LacI is constitutive because that is the equation in the generated script. The summarized SBOL fixture instead places LacI and GFP under the same LacI-repressed promoter, so readers deriving equations directly from the SBOL topology should treat that as a different model.

### BBa_0005: aTc/TetR, cI, LacI, and GFP network

TetR is constitutive; active TetR represses cI. cI and LacI jointly repress both GFP and LacI production through the product of two repression factors.

### BBa_I5200: repressilator-like network

TetR represses cI, cI represses LacI, and LacI represses TetR and GFP. All maximal production rates are two and all first-order degradation rates are 0.1. This is the topology encoded by the fixture and generator; it is not a claim that the selected constants reproduce a calibrated repressilator.

## BBa_0003: extracellular quorum response

BBa_0003 adds one extracellular LuxR–AHL signal. LuxR and LuxI are constitutively produced. Their intracellular complex pool is produced in proportion to `(LuxR + LuxI) * precursor_concentration`; the extracellular signal activates GFP through a fourth-order Hill function.

The membrane amount flux is

```text
J = 0.1 (complex_pool - extracellular_signal) cell_surface_area.
```

The intracellular complex loses `J / cell_volume`; the grid receives `J` as an amount-per-time source and performs its own voxel-volume conversion. This uses MicroSimulator’s declared conservation convention instead of embedding `gridVolume` divisions in generated source. One expression serves both sides of the membrane:

```python
release = 0.1 * (complex_pool - ahl) * ms.cell.surface_area
synthesis = 0.1 * (luxr + luxi) * precursor
(
    _levels(strain, {luxr: 0.0, gfp: 0.0, luxi: 0.0, complex_pool: 0.0})
    .expresses(luxr, 2.0 - 0.1 * luxr)
    .expresses(gfp, 2.0 * activation - 0.1 * gfp)
    .expresses(luxi, 2.0 - 0.1 * luxi)
    .expresses(complex_pool, synthesis - 0.1 * complex_pool - release / ms.cell.volume)
    .secretes(ahl, release)
)
```

The signal lives on the lattice of a `Chamber` with no walls, whose medium carries it:

```python
lattice = ms.Lattice(origin=(-40.0, -40.0, -1.0), shape=(80, 80, 3), spacing=(1.0, 1.0, 1.0))
return (
    ms.Chamber(lattice=lattice)
    .carrying(ahl, ms.Medium(diffusion=0.01))
    .integrating(ms.SignalIntegrationKind.CRANK_NICOLSON)
    .solving(solver)
)
```

The SimBOL output declares a `400 x 400 x 3` grid at spacing one. The tutorial uses `80 x 80 x 3`, still centered on the founder, so ordinary runs remain bounded. Sampling outside the lattice is an error, so the lattice must cover the colony for the length of a run. Grid extent also affects escape to boundaries and should be restored or convergence-tested for a large-colony study.

## Modeling conventions and source differences

The generated non-signaling scripts update arbitrary Python attributes once per callback and then halve those attributes at division. They call the values “concentrations,” but halving a daughter concentration does not conserve amount when daughter volumes sum to the parent volume. These models use the MicroSimulator concentration contract instead:

- rates are multiplied by the explicit simulation `dt`;
- volume growth dilutes concentration;
- division copies concentration and conserves amount; and
- rate equations are simultaneous rather than assignment ordered.

The generated scripts also implement aTc or IPTG by multiplying the repressor concentration once per callback. That makes inducer action depend on step count and destroys the modeled repressor. These examples instead treat inducer binding as an algebraic active-repressor fraction used by the downstream Hill repression, while total repressor follows its production/degradation ODE.

These choices change trajectories relative to the generated callback scripts. A study that requires exact reproduction of those scripts should run and record the original source separately.

## Danino quorum-sensing clock

In the [desktop app](../../desktop/README.md), open **Quorum clock in a trap** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.005, then press **Start run** and **Play**.

The example includes:

- LuxI, AiiA, and GFP intracellular channels;
- shared extracellular AHL and nutrient fields;
- AHL-activated production with a third-order Hill response;
- LuxI-dependent AHL production and AiiA-dependent AHL removal;
- a flow-fed channel that delivers nutrient, carries secreted AHL downstream, and washes out escaped cells;
- nutrient-limited growth from the sampled local field;
- stochastic daughter perturbations; and
- the device geometry, flow field, obstacle mask, and inlet/outlet laid out from one `TrapChannel` description.

The biological motif is based on Danino et al., “A synchronized quorum of genetic clocks,” Nature 463, 326–330 (2010), as cited by the SimBOL model. The example equations and constants are a tutorial realization, not a reproduction of the paper’s experimental parameter inference.

### What the clock needs to run

Three of the model's constants exist to make the clock a clock, and each is set against something measurable rather than by taste.

The Hill threshold must sit below the AHL the circuit can reach. LuxI and AiiA are driven by the same activation term, so their ratio, and with it the AHL where production balances enzymatic removal, is pinned by their decay constants at `8 / AHL_REMOVAL * 0.3 / 1.2`. A threshold above that level is unreachable at any cell density and for any run length: the circuit sits at its basal state forever. `AHL_THRESHOLD` is set inside the window where the response is steep enough to oscillate.

The rate scale sets the period. Growth defines the model's unit of time, so what matters is the clock's period relative to a doubling; `CLOCK_RATE` scales every rate constant together, which leaves the circuit's fixed points untouched and divides its period.

AHL's diffusivity sets whether the trap oscillates as one. A patch of colony stays in phase with its neighbours only within about `sqrt(D * period)` of them, so with a period near one time unit and a trap 120 micrometers deep, `AHL_DIFFUSION` has to reach the order of ten thousand. Below that the trap breaks into independent patches.

AiiA's removal of AHL is a loss proportional to the AHL already present, which is a property of the field rather than of the cell, so the strain declares it as degradation and not as uptake:

```python
.secretes(ahl, CLOCK_RATE * 8.0 * ms.max(luxi, 0.0) * ms.cell.volume)
.degrades(ahl, CLOCK_RATE * AHL_REMOVAL * ms.max(aiia, 0.0))
```

The model spreads the cells' AiiA over the lattice as a first-order loss of the AHL field and refreshes that loss every ten steps (`refreshing_degradation_every(REMOVAL_INTERVAL)`), so the loss follows the clock. Transport takes a loss into its implicit diagonal and stays positive while the loss times the step is under two; the same removal taken from the medium cell by cell is explicit and needs half that step. What a synchronized pulse reaches in a packed trap is what sets `--dt` here.

A run at seed 42 measures the result: the trap is quiet through the colony's growth, first pulses near t = 16, once it holds about two thousand cells, and then pulses about once every time unit - close to 1.5 doubling times, the fast end of the 1.5 to 3 the paper reports - for as long as the run continues. The front and back halves of the trap rise and fall together. That is the quorum the circuit is named for: not a clock that each cell keeps, but one the population only starts once it is dense enough to talk to itself.

### Device flow and washout

SimBOL's `CM_Danino.py` represents the channel with an x-dependent AHL sink and nutrient
source field. The MicroSimulator model expresses the channel physically. One `TrapChannel`
lays out box wall constraints, a signal-grid obstacle mask, a numerically solved steady flow
field along the channel, and fixed inlet and outlet boundaries:

```python
chip = (
    ms.TrapChannel(trap=TRAP, channel_width=CHANNEL_WIDTH, channel_length=CHANNEL_LENGTH)
    .flowing(FLOW_SPEED)
    .carrying(ahl, ms.Medium(diffusion=AHL_DIFFUSION))
    .carrying(
        nutrient,
        ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
    )
    .washing_out_beyond(WASHOUT_Y)
    .resolved_at(SPACING)
)
```

The trap is 120 deep, 30 wide, and 6 high, with its mouth at `x = 0` and its back wall at
`x = 120`, beside a channel 40 wide and 240 long. Nutrient enters at the inlet at
concentration 10 and is carried past the trap mouth; AHL secreted by the colony diffuses out
of the trap and is advected downstream; walls block both diffusion and advection. The
founder sits five micrometers in front of the back wall.

Cells feel the same flow: `ms.Mechanics(flow_drift=True)` carries a cell that escapes the
trap along the channel, and `washing_out_beyond(WASHOUT_Y)` removes any cell further than
that along the channel from the trap. The boundary is 40, well before the channel's end:
flow here is compressed relative to growth, so a cell swept the full channel length would
divide several times on the way out.

`resolving_flow_every(RESOLVE_INTERVAL, ms.FlowFeedback(drag=DRAG_COEFFICIENT, fixed_cells_only=True))`
solves the flow again every 400 steps against the Brinkman drag of the cells attached to
the device. Only fixed cells resist the flow under this setting, and free cells do not form
a matrix. This model fixes none of its cells, so its field remains that of the empty device.

The strain grows by the saturating law on the nutrient sampled at each cell,
`ms.monod(nutrient, rate=BASE_GROWTH_RATE, half=NUTRIENT_K)`:

```text
growth = nutrient / (5 + nutrient).
```

Growth and consumption are one loop: `consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))`
takes each cell's increase in volume over the step, divided by the yield, out of the medium
around it, so a cell consumes in proportion to the growth the sampled field allows, and a
packed trap draws down the field that feeds it. The yield sets the coupling strength;
nutrient is an abstract limiting substrate in the inlet's concentration units.

The device starts flooded with media (`initial=NUTRIENT_INLET`), matching how a physical
device is loaded before flow begins.

### Numerical interpretation

Forward Euler evaluates transport, affine field reaction, and cell scatter from the old field and commits them together. Its preflight stability bound includes the largest local loss rate for each signal. This model keeps the device's default, backward Euler: transport and the loss the cells' AiiA causes enter the implicit solve, and cell-scattered AHL secretion and nutrient uptake remain old-field explicit sources. Crank–Nicolson is not positivity preserving for arbitrarily stiff steps, and a converged negative result is rejected.

The implicit solve accepts a step on its residual, and this model's cell exchange — AHL secreted into the field, nutrient drawn out of it — is small next to a nutrient background of ten. Convergence is therefore judged against the residual the step starts with rather than against the field, so the threshold does not grow with the background and a cell's contribution cannot fall under it. The model keeps the engine's default tolerances.

## Exercises

- Vary `FLOW_SPEED` in a copy of the model and measure how the trap's AHL retention, and therefore the clock's synchronization, responds.
- Run an inducer sweep with one Run document per inducer level and compare reporter concentration at a fixed physical time and cell count.
- Compare BBa_0004 with a self-repressed LacI equation derived directly from the summarized SBOL topology. Treat it as a different model, not a bug-free rerun of the generated script.
- Restore the larger BBa_0003 grid and perform a grid-extent convergence check.
- Add explicit parameter names and units to a copied circuit before fitting data. The SimBOL defaults are dimensionless tutorial values.

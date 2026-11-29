# Intracellular species and gene circuits

This tutorial introduces intracellular concentrations, growth dilution, rate expressions, gene-circuit feedback, and quantitative time-course analysis. The runnable scenarios are collected in `examples/tutorials/gene_expression.py`.

All five scenarios use XY-only division jitter and start with centers at Z=0, but add no mechanical walls. Their cells retain three-dimensional translations and rotations. See [division jitter and out-of-plane motion](planarity.md) before treating a planar-looking trajectory as a strict 2D model.

For backend selection, PowerShell syntax, quoted JSON parameters, and paths with spaces, see [tutorial commands by backend and shell](commands.md#choose-a-shell). Multiline commands on this page use POSIX shell backslashes; the guide provides the PowerShell equivalents and [explicit CPU, Metal, and CUDA trap launches](commands.md#run-the-same-trap-on-cpu-metal-or-cuda).

All five gene-expression scenarios state a founder centerline length of 3.5. A founder longer than the division length drawn for it starts at that length. Initial concentrations are unchanged; the smaller biomass can change total initial amount. See [founder initialization and volume conventions](biophysics-and-growth.md#length-and-volume).

## The native species contract

A model's species are the `Species` its strains name, in the order they are first named; the set is fixed when the model is built. Each cell contains one finite single-precision concentration per species. `expresses(species, rate)` gives a species its concentration-per-time derivative, and a species no rule expresses has a rate of zero.

For a biological step, MicroSimulator:

1. advances capsule length;
2. dilutes concentrations by `V_old / V_new`;
3. evaluates every rate from the complete diluted state; and
4. commits the simultaneous explicit Euler update `c_next = c_diluted + dt * rate`.

Equal division copies concentrations to both daughters. Since their effective volumes sum to the parent volume, this preserves total amount. Negative finite concentrations are not silently clamped; choose a stable `dt` and equations whose numerical behavior matches the intended model.

A rate is an `Expr`: ordinary arithmetic over species, numbers, and the terminals of `ms.cell`. The builder lowers the strains' rates to a validated equation graph. The graph is checkpointed and interpreted by each native backend; no Python runs in a step.

## 1. Constitutive production

In the [desktop app](../../desktop/README.md), open **Constitutive expression** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.01, then press **Start run** and **Play**.

The model has one channel, `x`, with

```text
dx/dt = 2.
```

The strain grows, divides, and expresses the species at that rate:

```python
strain = (
    ms.Strain("cell")
    .with_radius(0.5)
    .grows(_growth_rate(scenario))
    .divides_at(_division(scenario), ms.Jitter.XY)
)
```

```python
return strain.expresses(ms.Species("protein"), 2.0)
```

Under **Display**, color the cells by **Species level** and choose the first species. Production competes with growth dilution. Cells whose effective volume grows more slowly dilute less, which can create colony-scale concentration structure without a position term in the equation.

The `unit_rate_constitutive` scenario provides an alternative parameterization with production rate one, growth rate two, and a shorter 2.5–3.0 division length range.

## 2. Dilution without production

In the [desktop app](../../desktop/README.md), open **Dilution by growth** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.01, then press **Start run** and **Play**.

The strain declares `starting_with(ms.Species("protein"), 10.0)` and no `expresses` rule, so the founder starts at `x = 10` and the explicit chemical rate is zero. Any decline is therefore caused by cell growth dilution. Division itself copies concentration; it does not halve it. This distinction is essential when interpreting a concentration rather than a discrete molecule count.

## 3. Derepression through dilution

In the [desktop app](../../desktop/README.md), open **Derepression** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.01, then press **Start run** and **Play**.

The channels are `x0 = repressor` and `x1 = reporter`, initially `(10, 0)`:

```text
dx0/dt = 0
dx1/dt = 4 / (4 + x0^2).
```

```python
repressor = ms.Species("repressor")
reporter = ms.Species("reporter")
return strain.starting_with(repressor, 10.0).expresses(
    reporter, 4.0 / (4.0 + repressor * repressor)
)
```

As growth dilutes `x0`, reporter production approaches one. Inspect both channels rather than treating a color change as quantitative evidence.

## 4. Activator-inhibitor oscillator

In the [desktop app](../../desktop/README.md), open **An oscillator** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.005, then press **Start run** and **Play**.

With `x` the activator (channel 0) and `y` the inhibitor (channel 1), the model uses:

```text
dx/dt = 2(1 + x^2) / (1 + x^2 + y^2) - x
dy/dt = 2(1 + x^2) / (1 + x^2) - y.
```

The two rates are written as they read:

```python
activator = ms.Species("activator")
inhibitor = ms.Species("inhibitor")
activator_squared = activator * activator
activator_rate = (
    2.0 * (1.0 + activator_squared) / (1.0 + activator_squared + inhibitor * inhibitor)
    - activator
)
inhibitor_rate = 2.0 * (1.0 + activator_squared) / (1.0 + activator_squared) - inhibitor
return strain.expresses(activator, activator_rate).expresses(inhibitor, inhibitor_rate)
```

The circuit is adapted from Guantes and Poyatos, PLoS Computational Biology 2(3), 2006, DOI `10.1371/journal.pcbi.0020030`, as cited by the original tutorial. The teaching model is not a parameter fit to one organism.

Whether the model produces a sustained limit cycle depends on parameters, dilution, initial conditions, integration step, and simulation duration. Plot a time course before interpreting oscillatory behavior from a single rendered frame.

## Quantitative check

Create periodic checkpoints, export them, and plot or inspect one stable cell lineage:

```console
uv run microsimulator run \
  --model examples/tutorials/gene_expression.py \
  --backend cpu \
  --parameter scenario='"oscillator"' \
  --seed 42 \
  --steps 400 \
  --dt 0.005 \
  --checkpoint-every 20 \
  --output results/oscillator.json

uv run microsimulator export-analysis \
  results/oscillator.step-*.json \
  --output results/oscillator.dataset
```

The `species.parquet` table contains `frame_index`, stable `cell_id`, channel, and level. A colony-wide mean can hide phase dispersion; inspect individual lineages and state how cells born or lost between frames are handled.

## Experiments

- Multiply constitutive production by `ms.cell.growth_rate` and test whether spatial concentration differences decrease.
- Add first-order degradation to the constitutive model and derive the expected steady concentration under a fixed growth rate.
- Sweep oscillator `dt` before interpreting phase drift. Numerical instability and biological desynchronization are different claims.
- Couple one species to growth by passing an expression of it to `grows`. Record that this makes mechanics, dilution, and the gene circuit a feedback system.

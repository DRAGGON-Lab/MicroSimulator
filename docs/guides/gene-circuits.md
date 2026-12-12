# Gene circuits

A gene circuit in MicroSimulator is a set of rate equations for the species inside each cell. This guide shows how concentrations behave in a cell that grows and divides, builds four small circuits up to an oscillator, and then surveys a library of BioBrick circuits and the import of circuits from SBML. The first scenarios are in [`examples/tutorials/gene_expression.py`](../../examples/tutorials/gene_expression.py).

| Scenario | In the app | Time step |
| --- | --- | ---: |
| `constitutive` | Constitutive expression | 0.01 |
| `dilution` | Dilution by growth | 0.01 |
| `derepression` | Derepression | 0.01 |
| `oscillator` | An oscillator | 0.005 |

All four use seed 42. In the app, open **Display** and color the cells by **Species level** to see a species across the colony.

Each cell draws its division length at birth. With equal growth rates and nearly identical thresholds, whole generations used to divide together. The count could stay at 4,096 while the cells lengthened, then jump to 8,192. These examples spread the thresholds over a 2 µm interval centered on 3.25 µm for constitutive expression and the oscillator, and 2.75 µm for dilution and derepression. The seed makes the draws repeatable.

## Concentrations in a growing cell

A `Species` is a concentration inside each cell. `expresses(species, rate)` gives its rate of change, and a species that no rule expresses has a rate of zero. A rate is an expression over species, signals, numbers, and the cell's own properties.

Growth matters as much as the rate does. When a cell elongates, the same amount of each species occupies more biomass, so every concentration falls by the ratio of old biomass to new. Each step applies that dilution first and then evaluates every rate from the diluted state and applies them all at once. Division copies the parent's concentrations to both daughters. Their biomass sums to the parent's, so the total amount is conserved, and a concentration is not halved at division.

The update is explicit, and the engine does not clamp a concentration that goes negative. A rate equation that can overshoot zero needs a time step small enough that it does not.

## Four circuits

### Constitutive production

The simplest circuit makes one protein at a constant rate:

```python
strain.expresses(ms.Species("protein"), 2.0)
```

Production competes with dilution, and the concentration settles where the two balance. Cells that gain biomass more slowly dilute less, so a colony can show structure in concentration even though the rate has no term for position.

### Dilution alone

A strain that declares `starting_with(ms.Species("protein"), 10.0)` and no rate starts at a concentration of 10 and makes nothing. The concentration still falls, and all of that fall is dilution. Watching it separates the two processes that the first scenario combines.

### Derepression

A repressor that is never made again is diluted away, and the gene it represses turns on. With repressor $x_0$ starting at 10 and reporter $x_1$ starting at 0,

$$
\frac{dx_0}{dt} = 0, \qquad \frac{dx_1}{dt} = \frac{4}{4 + x_0^2}.
$$

```python
repressor = ms.Species("repressor")
reporter = ms.Species("reporter")
strain.starting_with(repressor, 10.0).expresses(reporter, 4.0 / (4.0 + repressor * repressor))
```

As growth dilutes the repressor, reporter production rises toward one.

### An oscillator

The last circuit has an activator $x$ and an inhibitor $y$, and is adapted from Guantes and Poyatos, [PLoS Computational Biology 2(3), 2006](https://doi.org/10.1371/journal.pcbi.0020030):

$$
\frac{dx}{dt} = \frac{2(1 + x^2)}{1 + x^2 + y^2} - x, \qquad \frac{dy}{dt} = 2 - y.
$$

```python
activator_rate = (
    2.0 * (1.0 + activator_squared) / (1.0 + activator_squared + inhibitor * inhibitor)
    - activator
)
```

Whether the circuit sustains a limit cycle depends on its parameters, on dilution, on the starting levels, and on the time step. A single frame cannot show an oscillation, so plot a time course before drawing a conclusion.

## Reading a time course

Checkpoints taken at intervals become a table of every cell's species over time:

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

`species.parquet` in the dataset holds one row per frame, cell, and species. Follow individual lineages by their cell IDs as well as the colony mean, because a mean hides cells that oscillate out of phase. [Analysis](analysis.md) covers the dataset and its recipes.

## A library of BioBrick circuits

[`examples/tutorials/simbol_circuits.py`](../../examples/tutorials/simbol_circuits.py) declares six circuits that the SimBOL project generates from SBOL designs. Each circuit adds its own species to a strain with a nominal growth rate of one. The division length is uniform from 2.5 to 4.5 µm so that divisions spread over time. The repression term they share is a fourth-order Hill function, $\operatorname{repress}(r) = 2^4 / (2^4 + r^4)$.

| Circuit | Species, in order | Reporter | Parameter |
| --- | --- | --- | --- |
| `bba_0001` | GFP | GFP | none |
| `bba_0002` | RFP, TetR | RFP | `inducer_concentration`, aTc, default 0 |
| `bba_0003` | LuxR, GFP, LuxI, LuxR–AHL pool | GFP | `precursor_concentration`, default 5 |
| `bba_0004` | LacI, GFP | GFP | `inducer_concentration`, IPTG, default 1 |
| `bba_0005` | TetR, GFP, cI, LacI | GFP | `inducer_concentration`, aTc, default 1 |
| `bba_i5200` | cI, GFP, LacI, TetR | GFP | none |

The simplest, `bba_0001`, makes GFP at rate 1 and degrades it at rate 0.05. In `bba_0002`, TetR is constitutive and represses RFP, and the inducer aTc inactivates a fraction of the TetR:

```python
active_tetr = tetr * _activity_fraction(inducer)
strain.expresses(rfp, _repression(active_tetr) - 0.05 * rfp).expresses(tetr, 1.0 - 0.05 * tetr)
```

`bba_0005` chains repressors into a network, `bba_i5200` closes three of them into a ring like the repressilator, and `bba_0003` adds an extracellular signal that [Signaling](signaling.md) explains. Select a circuit and its inducer level from the command line:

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

These models follow the equations and constants of the generated scripts, with a wider spread of division lengths and two differences in the concentration dynamics. The scripts halve each value at division, and here division copies concentrations and growth dilutes them, as everywhere else in MicroSimulator. The scripts also apply an inducer by repeatedly multiplying the repressor level, which makes the effect depend on the number of steps. Here the inducer sets an active fraction of the repressor, and the repressor itself follows its own production and degradation. The constants are dimensionless teaching values and are not fitted to an organism.

## Circuits from SBML

A circuit that already exists as an SBML model can be loaded instead of rewritten. `ms.load_sbml` reads the reactions, parameters, and initial levels, and `apply` has a strain express every species at its imported rate:

```python
def build(context: ms.ModelContext) -> ms.Model:
    rates = ms.load_sbml("model.xml")
    cell = rates.apply(ms.Strain("cell"))
    return ms.Model.builder("my-sbml-model").on(context.on).seed(context.seed).inoculate(cell, [ms.Founder()]).build()
```

[`examples/sbml_repressilator.py`](../../examples/sbml_repressilator.py) grows a colony in which each cell runs the repressilator this way. Species take their SBML names, or their identifiers where a name is missing. The importer accepts a bounded subset of SBML and rejects what it cannot represent exactly. [Growth and chemistry](../engine/growth.md#importing-sbml) lists what is accepted.

## Experiments

- Multiply constitutive production by `ms.cell.growth_rate` and test whether the differences in concentration across the colony shrink.
- Add first-order degradation to the constitutive circuit and derive the steady concentration you expect at a fixed growth rate.
- Halve the oscillator's time step before interpreting a drift in phase. Numerical error and biological desynchronization look alike in one run.
- Pass an expression of a species to `grows`. Growth, dilution, and the circuit then form one feedback loop.

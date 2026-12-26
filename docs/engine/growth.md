# Growth and chemistry

A cell in MicroSimulator is a capsule that elongates, carries dissolved species, and trades nutrient and signals with the medium around it. This page explains the accounting that holds those processes together: how much biomass a rod contains, how growth changes it, how intracellular concentrations follow, and how reaction networks reach the engine. It matters whenever totals are compared, such as nutrient consumed against biomass produced.

## Biomass

A cell of radius $r$ has visible centerline length $l$ and elastic compression $c$. Its resting length is $R=l+c$. Its biomass volume is

$$
B = \pi r^2 (R + 2r).
$$

The daughters keep the parent's outer tips, so $l_1 + l_2 = l - 2r$. They also share its compression, $c_1+c_2=c$. Together these give $B_1+B_2=B$ even for an unequal division.

An intracellular concentration $q$ represents the amount $qB$. The expression terminal `cell.volume` and biomass deposits use $B$. The surface area `cell.surface_area` uses the visible length, $2\pi r(l+2r)$. The volume of fluid displaced by the capsule also follows its geometry, $\pi r^2 l + \tfrac{4}{3}\pi r^3$.

Biomass is a bookkeeping volume. The rod geometry is a coarse picture of a dividing cell with no septum, so capsule volume is not conserved through division even though biomass is. A centerline length used as a division threshold is neither volume; a model that wants division at a given size states a condition on `cell.volume`. The [mechanics chapter](mechanics.md) describes how the daughters are placed.

## From a growth rate to a longer cell

A strain's growth rule is an expression that evaluates to a rate $g$ for each cell, for example a Monod function of the local nutrient. It is the rate at which the cell's biomass grows as a fraction of itself, so with no external load

$$
\frac{dB}{dt} = gB, \qquad \frac{dR}{dt} = g\,(R + 2r).
$$

A cell therefore doubles its biomass in $\ln 2/g$ whatever its shape, and a strain's growth rate can be taken directly from its measured doubling time. The radius does not change. A step of length $\Delta t$ multiplies the full length $R+2r$ by $1+g\Delta t$.

The law holds for a cell with no cylinder at all. A coccus is born as a sphere, with $R=0$, and elongates at $2rg$. It has doubled its biomass when its centerline is as long as it is wide, $R=2r$, and divides there into two spheres.

The [contact solve](mechanics.md) can limit growth under load. Each accepted substep contributes its growth increment to `rest_length_increments`. The visible length change in `length_increments` also includes elastic compression and rebound. Only growth dilutes the cell and contributes to growth-linked exchange.

When a run switches to growth without mechanics, the first positive step releases any remaining compression before elongating the cell from its resting length. This release changes the visible length without consuming nutrient or diluting species. A step of zero duration leaves compression in place.

Uptake is charged against that realized growth. The terminal `cell.volume_change_rate` is $(B_\text{after} - B_\text{before})/\Delta t$ for the current step, and zero when $\Delta t = 0$. A strain that `consumes(nutrient, growth_yield(Y))` takes up `cell.volume_change_rate / Y`, so the nutrient removed from the grid equals the biomass increment divided by the yield $Y$, to rounding. A cell stalled by its neighbors consumes less in the same proportion. Signal levels on the grid must stay finite and non-negative; a step that would break this fails with an error, and the engine never clips a level to hide a balance that does not close.

## Intracellular species

A model's species are the `Species` symbols its strains name, in the order they are first named. The set is fixed when the model is built, and each cell holds one single-precision concentration per species. A strain gives a species its rate of change with `expresses(species, rate)`; a species that no rule expresses has rate zero.

Rates are data. An expression is built from ordinary arithmetic, elementary functions, comparisons and `select` over species, signals, cell properties and the terminals of `cell`: position, length, radius, growth rate, strain, volume and surface area. When the model is built, each strain's rates are checked against what the model declares and lowered to a rate plan, an acyclic list of typed instructions in which every operand refers to an earlier instruction and each species has one output. The CPU, Metal and CUDA backends each interpret the same plan with their own implementation, and a checkpoint stores the plan beside the state it advances. No model code runs during a step, and a model never supplies kernel source. The [architecture chapter](architecture.md) describes how the backends share it.

Each step advances growth and chemistry in a fixed order:

1. Each cell elongates by its realized growth.
2. Every concentration is multiplied by $B_\text{old}/B_\text{new}$, so that growth dilutes it while its amount is unchanged.
3. Every rate is evaluated from the complete diluted state.
4. All species update together, $c \leftarrow c + \Delta t \cdot \text{rate}$.

Dilution is therefore part of the step and is never written into a rate: a protein with constant production settles where production balances growth. The update is explicit Euler, which is first order in time and can overshoot when a rate is fast compared with the step. A finite negative concentration is kept as computed, since clamping it would change the model's dynamics without notice; a non-finite value fails the step. Choosing a stable time step is the model's responsibility, and halving the step is the direct check.

At division both daughters receive the parent's concentrations. Since their biomasses sum to the parent's, the total amount of every species is conserved. Whole numbers of things, such as plasmids and messages, are cell properties with rules of their own for division.

## Reactions among a few molecules

A concentration that follows a rate equation is an average. A bacterium often holds one or two copies of a gene and a handful of its messages, and then no cell is at the average. A strain describes such molecules with `reacts(changes, propensity)`, where each kind is a `Property` that counts it. While a cell holds the counts $n$, reaction $j$ happens next with the probability $a_j(n)$ per unit time, its propensity, and then adds $\nu_j$ to the counts.

The engine plays these reactions out one at a time by Gillespie's direct method ([J. Phys. Chem. 81, 1977](https://doi.org/10.1021/j100540a008)), which samples the stochastic process without any error of discretization. With $a = \sum_j a_j$, the cell waits a time drawn from the exponential distribution of rate $a$, the reaction that ends the wait is $j$ with the probability $a_j/a$, and the propensities are evaluated again at the new counts. During a step everything but the counts holds still. The time step therefore has to resolve how signals, species, and the cell's size change, and not how fast the reactions are. A wait that the end of a step cuts short is drawn anew in the next one, which changes nothing, because what is left of an exponential wait is distributed as a whole one.

A propensity is an ordinary expression, so it can follow a signal, a species, or a Hill function of another count. One molecule of a kind that decays at the rate $\gamma$ gives $\gamma n$. Two of one kind meet in $n(n-1)/2$ ways and not in $n^2/2$, because a molecule does not meet itself, and for small counts the difference is large. A reaction that the counts do not allow does not happen.

At division `sharing(counts)` deals each molecule to a daughter at random, with the probability of that daughter's share of the biomass, so the first daughter's count is binomial with the mean $n B_1/B$. The daughters hold between them what the parent held. Things that a cell copies before it divides, such as plasmids, follow `partitioning` in its place, as [plasmids and contacts](../guides/plasmids-and-contacts.md) describes. A property that a strain neither shares nor partitions passes whole to both daughters, which suits the state of a gene.

Each cell draws from a stream of random numbers of its own, which the model's seed, the cell, and the step determine. The exponential waits come from comparisons of uniform numbers alone (von Neumann, 1951), so no backend's logarithm enters them. Counts are held in single precision, which is exact below $2^{24}$. A step in which a count reaches that, or in which a cell may expect more than $2^{20}$ reactions, fails and leaves the state as it was.

The method is stated in [Lean](../../lean/README.md), with a worked example for each kind of network that every backend must reproduce molecule for molecule. The Python tests hold each backend to distributions that are known exactly: the Poisson distribution of a molecule that is made and decays, the equilibrium of a molecule that pairs with its own kind, and the noise of a protein that is made in bursts.

## Importing SBML

A reaction network written in SBML is compiled into the same rate plan that hand-written expressions produce. `load_sbml` reads a file and `parse_sbml` a string; both return the model's species, their initial levels and their rates. `apply` then has a strain express every species at its imported rate, starting from its initial level. For a reaction $r$ with kinetic law $v_r$ and stoichiometry $\nu_{ir}$, the rate of species $i$ is

$$
\frac{dc_i}{dt} = \sum_r \nu_{ir}\, v_r ,
$$

with $\nu$ negative for a reactant and positive for a product. A species that is constant or a boundary condition has rate zero. The step dilutes imported species like any others, so the document should not carry its own growth-dilution term.

The accepted subset is narrow so that every construct in it has one meaning. It reads SBML Level 3 Version 2 Core with exactly one compartment of constant size one, which makes amounts and concentrations interchangeable. Species are concentrations with a stated initial level, parameters are constants with stated values, and stoichiometry is a constant number. Kinetic laws may use sums, differences, products, quotients, powers, natural logarithms and exponentials over species, parameters and finite numbers.

Everything else is refused with an `SBMLImportError` that names the problem. That covers malformed XML, other levels or versions, a required package, several or non-unit compartments, non-constant parameters, rules, events, constraints, initial assignments, function definitions, conversion factors, dynamic stoichiometry, a reaction without a kinetic law, other MathML, and an identifier that names nothing. The importer does not check the rest of the specification, such as unit consistency, so a document that needs that assurance should pass an SBML validator first.

Species keep their SBML order and are labeled by name, or by identifier where the name is blank or shared. The importer does not infer extracellular signals; a model declares each as a `Signal`. [Gene circuits](../guides/gene-circuits.md) builds a colony around an imported repressilator.

## A conservation check

The [nutrient study](../../scripts/run_nutrient_benchmarks.py) tests whether biomass gained matches nutrient lost when growth, uptake, transport and flow run together. It fixes 45 attached cells in a perfused channel of 20 × 40 × 4 micrometers, feeds nutrient at the inlet, and excludes division, mechanics and detachment.

The study drives the engine's transport directly with a semi-implicit form of Monod uptake. Each cell $i$ reads and feeds the grid through a kernel $K_i$ of fixed physical radius, 4 micrometers, normalized so that $\sum_j K_{ij} V_j = 1$ over voxels of volume $V_j$. The nutrient it sees is $\bar c_i = \sum_j K_{ij} c_j V_j$. With maximum rate $\mu$ and Monod constant $K_M$, the cell's loss coefficient is

$$
a_i = \frac{\mu\,\pi r_i^2 l_i}{Y\,(K_M + \bar c_i)},
$$

evaluated at the start of the step. Transport then advances by backward Euler with the grid loss $\lambda_j = \sum_i a_i K_{ij}$, and each cell is credited with what the implicit solve removed on its behalf:

$$
U_i = \Delta t\, a_i \sum_j K_{ij}\, c_j^{\,n+1} V_j, \qquad \Delta B_i = Y\,U_i .
$$

Because the kernel keeps its physical size as the grid is refined, uptake does not sharpen into a point sink.

```console
uv run python scripts/run_nutrient_benchmarks.py --backend cpu --output build/nutrient-cpu.json
```

The script runs grid spacings of 2, 1 and 0.5 micrometers, two time steps and two flow-refresh intervals. For each it reports biomass gain, the depth at which nutrient falls to half its inlet value, and the residual of the balance between nutrient remaining, biomass gained divided by yield, and net boundary supply. It fails unless that residual is below $2 \times 10^{-4}$ of supply, upstream cells grow more than three times faster than downstream cells, and the gain changes by under 10% when the spacing is halved and under 2% when the time step or refresh interval is halved.

Passing shows that the coupling conserves nutrient and that growth limited by penetration is resolved at these settings. It does not calibrate the yield, the time scale or the resistance law, and its weak sensitivity to the refresh interval is a property of a slowly changing attached population. A model with stronger advection or moving cells needs its own refinement study, as the [numerics chapter](numerics.md) describes.

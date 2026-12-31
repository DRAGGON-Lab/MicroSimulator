# Signaling

Cells communicate through chemicals that leave one cell, diffuse through the medium, and enter another. This guide covers signals on the lattice, the exchange rule that keeps a chemical conserved as it crosses a membrane, three small communication models, and finally a quorum-sensing clock in a flowing trap, where signaling, flow, and growth all act together. The small models are in [`examples/tutorials/signaling.py`](../../examples/tutorials/signaling.py).

| Scenario | In the app |
| --- | --- |
| `single_gene` | A signal every cell makes |
| `communication` | Senders and receivers |
| `mutualism` | Two strains that feed each other |

All three use seed 42 and a time step of 0.01.

## Signals and the lattice

A `Signal` is a dissolved chemical. It lives on a `Lattice`, a regular grid of sites with an origin, a shape, and a spacing, and each site holds a concentration. A device's `carrying(signal, ms.Medium(diffusion=...))` puts the signal in the medium and gives it a diffusion coefficient. Devices such as `Layout` lay out their own lattice, and a `Chamber` takes one explicitly.

A strain touches a signal in three ways. Reading a signal in an expression gives the mean concentration around the cell, over a tent that reaches 2.5 cell radii from its center. `secretes(signal, rate)` and `consumes(signal, rate)` give an amount per unit time that the cell releases or takes up. `degrades(signal, rate)` makes the cell's biomass a first-order sink for the signal where the cell is.

The distinction between an amount and a concentration is what makes exchange conserve mass. A cell and a lattice site have different volumes, so the same number of molecules changes their concentrations by different amounts. Rates of `secretes` and `consumes` are amounts, and the engine divides by the volume of the receiving sites when it deposits them. The same weights serve reading and depositing, so what a cell takes from the lattice is exactly what the lattice loses.

## Exchange across a membrane

The first scenario has one pool $x$ inside each cell and one signal $s$ outside. Every cell makes $x$ at rate one, and the chemical crosses the membrane in proportion to the concentration difference and the cell's surface area $A$:

$$
J = 0.1\,(s - x)\,A.
$$

$J$ is an amount per unit time, positive into the cell. The model writes the flux once and uses it on both sides:

```python
uptake = 0.1 * (signal - inside) * ms.cell.surface_area

cell = (
    _strain("cell", (2.5, 3.0))
    .grows(2.0)
    .expresses(inside, 1.0 + uptake / SITE_VOLUME)
    .consumes(signal, uptake)
)
```

When the cell holds more than the medium around it, $J$ is negative: the cell loses concentration and the lattice gains the matching amount. A colony of such cells builds up a cloud of signal that is densest at its center.

Two planes at $y = \pm 16$ confine the cells to a strip. The lattice reaches one site past each wall, so a cell pressed against a wall still lies between two rows of sites. A cell that leaves the lattice altogether is an error, and the run stops with a message such as `signal sample is outside the z grid bound`. The strip has no walls in x, so a colony grown for long enough does leave, and the lattice has to be sized for the length of the run.

## Senders and receivers

The second scenario splits production and response between two strains. A sender makes the chemical and a red marker. A receiver makes nothing of its own, imports the chemical, and expresses a green reporter in response:

```python
receiver = (
    _strain("receiver", (2.5, 3.0))
    .grows(2.0)
    .expresses(inside, uptake / SITE_VOLUME)
    .expresses(reporter, inside * inside / (5.0e-5 + inside * inside))
    .consumes(signal, uptake)
)
```

The founders start twenty micrometers apart. Color the cells by **Strain** to tell the lineages apart, and by **Species level** to see the reporter light up in receivers near the senders first. A color range in the app follows the values on show unless it is set to **Fixed**. Fix it, or export the numbers, before comparing brightness between times or runs.

## Mutualism

In the third scenario each of two strains makes a chemical that the other needs. A strain's growth rate depends on its partner's product inside the cell:

```python
def growth(partner: ms.Species) -> ms.Expr:
    return 0.1 + 0.9 * partner / (0.1 + partner)
```

Each strain grows slowly alone and up to ten times faster where its partner's product is plentiful, which rewards mixing. The rule is phenomenological and involves no nutrient balance. To attribute intermixing to cooperation, compare against a control in which both strains grow at a constant rate.

## A quorum clock in a trap

[`examples/tutorials/danino_clock.py`](../../examples/tutorials/danino_clock.py) puts a gene circuit, a signal, and a device together. It is **Quorum clock in a trap** in the app, with seed 42 and a time step of 0.005. The circuit follows Danino et al., [Nature 463, 326–330 (2010)](https://www.nature.com/articles/nature08753). Its equations and constants are a teaching version and are not fitted to the paper's data.

Each cell makes LuxI, which synthesizes the signal AHL, and AiiA, which destroys it. AHL switches on both genes through a third-order Hill response, so the signal drives its own production and, with a delay, its own removal. AHL diffuses between cells, which lets the colony share one oscillation.

```python
.secretes(ahl, CLOCK_RATE * 8.0 * ms.max(luxi, 0.0) * ms.cell.volume)
.degrades(ahl, CLOCK_RATE * AHL_REMOVAL * ms.max(aiia, 0.0))
```

The device is a `Layout` of a channel 40 wide and 240 long and a trap 120 deep and 30 wide off its side halfway along, both 6 high. Medium brings nutrient past the mouth of the trap, AHL that diffuses out of the trap is carried downstream, and cells that escape are washed out. Growth follows the nutrient at each cell, and uptake draws the nutrient down, exactly as in the plain trap of [Devices and flow](devices-and-flow.md).

### What the clock needs in order to run

Three constants decide whether this model oscillates at all, and each can be reasoned about.

The Hill threshold must lie below the AHL level the circuit can reach. The same activation drives LuxI and AiiA, so their ratio is fixed by their decay constants, and with it the AHL level at which production balances removal. A threshold above that level can never be reached, at any cell density, and the circuit would sit at its basal state indefinitely.

The rate scale sets the period. Growth defines the unit of time, so what matters is the period measured in doublings. `CLOCK_RATE` multiplies every rate constant of the circuit, which leaves its fixed points where they are and divides its period.

The diffusion coefficient of AHL decides whether the trap oscillates as one. A patch of colony stays in phase with its neighbors only within about $\sqrt{D \cdot \text{period}}$ of them. With a period near one time unit and a trap 120 micrometers deep, $D$ has to be on the order of ten thousand. With a smaller value the trap breaks into patches that keep their own time.

No single cell keeps this clock. The population can start it only once it is dense enough for its signal to accumulate, so the trap is quiet while the colony grows. At seed 42 the highest AHL in the device is a tenth of the threshold at $t = 10.6$, where the trap holds two thousand cells, and the first pulse comes near $t = 13.8$ with the trap full at about two thousand seven hundred. The pulses then repeat every 1.15 time units for as long as the run continues. The colony doubles in about one time unit at this nutrient supply, so a cycle of the clock is close to a doubling. The back of the trap, which the stream reaches last, peaks about half again as high as the mouth and a step or two ahead of it, and the two rise and fall together.

### Why removal is declared as degradation

AiiA removes AHL in proportion to the AHL present. Written as `consumes`, that loss would be explicit, taken from the medium cell by cell, and stable only for small time steps. Written as `degrades`, it becomes a loss rate on the lattice, which the transport solve treats implicitly. The model refreshes that rate from the cells' current AiiA every ten steps with `refreshing_degradation_every`. The pulse of removal at the peak of each cycle is the stiffest process in the model, and it is what sets the time step.

## Time steps

The lattice steps by backward Euler, which treats diffusion, advection, and first-order losses implicitly and stays positive for stiff steps. It is first order in time, so a front carried by the flow spreads a little more with a longer step.

Exchange with cells is explicit: secretion and uptake are computed from the field at the start of the step. A large per-cell exchange rate can therefore require a smaller time step than transport does. The [transport chapter](../engine/transport.md) describes the schemes and their limits.

## Experiments

- Set the mutualists' growth to a constant and compare mixing at the same total cell count.
- Change the lattice spacing without changing a membrane flux, and explain why the concentration change at each site scales with the site's volume.
- Give the strip two ports, `ms.Port(ms.GridFace.Y_LOWER, speed=...)` and `ms.Port(ms.GridFace.Y_UPPER)`, so media flows along it, and state the concentrations entering and leaving in each `Medium`.
- Vary `FLOW_SPEED` in a copy of the clock and measure how the trap's retention of AHL, and with it the synchrony of the clock, responds.
- Disable production in a model and check conservation: the amount on the lattice plus the amount in the cells should change only through the boundaries.

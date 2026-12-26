# Swimming and chemotaxis

Many bacteria swim, and a cell that swims explores thousands of times more space in an hour than one that only grows. This guide gives a strain a swimming speed and a rate of tumbling, and then lets the rate depend on what a cell senses, which is all it takes for a population to climb a gradient. The model is [`examples/tutorials/chemotaxis.py`](../../examples/tutorials/chemotaxis.py), **Cells that climb a gradient** in the app, with time in seconds, seed 42 and a time step of 0.1.

## Runs and tumbles

*E. coli* swims along its own axis at about 20 µm/s. About once a second it stops, turns, and sets off in a direction that has little to do with the last. Two rules say so:

```python
swimmer = (
    ms.Strain("swimmer")
    .swims(20.0)
    .tumbles(1.0)
)
```

`swims` takes a speed and `tumbles` a rate, and both are expressions that a cell evaluates for itself at every step. A tumble turns the cell at once to a direction drawn from all directions alike. `tumbles_in_plane` draws it in the x/y plane, which suits a device too shallow to point upward in.

A run lasts $1/\alpha$ on average for a tumbling rate $\alpha$, and after many runs a cell of speed $v$ has spread as a particle of diffusivity $v^2/3\alpha$ would, or $v^2/2\alpha$ in a plane. At the numbers above that is 133 µm²/s, a few hundred times what the cell's Brownian motion gives it. A real tumble leaves a cell pointing somewhat the way it was going, by 68° on average for *E. coli*, so a measured run time gives a faster spread than this rule does. Lower the rate by about a third to allow for it.

The time step has to resolve a run. A cell tumbles at most once in a step, at its start, so a step of a tenth of a run is a good choice. A step is divided until no cell swims farther than its radius in a part of it, which keeps fast cells from passing through one another and makes the cost of a step rise with speed.

## Swimming is a force

A cell moves by pushing the fluid backward, and `swims` states the speed that push gives a cell that nothing else resists. A wall or a crowd of neighbors can therefore stop a swimmer, which then goes on pushing with a thrust of its drag times its speed, about 0.3 pN for *E. coli* in water. In a flow a cell moves at the sum of the fluid's velocity and its own, and the shear turns it as it turns any rod. [Mechanics](../engine/mechanics.md#cells-that-swim) gives the balance of forces.

State the fluid's viscosity in Pa·s, as `with_fluid(ms.Fluid(viscosity=1.0e-3))` does for water. The engine converts it to the model's time unit, so the same number serves a model in seconds and one in minutes. The viscosity does not change the speed of a free swimmer, and it sets how hard one pushes.

## Climbing a gradient

A bacterium is too short to compare its two ends. It compares what it meets now with what it met a moment ago, and when things are getting better it puts off its next tumble. Runs up the gradient then last longer than runs down it.

A model states this with the rules it already has. The cell holds a species that follows what its receptors report, with a delay, and the tumbling rate reads the difference:

```python
memory = ms.Species("remembered")
bound = attractant / (HALF_BOUND + attractant)

swimmer = (
    ms.Strain("swimmer")
    .swims(SPEED)
    .tumbles_in_plane(TUMBLE_RATE * ms.exp(-GAIN * (bound - memory)))
    .expresses(memory, (bound - memory) / MEMORY_TIME)
)
```

`bound` is the share of a cell's receptors that hold the attractant, which is the quantity that saturates: a cell in plenty cannot tell more from much more. Where what is bound exceeds what is remembered, the rate falls below `TUMBLE_RATE`.

The channel stands between fresh media on its left and media with the attractant on its right, both at the same pressure, so nothing flows and the attractant diffuses into an even gradient. The cells start spread evenly, with a mean position of 100 µm. After 20 seconds most of them are in the last quarter of the channel, and they stay there, swimming. Set the parameter `senses` to false and they stay spread over the whole channel however long the model runs.

For a small gain the climb can be predicted. Let the concentration rise at $G$ per unit length and the rate be $\alpha\,(1 - b\,(c - m))$ for a memory $m$ with time $\tau$. The cells drift at

$$
V = \frac{b\,v^2\,G}{3\,(\alpha + 1/\tau)} .
$$

[`test_motility.py`](../../python/tests/test_motility.py) holds the engine to this and to the spread of runs and tumbles, and the [Lean library](../../lean/MicroSimulator/Cells/Tumbling.lean) derives both.

## Limits

A tumble takes no time, and it takes no notice of neighbors: in a dense colony a cell that turns can land across another, and the contacts then push the two apart over the steps that follow. Cells do not swim in circles near a wall, do not align with the flow their neighbors make, and do not lose their heading to Brownian rotation, which for *E. coli* turns a run by about 30° in a second.

## Experiments

- Vary `MEMORY_TIME`. A memory much shorter than a run has nothing to compare, and one much longer remembers places the cell has long left.
- Let the cells consume the attractant with `consumes`, close both ports, and watch a band of cells follow the gradient they make.
- Make swimming cost something: let `grows` fall with the speed, and compare a strain that swims with one that does not where nutrient is patchy.

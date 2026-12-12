# Plasmids and contacts

Some biological state is counted in whole numbers, and some events happen only where two cells touch. This guide uses plasmid segregation to show how a model holds integer state that growth must not dilute, and conjugation to show rules that depend on a cell's neighbors. Both models are in the desktop app's library and run with seed 42 at a time step of 0.02.

In both examples, daughters turn slightly in the xy plane at division. Without this turn, the founders and all their descendants can stay aligned along the x axis. A small turn lets the contact forces spread the colony sideways.

## Plasmid segregation

[`examples/tutorials/plasmid_segregation.py`](../../examples/tutorials/plasmid_segregation.py), **Plasmid segregation** in the app, starts from one cell that carries five copies each of two incompatible plasmids, A and B. Before a cell divides, every copy is duplicated, and the $2N$ copies are dealt at random with exactly $N$ going to each daughter. Each daughter therefore keeps the same total, the copies of each kind are conserved between the two, and their proportions drift from one generation to the next until a lineage holds only one kind.

A plasmid count cannot be a `Species`. A species is a concentration, and growth would dilute five copies into a fraction of a copy before the cell divided. The counts are instead cell properties:

```python
a = ms.Property("A copies")
b = ms.Property("B copies")

def strain(name: str) -> ms.Strain:
    return (
        ms.Strain(name)
        .with_radius(0.5)
        .grows(1.0)
        .divides_at(ms.uniform(3.5, 4.0), ms.Jitter.XY)
        .partitioning([a, b])
        .reports(a_fraction, a / copies_per_cell)
        .reports(b_fraction, b / copies_per_cell)
    )
```

A `Property` is a number that each cell carries and only rules change. Growth leaves it alone, and `partitioning([a, b])` performs the doubling and the deal at division. The two `reports` rules copy each fraction into a species after every step so that the app can color cells by it. The reported species are for display, and the properties remain the state that segregation acts on.

The outcome is expressed through strains. Three strains share the same rules, and a cell changes strain when it loses a kind:

```python
only_a = strain("A only")
only_b = strain("B only")
mixed = (
    strain("both plasmids")
    .starting_with(a, first_count)
    .starting_with(b, copies_per_cell - first_count)
    .becomes(only_a, ms.when(b == 0))
    .becomes(only_b, ms.when(a == 0))
)
```

A cell that has lost a kind cannot regain it, so the two single-plasmid strains need no rule for leaving. Color the cells by **Strain** to watch sectors of each kind form and spread. One run is one realization of a random process. To estimate how often a kind fixes, run a set of seeds and compare a declared endpoint, such as the fraction of single-plasmid cells at a fixed colony size. `--parameter copies_per_cell=6` changes the total each cell carries.

Counts are exact in a checkpoint and can be read back by name:

```python
model = ms.Model.load("results/plasmids.json", ms.cpu())
a_counts = model.levels(ms.Property("A copies"))
```

## Contact graphs

Which cells touch is derived from the cells' geometry whenever it is needed. The engine underneath a model, `model.simulation`, returns it as a graph:

```python
simulation = model.simulation
graph = simulation.find_cell_contacts()
for cell in simulation.cells():
    neighbors = graph.neighbor_ids(cell.slot)
```

Two kinds of index appear here, and they are not interchangeable. A cell's stable ID identifies it for life, across checkpoints and after other cells are removed. A slot is the cell's position in the engine's arrays at this moment, and it is valid only for querying the graph it came from. Record IDs, and compute the graph again after any step.

`neighbor_ids` returns each neighbor once. Two parallel rods can touch along a line, which the mechanics represents as two contact points, but they are still one pair of neighbors. Contacts between a cell and a wall are held in a separate graph and never appear as neighbors.

## Conjugation

[`examples/tutorials/conjugation.py`](../../examples/tutorials/conjugation.py), **Conjugation on contact** in the app, has three strains with the same growth and division: recipients, donors, and transconjugants. One rule moves cells between them.

```python
donor = _strain("donor")
transconjugant = _strain("transconjugant")
recipient = _strain("recipient").becomes(
    transconjugant, ms.on_contact_with([donor, transconjugant], transfer_probability)
)
```

At each step, a recipient tests each neighbor that is a donor or a transconjugant, independently, and one success converts it. A transconjugant can then pass the plasmid on itself, so transfer spreads through the recipient population as a front. With one recipient and one donor ten micrometers apart, the first transconjugant appears by $t = 2$.

The update is simultaneous. Every cell reads its neighbors' strains as they stood at the start of the step, so a cell converted in a step cannot convert another until the next one, and the result does not depend on the order in which cells are visited.

`transfer_probability` is a probability per step, which ties it to the time step. Halving `dt` with the same probability doubles the rate of transfer in model time. To hold a physical rate $\lambda$ fixed across time steps, pass

$$
p(\Delta t) = 1 - e^{-\lambda\,\Delta t},
$$

computed for the `dt` the run uses.

## Experiments

- Estimate how often each plasmid fixes over a stated set of seeds.
- Run conjugation at two time steps, once with a fixed per-step probability and once with a fixed rate $\lambda$, and compare the transconjugant fraction at the same model time.
- Give donors a different growth rate and measure the transconjugant fraction at a fixed cell count.
- Export contact edges with the [analysis](analysis.md) tools and test whether transfer concentrates in cells with many neighbors.

<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/microsimulator-wordmark-dark.svg">
  <img src="docs/assets/microsimulator-wordmark-light.svg" alt="MicroSimulator" width="800">
</picture>

[Documentation](docs/README.md)&nbsp;&nbsp;&nbsp;|&nbsp;&nbsp;&nbsp;[Quickstart](docs/quickstart.md)&nbsp;&nbsp;&nbsp;|&nbsp;&nbsp;&nbsp;[Write a model](docs/writing-models.md)&nbsp;&nbsp;&nbsp;|&nbsp;&nbsp;&nbsp;[Desktop app](docs/desktop-app.md)

</div>

MicroSimulator simulates microbial populations in microfluidic devices. It follows every cell as it grows, divides, and pushes against its neighbors, and it solves the flow of medium through the device along with the nutrients and signals that the flow carries. The engine is a C++23 library with a one-to-one Python package, and it runs on a native CPU, Apple Metal, or NVIDIA CUDA backend, headlessly or in the desktop app.

## Example

With MicroSimulator, a model states what the cells do and where they live. This example is a microfluidic cell trap fed with nutrient by a flowing channel:

![The desktop app running the microfluidic trap: a colony filling the trap beside a flowing channel, with streamlines of the flow and the nutrient concentration drawn over the device](docs/assets/desktop-app-run.png)


The Python implementation of the model shown above:

```python
import microsimulator as ms

nutrient = ms.Signal("nutrient")

ecoli = (
    ms.Strain("E. coli")
    .grows(ms.monod(nutrient, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8))
)

# A channel 20 wide along y, and a trap 40 deep and 20 wide off its side.
# Media enters across the lower end at a mean speed of 20 and leaves across
# the upper end.
chip = (
    ms.Layout(
        boxes=[((0, 0, 0), (20, 120, 1.5)), ((20, 50, 0), (60, 70, 1.5))],
        size=(60, 120),
        ports=[ms.Port(ms.GridFace.Y_LOWER, speed=20.0), ms.Port(ms.GridFace.Y_UPPER)],
    )
    .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
    .removing_cells_where(ms.abs(ms.cell.y - 60) > 50)
)

model = (
    ms.Model.builder("trap")
    .seed(42)
    .inside(chip)
    .inoculate(ecoli, [ms.Founder(position=(55, 60, 0.75))])
    .mechanics(ms.Mechanics(load=ms.linear_load(200.0)))
    .resolving_flow_every(5, ms.FlowFeedback(max_volume_fraction=0.5))
    .build()
)

model.run(steps=1000, dt=0.02, output="trap.json")
model.positions(), model.growth_rates(), model.field(nutrient)
```

The colony fills the trap and spills into the channel, where the flow carries cells to the outlet. See [`examples/microfluidic_trap.py`](examples/microfluidic_trap.py) for the same model with its constants named and explained.

## Mathematics

The model behind MicroSimulator is [stated in Lean](docs/engine/formalization.md), a language whose compiler checks proofs. Every model that passes validation is proved to be [well-posed](docs/engine/well-posedness.md): its equations have exactly one solution for given random draws. The numerical method is proved to [converge](docs/engine/convergence.md) to that solution for every such model whose events are crossed cleanly.

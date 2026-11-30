<p align="center">
  <img src="https://raw.githubusercontent.com/DRAGGON-Lab/MicroSimulator/master/docs/assets/microsimulator-logo.png" alt="MicroSimulator" width="640">
</p>

MicroSimulator simulates microbial populations in microfluidic devices. It is a C++23 library that brings device geometry, steady fluid flow, solute transport, and individual-cell biology into one model, connecting the conditions in a channel or trap to colony growth, signaling, and washout. A Python package binds the library one to one, so a model reads the same in either language.

A model is declared as data: strains state what each kind of cell does, a device states where the cells live and what its medium carries, and the library runs the result on a native CPU, Apple Metal, or NVIDIA CUDA backend. Simulations can run headlessly or in the desktop app, which also composes models. Device geometry and flow are optional for standalone colony models.

## Modeling cells in devices

- **Device geometry:** describe traps, channels, and pillars with mechanical walls and solid masks that constrain cells and route solutes through the fluid space.
- **Flow and transport:** solve depth-averaged Hele-Shaw/Darcy flow in shallow devices or resolved Stokes-Brinkman flow on a staggered grid, then use the velocity field for conservative advection, diffusion, and reactions.
- **Growth and signaling:** combine nutrient uptake with conserved biochemical biomass, rod growth and division, contact mechanics, lineage, intracellular circuits, and diffusible signals.
- **Cells in flow:** model free-cell drift and rotation, flow feedback from moving or attached populations, and removal of cells at an outlet the model states.
- **Reproducible experiments:** inspect live simulations, resume versioned checkpoints, run parameter sweeps, and export Parquet/Zarr datasets for quantitative analysis.

The [documentation overview](docs/README.md) explains how these pieces fit together. The trap couples cell translation from contact mechanics to the shallow flow through an empirical relative drag law. The [flow benchmarks](docs/engine/flow.md#what-the-benchmarks-establish) and [nutrient study](docs/engine/growth.md#a-conservation-check) document numerical checks and refinement studies. Experimental calibration remains specific to each model.

## Quick start

MicroSimulator requires Python 3.12, CMake 3.25 or newer, Ninja, a C++23 compiler, and [uv](https://docs.astral.sh/uv/). The [desktop app](desktop/README.md) also requires Node.js, [pnpm](https://pnpm.io/), and Rust.

```console
git clone git@github.com:DRAGGON-Lab/MicroSimulator.git
cd MicroSimulator
uv sync --group dev
pnpm install
pnpm tauri dev
```

This starts the app. Open **Microfluidic trap** from its library, a cell trap supplied with nutrient through a flowing channel, and press **Play** to watch the colony fill the trap and spill into the channel, where the flow carries cells to the outlet. Choose `Growth rate` coloring to see the packed interior stop growing while the cells at the trap mouth keep dividing, and click a cell to inspect it.

The same model runs headlessly with `microsimulator run`, which saves a checkpoint that holds the whole model and can be continued without the model file:

```console
uv run microsimulator run \
  --model examples/microfluidic_trap.py \
  --backend cpu \
  --seed 42 \
  --steps 100 \
  --dt 0.02 \
  --output results/trap.json
```

Follow the [quickstart](docs/quickstart.md) to checkpoint and resume runs, or continue with [devices and flow](docs/guides/devices-and-flow.md) to explore walls, transport, growth, and washout.

## The model API

The trap from the quick start, in full ([`examples/microfluidic_trap.py`](examples/microfluidic_trap.py) is the same model with its constants named and explained):

```python
import microsimulator as ms

nutrient = ms.Signal("nutrient")

ecoli = (
    ms.Strain("E. coli")
    .grows(ms.monod(nutrient, rate=1.0, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
)

chip = (
    ms.TrapChannel(trap=(40, 20, 1.5), channel_width=20)
    .flowing(20.0)
    .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
    .washing_out_beyond(50.0)
)

model = (
    ms.Model.builder("trap")
    .seed(42)
    .inside(chip)
    .inoculate(ecoli, [ms.Founder(position=(35, 0, 0), length=3.5)])
    .mechanics(ms.Mechanics(flow_drift=True, load=ms.linear_load(200.0)))
    .resolving_flow_every(5, ms.FlowFeedback(drag=2.0, moving_biomass=True))
    .build()
)

model.run(steps=1000, dt=0.02, output="trap.json")
model.positions(), model.growth_rates(), model.field(nutrient)  # NumPy arrays
```

A strain says what a kind of cell does, a device says where the cells live and what its medium carries, and the builder puts them together. Rates are ordinary expressions (`nutrient / (5 + nutrient)`), and the library evaluates them for every cell natively, so no Python runs per step. The checkpoint holds the whole model: `ms.Model.load("trap.json")` continues it with no other code. The model is also a document, `model.definition`, whose format is specified in [`spec/`](spec/README.md); `ms.Model.from_definition(document)` builds a model from one, and `microsimulator run --definition` runs one.

[Write a model](docs/writing-models.md) covers the whole API in a few pages: every strain verb, the devices, expressions, gene circuits, interacting strains, and running from a script or the command line.

The library is C++23 and the Python package binds it one to one, so the same model compiles as a C++ program that links the library with `find_package(microsimulator)`. [Models in C++](docs/guides/cpp.md) shows that side.

## Examples

| Explore | Start with |
| --- | --- |
| Nutrient delivery, colony growth, and washout in a trap | [Microfluidic trap](examples/microfluidic_trap.py) |
| Flow around pillars, attached founders, and released daughters | [Pillar channel](examples/tutorials/pillar_channel.py) |
| A quorum-sensing clock in a flowing device | [Danino clock](examples/tutorials/danino_clock.py) |
| A single biopixel trap with documented dimensions and CAD provenance | [Biopixel trap](docs/guides/devices-and-flow.md#a-biopixel-trap-from-published-dimensions) |
| Nutrient penetration, biomass gain, and conservation | [Controlled nutrient study](docs/engine/growth.md#a-conservation-check) |
| The same models as C++ programs | [C++ examples](examples/cpp) |

The [guides](docs/README.md#where-to-start) also cover growth, gene circuits, signaling, plasmids, contacts, and analysis. Device examples state their geometry, units, and modeling assumptions alongside the runnable code.

## Backend status

| Backend | Status | Role |
| --- | --- | --- |
| CPU | Feature complete | Portable execution and numerical reference |
| Apple Metal | Feature complete | Native Apple GPU execution |
| NVIDIA CUDA | Under active development | Native NVIDIA GPU execution |

Both flow solvers have native CPU, Metal, and CUDA implementations. CPU and Metal support the complete current modeling workflow. CUDA compilation is checked, while NVIDIA runtime and application validation remain required for supported status. The [validation policy](docs/development/validation.md) defines the hardware and application acceptance criteria.

## Documentation

| Topic | Entry point |
| --- | --- |
| A first run | [Quickstart](docs/quickstart.md) |
| Writing a model | [Write a model](docs/writing-models.md) |
| Microfluidics | [Devices and flow](docs/guides/devices-and-flow.md) |
| The C++ library | [Models in C++](docs/guides/cpp.md) |
| Models in TypeScript | [TypeScript model API](typescript/README.md) |
| Running documents from Rust or C | [Sessions for Rust](rust/README.md) |
| How the engine works | [How the engine is built](docs/engine/architecture.md) |
| Numerical guarantees | [What agrees exactly and what within tolerance](docs/engine/numerics.md) |
| GPU environments | [Metal](environments/metal/README.md) and [CUDA](environments/cuda/README.md) setup |
| Analysis | [From checkpoints to tables](docs/guides/analysis.md) |
| Formats | [Model and Run documents](docs/reference/model-documents.md), [checkpoints](docs/reference/checkpoints.md), and [frames](docs/reference/frames.md) |
| Development | [Testing and validation](docs/development/validation.md) |

The complete documentation index is available at [`docs/README.md`](docs/README.md). The same documents are published at [microsimulator.org](https://microsimulator.org/docs), by the site in [`website/`](website/README.md).

## License

MicroSimulator is available under the [MIT License](LICENSE).

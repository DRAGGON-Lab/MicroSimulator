# Run, inspect, and resume a tutorial

Start with a cell trap supplied by a flowing nutrient channel. This model combines device walls, a steady flow solve, solute transport, nutrient-dependent growth, and cell motion. The [microfluidics tutorial](microfluidics.md) explains the model, and the [modeling guide](../microfluidics.md) introduces the broader workflow.

For backend selection, PowerShell syntax, quoted JSON parameters, and paths with spaces, see [tutorial commands by backend and shell](commands.md#choose-a-shell). Multiline commands on this page use POSIX shell backslashes; the guide provides the PowerShell equivalents and [explicit CPU, Metal, and CUDA trap launches](commands.md#run-the-same-trap-on-cpu-metal-or-cuda).

## Prepare the workspace

MicroSimulator requires Python 3.12, CMake, Ninja, a C++23 compiler, and `uv`. From the repository root:

```console
uv sync --group dev --extra analysis
uv run microsimulator devices
uv run pytest
```

The CPU backend is the portable reference. On a supported Mac, `metal` is the feature-complete native GPU choice. CUDA tutorials should be treated as development validation until the project status table says otherwise. Every command selects its backend explicitly; no tutorial silently falls back.

The [desktop app](../../desktop/README.md) shows a run as it happens. It also needs Node.js, [pnpm](https://pnpm.io/), and Rust. Start it from the repository root:

```console
pnpm install
pnpm desktop:dev
```

## Run a deterministic model

Run the trap on the CPU backend and save a checkpoint every 20 steps:

```console
uv run microsimulator run \
  --model examples/microfluidic_trap.py \
  --backend cpu \
  --seed 42 \
  --steps 100 \
  --dt 0.02 \
  --checkpoint-every 20 \
  --output results/tutorial-trap.json
```

The seed belongs to the model. Every random draw is computed from it: the length each cell divides at, daughter-axis jitter, inherited species levels, plasmid partitioning, and conjugation events where applicable. A run with the same seed repeats exactly on a backend, whatever the number of threads. The checkpoint records the model's whole definition with its seed, as a [Run document](../formats/model-v1alpha1.md), the count of completed steps, the simulation state, and run provenance: the model file's path and digest, the seed, and the parameters.

Other tutorials expose JSON-valued model parameters. A string needs JSON quotes inside the shell argument. For example, the biophysics tutorial uses a `scenario` parameter; add `--stop-cell-count` to bound the colony size:

```console
uv run microsimulator run \
  --model examples/tutorials/biophysics.py \
  --parameter scenario='"competition"' \
  --backend cpu \
  --seed 7 \
  --steps 1000 \
  --dt 0.02 \
  --stop-cell-count 256 \
  --output results/competition.json
```

The maximum step count is still required so a non-growing model always terminates.

## Watch a run

In the app, open **Microfluidic trap** from the library. Under **Settings**, set the seed to 42 and leave the time step at 0.02, then press **Start run** and **Play**.

The bar under the stage plays, pauses, takes one step, returns to step zero, and saves a checkpoint. Pausing keeps the run where it is, and returning to step zero rebuilds the model as the run began. For the trap, open **Display**, show a slice of the nutrient signal, and color the cells by **Growth rate** to see the population alongside its environment. Other models can color by **Species level** for what is inside a cell, or by **Strain**. Clicking a cell shows its stable ID, lineage parent, geometry, strain, growth rate, and species levels under **Cell**.

The app opens documents, not Python files. To watch a model of your own, write it as a Run document and open that with **Open a document**:

```console
uv run microsimulator export-definition \
  --model examples/microfluidic_trap.py \
  --seed 42 \
  --kind run \
  --output results/trap.run.json
```

**Continue a checkpoint** opens a checkpoint that `microsimulator run` or the app saved, such as `results/tutorial-trap.json` from above, and carries on from its state.

## Resume exactly

A checkpoint holds its whole model: the strains, the device, the seed, and the state of every cell and signal. `--resume` continues it without the model file, and executes no Python model code. Do not pass `--model` or `--parameter` with `--resume`; both are rejected. Omit `--seed`, which applies only when a model is built. The step count below is additional, and the timestep is stated again:

```console
uv run microsimulator run \
  --resume results/tutorial-trap.json \
  --backend cpu \
  --steps 100 \
  --dt 0.02 \
  --output results/trap-resumed.json
```

The resumed run reaches the same state as one uninterrupted 200-step run. Any available backend can continue a checkpoint; results across backends agree within the project's numerical tolerances, not bit for bit.

Do not add `--overwrite` casually. Runs fail before mutation when a final or planned periodic output already exists.

## Read a model file

A model file defines `build(context)` and returns a `Model`. [Write a model](writing-models.md) covers the API in full. [`examples/microfluidic_trap.py`](../../examples/microfluidic_trap.py) has the four parts most models have:

1. symbols that name what the model computes with, such as `ms.Signal("nutrient")`;
2. strains, each a kind of cell with verbs for what it does;
3. a device, which lays out walls, lattice, boundaries, and flow, and states what its medium carries; and
4. a builder that puts the strains in the device with their founders and options.

```python
def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    ecoli = (
        ms.Strain("E. coli")
        .with_radius(CELL_RADIUS)
        .grows(ms.monod(nutrient, rate=BASE_GROWTH_RATE, half=NUTRIENT_K))
        .consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))
        .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
    )
    chip = (
        ms.TrapChannel(trap=TRAP, channel_width=CHANNEL_WIDTH, channel_length=CHANNEL_LENGTH)
        .flowing(FLOW_SPEED)
        .carrying(
            nutrient,
            ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
        )
        .washing_out_beyond(WASHOUT_Y)
        .resolved_at(SPACING)
    )
    founder = ms.Founder(position=(TRAP[0] - 5.0, 0.0, 0.0), length=3.5)
    return (
        ms.Model.builder("microfluidic trap")
        .on(context.on)
        .seed(context.seed)
        .inside(chip)
        .inoculate(ecoli, [founder])
        .mechanics(ms.Mechanics(flow_drift=True, load=ms.linear_load(GROWTH_STALL_LOAD)))
        .resolving_flow_every(
            RESOLVE_INTERVAL,
            ms.FlowFeedback(
                drag=DRAG_COEFFICIENT,
                max_volume_fraction=MAX_VOLUME_FRACTION,
                moving_biomass=True,
            ),
        )
        .reserving(2_000)
        .build()
    )
```

`context.on` is the backend and device the command line selected, `context.seed` is `--seed`, and `context.parameters` holds the `--parameter` values. `build` checks the whole declaration once and names what is wrong, for example a strain that reads a signal no device carries.

Rates and conditions are expressions over the model's symbols and the terminals of `ms.cell`, such as `ms.cell.length >= 4.0`. They are data stored in the checkpoint, and each backend evaluates them for every cell through its own implementation. No Python runs during a step, and a model file never supplies C, MSL, or CUDA source.

The same model is a script when that is more convenient: build a `ModelContext`, call `build`, and drive the model with `model.run(steps=..., dt=...)`, reading `model.cell_count`, `model.lengths()`, or `model.field(nutrient)` between runs. [Models in C++](cpp.md) lists every strain verb and device, which Python binds under the same names.

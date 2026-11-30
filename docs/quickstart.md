# Quickstart

This page takes you from a fresh checkout to a running model: a trap of *E. coli* fed by a flowing nutrient channel. You will run it from the command line, watch it in the desktop app, and continue it from a checkpoint. Every command runs from the repository root.

## Install

MicroSimulator needs Python 3.12, CMake, Ninja, a C++23 compiler, and [`uv`](https://docs.astral.sh/uv/). Build the package and list the devices it can run on:

```console
uv sync --group dev --extra analysis
uv run microsimulator devices
```

`devices` prints one line for each backend and device this build can use, such as `cpu:0` or `metal:0`. The CPU backend is always present and is the numerical reference. Metal is the GPU backend on a Mac, and CUDA is the NVIDIA backend; the [Metal](../environments/metal/README.md) and [CUDA](../environments/cuda/README.md) notes cover their setup. Every command names its backend, and asking for one that is not available is an error. A run never falls back to the CPU silently.

## Run the trap

Run [`examples/microfluidic_trap.py`](../examples/microfluidic_trap.py) for 100 steps and save a checkpoint every 20:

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

`--model` names a Python file that declares the model, and [Write a model](writing-models.md) explains what is in it. `--dt` is the time step and `--steps` the number of steps to take, so this run covers two units of model time. The run writes `results/tutorial-trap.json` when it finishes, and a file such as `results/tutorial-trap.step-00000020.json` at each periodic checkpoint.

The seed belongs to the model. Every random draw follows from it: the length at which each cell divides, the small turn a daughter's axis takes, and any stochastic rule a strain declares. A run with the same seed therefore repeats exactly on a backend, whatever the number of threads.

A run refuses to replace a file that exists. Choose a new `--output` for a second run, or pass `--overwrite` when replacing the first is what you intend.

## Watch it

The [desktop app](desktop-app.md) shows a run as it happens. It also needs Node.js, [pnpm](https://pnpm.io/), and Rust:

```console
pnpm install
pnpm tauri dev
```

Open **Microfluidic trap** from the library. Under **Engine**, set the seed to 42, leave the time step at 0.02, and press **Play**. The bar under the stage plays, pauses, takes single steps, returns to step zero, and saves a checkpoint.

To see the colony beside its environment, open **Display**, show a slice of the nutrient signal, and color the cells by **Growth rate**. The cells at the mouth of the trap grow fastest, because nutrient reaches them first. Clicking a cell shows its stable ID, its parent, its geometry, its strain, and the species it holds.

The app opens documents, not Python files. **Continue a checkpoint** opens any checkpoint that `microsimulator run` or the app saved, including the one from the previous section. To open a model of your own from step zero, write it as a [Run document](reference/model-documents.md) and choose **Open a document**:

```console
uv run microsimulator export-definition \
  --model examples/microfluidic_trap.py \
  --seed 42 \
  --kind run \
  --output results/trap.run.json
```

## Resume it

A checkpoint holds its whole model, meaning the strains, the device, and the seed, beside the state of every cell and signal. `--resume` continues from the file alone:

```console
uv run microsimulator run \
  --resume results/tutorial-trap.json \
  --backend cpu \
  --steps 100 \
  --dt 0.02 \
  --output results/trap-resumed.json
```

No model file is read and no model code runs, so `--model`, `--parameter`, and `--seed` do not apply here, and the first two are rejected. `--steps` counts additional steps. With the same time step, the resumed run ends in the same state as one uninterrupted run of 200 steps. Any available backend can continue a checkpoint written on another; results then agree within the engine's [numerical tolerances](engine/numerics.md), not bit for bit.

## Change a parameter

Some models read parameters. `--parameter NAME=JSON` sets one, and a string value needs its JSON quotes inside the shell's own:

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

`--stop-cell-count` ends the run once the colony reaches that size. `--steps` is still required as an upper bound, so that a model that never grows still terminates. The [command line reference](reference/command-line.md) has the same commands for PowerShell and for each backend, and covers paths that contain spaces.

## Next

[Write a model](writing-models.md) builds this trap from nothing in about thirty lines. [Devices and flow](guides/devices-and-flow.md) explains what the trap is doing and how to change it, and [Analysis](guides/analysis.md) turns the checkpoints you just wrote into tables.

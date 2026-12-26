# Command line

The `microsimulator` command builds a model, runs it, and writes checkpoints. This page specifies how to choose a backend, how to pass arguments correctly from POSIX shells and from PowerShell, and the three sources a run can start from: a model file, a checkpoint, or a document. Run every command from the repository root. The [quickstart](../quickstart.md) is the gentler introduction.

## Install and list devices

Install Python 3.12, `uv`, CMake, Ninja, and a C++23 compiler, then build the package:

```console
uv sync --locked --group dev
```

The commands on this page use `uv run --no-sync`, so that running one never changes the environment. Run the sync again after changing dependencies or checking out another version.

<!-- tutorial-command: devices -->
```console
uv run --no-sync microsimulator devices
```

<!-- tutorial-command: devices-json -->
```console
uv run --no-sync microsimulator devices --json
```

An entry such as `metal:0` names the backend `metal` and device index 0. `--backend` selects `cpu`, `metal`, or `cuda`, and `--device-index` selects a device within it, starting from zero. Metal needs macOS and an Apple GPU, and CUDA needs a CUDA-enabled build with an NVIDIA GPU and driver. The [Metal](../../environments/metal/README.md) and [CUDA](../../environments/cuda/README.md) notes cover their setup.

`devices` reports what this installation can construct. It says nothing about whether a backend has passed its conformance tests, which [testing and validation](../development/validation.md) records. Requesting a backend or device that is not available fails with a message such as `backend cuda device 0 is unavailable (0 device(s) found)` and a nonzero exit status. A run never falls back to another backend.

## Shells

Single-line `console` commands on this page work unchanged in `sh`, Bash, Zsh, and PowerShell 7.3 or newer. Multiline commands differ: a POSIX shell continues a line with a trailing backslash and PowerShell with a trailing backtick, and either must be the last character on its line.

PowerShell needs its standard argument-passing mode, set once per session, for JSON arguments to arrive intact:

<!-- tutorial-command: powershell-mode -->
```powershell
$PSNativeCommandArgumentPassing = 'Standard'
```

On Windows these commands are tested with PowerShell 7.3 or newer (`pwsh`). Windows PowerShell 5.1 and Command Prompt quote JSON differently and are not supported.

## Run from a model file

`--model FILE` builds a model from a Python file that defines `build(context)`. The same file runs on any backend, and only `--backend` and the output name change:

<!-- tutorial-command: trap-cpu -->
```console
uv run --no-sync microsimulator run --model examples/microfluidic_trap.py --backend cpu --device-index 0 --seed 42 --steps 100 --dt 0.02 --checkpoint-every 20 --output "results/tutorial runs/trap-cpu.json"
```

<!-- tutorial-command: trap-metal -->
```console
uv run --no-sync microsimulator run --model examples/microfluidic_trap.py --backend metal --device-index 0 --seed 42 --steps 100 --dt 0.02 --checkpoint-every 20 --output "results/tutorial runs/trap-metal.json"
```

<!-- tutorial-command: trap-cuda -->
```console
uv run --no-sync microsimulator run --model examples/microfluidic_trap.py --backend cuda --device-index 0 --seed 42 --steps 100 --dt 0.02 --checkpoint-every 20 --output "results/tutorial runs/trap-cuda.json"
```

The output path here contains a space, so it is quoted. Parent directories are created as needed. The final output and every periodic checkpoint must be new files, and a run that would replace one stops before it starts unless `--overwrite` is given. The same seed defines the same experiment on every backend, and results from different backends agree within the engine's [numerical tolerances](../engine/numerics.md), not byte for byte.

### Parameters

`--parameter NAME=JSON` sets one entry of the model's parameters and can be repeated. The value is JSON, so a string needs double quotes that survive the shell: `'scenario="basics"'` arrives as `scenario="basics"`, and a bare `scenario=basics` is rejected as invalid JSON. Numbers and Booleans need no quoting, as in `--parameter copies_per_cell=6`.

The following example copies a model to a path that contains spaces and runs its `basics` scenario. The two pairs of blocks describe the same run, so use the pair for your shell.

For `sh`, Bash, or Zsh:

<!-- tutorial-command: copy-posix -->
```sh
mkdir -p "results/tutorial models"
cp examples/tutorials/biophysics.py "results/tutorial models/biophysics.py"
```

<!-- tutorial-command: basics-posix -->
```sh
uv run --no-sync microsimulator run \
  --model "results/tutorial models/biophysics.py" \
  --parameter 'scenario="basics"' \
  --backend cpu --device-index 0 --seed 42 \
  --steps 10 --dt 0.02 \
  --output "results/tutorial runs/basics.json"
```

For PowerShell:

<!-- tutorial-command: copy-powershell -->
```powershell
New-Item -ItemType Directory -Force "results/tutorial models" | Out-Null
Copy-Item examples/tutorials/biophysics.py "results/tutorial models/biophysics.py"
```

<!-- tutorial-command: basics-powershell -->
```powershell
uv run --no-sync microsimulator run `
  --model "results/tutorial models/biophysics.py" `
  --parameter 'scenario="basics"' `
  --backend cpu --device-index 0 --seed 42 `
  --steps 10 --dt 0.02 `
  --output "results/tutorial runs/basics.json"
```

On Windows, forward slashes in these paths are accepted.

## Resume from a checkpoint

`--resume FILE` continues a checkpoint, and the checkpoint is the only input:

<!-- tutorial-command: resume-basics -->
```console
uv run --no-sync microsimulator run --resume "results/tutorial runs/basics.json" --backend cpu --device-index 0 --steps 10 --dt 0.02 --output "results/tutorial runs/basics-resumed.json"
```

<!-- tutorial-command: resume-trap -->
```console
uv run --no-sync microsimulator run --resume "results/tutorial runs/trap-cpu.json" --backend cpu --device-index 0 --steps 100 --dt 0.02 --output "results/tutorial runs/trap-cpu-resumed.json"
```

A [checkpoint](checkpoints.md) records the model as data beside the state of every cell and signal. Resuming rebuilds the model from that record and runs no model file, so the file that built it may have changed or moved since. The parameters chosen when the model was built are already part of it.

Three flags therefore do not apply. `--model` with `--resume` is rejected with `a checkpoint holds its whole model; pass --resume without --model`, and `--parameter` with `--parameter is only valid with --model`. `--seed` belongs to building a model and does not change a checkpoint's seed.

`--steps` counts additional steps, and `--dt` is stated again. With the original time step, the resumed run reaches the same state as one uninterrupted run. Any available backend can continue a checkpoint written by another. The resumed output records the path and SHA-256 digest of the checkpoint it continued.

## Run from a document

A model can also be written out as a document, checked, and run with no Python model code:

```console
uv run --no-sync microsimulator export-definition --model examples/microfluidic_trap.py --seed 42 --kind run --output "results/tutorial runs/trap.run.json"
uv run --no-sync microsimulator validate "results/tutorial runs/trap.run.json"
uv run --no-sync microsimulator run --definition "results/tutorial runs/trap.run.json" --steps 100 --dt 0.02 --output "results/tutorial runs/trap-from-document.json"
```

`export-definition --kind model` writes a [Model document](model-documents.md) alone, and `--kind run` writes a Run document that holds the model with its seed. `validate` prints each problem with the path of the member at fault and exits with status 2. A document that passes describes a [well-posed](../development/well-posedness.md) model, one with a single finite outcome for its start and its random draws.

`--definition` cannot be combined with `--model`, `--resume`, or `--parameter`. A Run document can state the seed, backend, time step, stopping rule, checkpoint cadence, and output path. Flags override what the document states, and `--steps`, `--dt`, and `--output` are required only when the document leaves them out. A relative output path in a document is relative to the document's own location.

## Stopping rules and analysis export

`--steps` is always an upper bound on the run. `--stop-cell-count N` ends the run earlier, once the colony reaches `N` cells.

`export-analysis` takes one or more checkpoints and an `--output` directory and writes an [analysis dataset](datasets.md). `--contacts` adds the contact table. [Analysis](../guides/analysis.md) shows the command in use.

## How these commands are tested

[`test_tutorial_commands.py`](../../python/tests/test_tutorial_commands.py) reads the marked command blocks on this page and executes them through each installed shell, in a working directory whose path contains spaces. It checks device discovery, the trap on each available backend, the error for an unavailable backend, JSON string parameters, quoted paths, and that a resumed run equals an uninterrupted one. These tests establish that the commands behave as written. They do not stand in for a backend's conformance tests, which [testing and validation](../development/validation.md) describes.

# Checkpoints

A checkpoint is one file that holds a run at an instant: the model's whole definition and the state of every cell and signal. `microsimulator run` writes them, the desktop app saves and continues them, and the analysis and replay exporters read them. This page describes what the file contains, how it is checked when loaded, and what resuming from it guarantees.

## What a checkpoint holds

A checkpoint is data only. It contains no source text, callback, or pickled object, and loading one imports no module and runs no model code. Everything needed to continue is stated as values:

| Part | Contents |
| --- | --- |
| Time | The simulation time. |
| Cells | Every active cell in compact slot order: stable identifier, geometry, the length its axial load has pressed out of it, attributes, whether mechanics holds it fixed, species levels, and the cell properties daughters inherit. |
| Lineage | The complete parent map, including ancestors that are no longer active, and the next cell identifier to allocate. |
| Links | The mechanics version, cell, pole, surface ID, anchor and count. Version 2 also stores accumulated hazards, thresholds and event counters for binding and release, including dormant groups. The solver recomputes tension. |
| Constraints | The plane, sphere, box, and cylinder constraints, and the next constraint identifier. |
| Chemistry | The species rate plan and its outputs, and the coupled cell and grid rate plan when the model has one. |
| Signal grid | When the model has one: its specification, integration kind and solver parameters, affine source and loss field, obstacle mask, face velocity field, and the full concentration field. |
| Controller | For a model, the record `{"kind": "microsimulator-model", "version": 5, "completed_steps": N, "reservoirs": [...], "flow": {...}, "definition": {...}}`. Its `definition` is the model's [Run document](model-documents.md) with the Model inline, and `reservoirs` holds the concentration of every signal in each reservoir of the environment, in the order of its reservoirs and signals. `flow` holds the steps since the flow was solved around the cells and what the cells exerted on it then, so a run resumes between solves, and under `fluid` the motion of a fluid with inertia: its velocity on every face of the lattice now and one fluid step earlier, that step, and whether it has become steady. `fluid` also holds, for any layout with ports, what each port last carried and the speed or pressure each port holds at present, so a run resumes with the values its flow was solved for. It is `null` for a bare simulation. |
| Channel metadata | `channel_metadata` with ordered `species` and `signals` arrays of display names. Each entry is a string or null, and each array is as long as the simulation's channel count. |
| Provenance | The producer, the backend that wrote the file, and whatever the caller supplied, such as the model file's path and digest. |

Identifier counters are stored and never inferred. The largest identifier among living cells says nothing about cells that have been removed, so the file records the exact next identifier and a resumed run allocates as the original would have.

Anything a backend can rebuild is left out: device buffers, command queues, compiled pipelines, contact graphs, and mechanics workspaces. The selected backend reconstructs them on first use.

## The file

A checkpoint is UTF-8 JSON with `format` set to `microsimulator-checkpoint`. Writers use version 14. Readers also accept version 13 under the original mechanical laws. The legacy format lacks surface identities and event clocks. Switching to mechanics version 2 on restart is rejected. Saving a loaded version 13 file writes version 14 with mechanics version 1.

The simulation payload, the controller, and the channel metadata each carry a SHA-256 digest under `integrity`. A digest covers the payload's RFC 8785 canonical JSON, with integers written as their exact decimal digits across the signed and unsigned 64-bit ranges. It is computed from the parsed values, so reformatting a file leaves it valid. The digests detect corruption. They are not signatures and say nothing about who wrote a file, so provenance remains untrusted text that a program escapes before showing it.

Files are written to a temporary sibling, flushed, and renamed into place, so a reader never sees a partial checkpoint. `microsimulator run` refuses to write over an existing output unless given `--overwrite`.

## What loading rejects

Loading validates the whole file before any state is used. It rejects:

- text that is not strict JSON, duplicate keys, and non-finite numbers;
- unknown or missing members;
- any format version other than 13 or 14,
- files larger than 1 GiB;
- a digest that does not match its payload; and
- state that fails the engine's domain checks, such as a species array of the wrong length.

## Resuming

A checkpoint continues without the file that built it. `microsimulator run --resume` and `ms_session_load` rebuild the model from the stored Run document, restore the state, and step on. The [quickstart](../quickstart.md) walks through it.

Immediately after a restore, every stored integer and floating-point value equals the saved one exactly. On the CPU backend, a run resumed from a checkpoint reaches the same state as the uninterrupted run, bit for bit. A checkpoint written on one backend loads on any other, and on any device: the source backend's name and device index are provenance, and the caller chooses where to continue. Across backends the continued run agrees with the CPU within each operation's stated tolerance, as the [numerical contract](../engine/numerics.md) defines, and is not bitwise equal.

## In code

The C++ core implements the format in `microsimulator/checkpoint_file.hpp`, so a C++ program saves and restores checkpoints with no Python in the process. The core stores and digests the controller and provenance without interpreting them.

In Python, `load_checkpoint_bundle` returns the simulation together with its controller and channel metadata, and reads the names without running model code. `load_checkpoint` returns the simulation alone, and refuses a file whose controller or named channels it would otherwise discard.

Checkpoints are exact and safe to parse, but JSON is slow to scan across a long run. For measurement, export them to [analysis datasets](datasets.md). For viewing, export them to a [replay bundle](frames.md#replay-bundles).

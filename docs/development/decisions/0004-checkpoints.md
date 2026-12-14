# ADR 0004: versioned data-only checkpoints

- Status: accepted
- Date: 2026-08-15
- Amended: 2026-12-13

## Context

A checkpoint built from Python pickle files of live objects and model source text executes arbitrary Python on load. Reconstructing the next cell identifier from the active cells loses the true allocation frontier when the largest allocated cells are no longer active, and a format whose saved fields vary with the configured integrator and signaling model cannot be validated against one schema.

MicroSimulator needs reproducible restart files that can cross CPU, Metal, and CUDA hosts without serializing device resources or executable model code.

## Decision

[Checkpoint format 14](../../../cpp/include/microsimulator/checkpoint_file.hpp) uses UTF-8 JSON with the identifier `microsimulator-checkpoint`. The outer format identifies the stored state. It never selects a mechanical law.

The [checkpoint reference](../../reference/checkpoints.md#what-a-checkpoint-holds) lists the fields. Exact continuation requires the following state.

- Simulation time, active cells in compact slot order, stable IDs, geometry, reversible compression, growth rates, fixed flags, species levels and properties.
- The parent map including inactive ancestors, the next cell ID, typed constraints and the next constraint ID.
- Each attachment group's cell, pole, surface ID, face, anchor, anchor rounding residual and link count. Both binding and release store the accumulated hazard, threshold and event counter. An empty group can still have a pending clock. [ADR 0040](0040-effective-mechanics.md) explains why the next event depends on this history.
- The species rate plan and outputs, the optional signal grid with its state and solver settings, and the optional coupled rate plan.
- Ordered species and signal labels, with a string or null for each channel, plus the producer, source backend and caller-supplied provenance.

A bare simulation uses a null controller. The [native model](0032-native-model.md) writes a `microsimulator-model` controller with [schema 5](../../../cpp/include/microsimulator/model.hpp). Its `definition` contains the [Run document](../../../spec/v1alpha1/run.md) with the model inline. It also records `completed_steps`, the reservoir concentrations and the flow state needed to resume between flow solves. The model validates its own controller schema independently of the outer format.

The simulation payload, the controller payload, and the channel metadata each carry a SHA-256 digest under `integrity`. A digest covers the payload's canonical JSON: RFC 8785 member order, string escaping, and number formatting, with an integer written as its exact decimal digits. Integers span the signed and unsigned 64-bit ranges. The digest is computed from the parsed values, so reformatting a file does not invalidate it.

The [C++ file codec](../../../cpp/core/checkpoint_file.cpp) handles encoding, domain checks, digests and file replacement. It treats the controller and provenance as data. The [model](../../../cpp/core/model.cpp) interprets the controller on resume. In Python, `load_checkpoint_bundle` preserves the controller and channel labels. The simulation-only `load_checkpoint` refuses a file if it would discard a controller or named channels.

Native channel counts are not capped by the scene format's 4096-channel presentation budget; checkpoint metadata always holds explicit count-matched arrays.

Files are written to a temporary sibling, flushed, and atomically replaced. Loading rejects text that is not strict JSON, duplicate keys, non-finite numbers, unknown or missing fields, any format version other than 14, files over 1 GiB, digest mismatches, and any state that fails native domain validation. No module is imported and no source text, callback, pickle opcode, or other executable representation is accepted.

Device buffers, command queues, streams, compiled pipelines, contact graphs, and mechanics workspaces are deliberately excluded. They are derived caches and are reconstructed lazily by the selected backend. A checkpoint written by one backend may therefore be restored on another backend and device. Callers choose the target device. The source backend name and device index record where the file originated.

## Exact-resume meaning

Immediately after restore, all persisted integers and IEEE-754 cell and time values match the saved host state exactly. Subsequent CPU execution is tested for exact continuation. GPU continuation must meet each operation's numerical tolerance against the CPU reference. Cross-device results can differ in their last bits.

The digest detects accidental corruption but is not an authenticity signature. Untrusted provenance remains untrusted data and must be escaped by downstream renderers. A reader never guesses the meaning of another schema: it accepts exactly the format version it implements.

## Consequences

- Checkpoints are portable, inspectable, and safe to parse as data.
- Restart preserves allocation counters, lineage, model equations and pending attachment events.
- A format 13 file lacks the surface identities and clocks required to resume. Changing its header cannot reconstruct them. Start a new run from the original Model or Run document.
- A schema change requires a new format version, and files of any other version are rejected.
- C++ programs save and restore checkpoints without Python.

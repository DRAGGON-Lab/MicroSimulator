# How the engine is built

MicroSimulator is a C++23 library with three compute backends and several ways in: C++, Python, the command line, and the desktop app. This page describes the structure they share, because it explains most of what a user observes: why a checkpoint resumes without its model file, why a run repeats exactly from a seed, and why the same model runs on a laptop CPU or a GPU without being rewritten. The other pages in this section, on [flow](flow.md), [transport](transport.md), [mechanics](mechanics.md), [growth](growth.md), and [numerics](numerics.md), each describe one part of a step and assume the picture given here.

Three ideas carry that picture. A model is declared as data. The engine owns the state and advances it natively, with no code from the model's author running inside a step. The CPU backend is the readable reference, and Metal and CUDA are independent native implementations of the same contract.

## A model is data

A `Model` is assembled by a `ModelBuilder` from three kinds of value. A `Strain` states what a kind of cell does, in verbs such as `grows`, `expresses`, `secretes`, `consumes`, `divides_at`, `dies_when`, and `becomes`. A device (`Substrate`, `Layout`, `Dish`, or `Chamber`) states where the cells live, what its medium carries, and how fast the medium flows. Options state the mechanics and how the colony feeds back on the flow. [Write a model](../writing-models.md) covers this vocabulary in full.

Every rate and condition in a model is an expression: arithmetic over named `Signal`, `Species`, and `Property` symbols and the terminals of `cell`, such as `cell.length`. An expression is a tree the engine can store, compare, and compile. Nothing in it is addressed by index, and nothing in it is a function in the host language.

That second point is the reason for the design. A callback per cell crosses the language boundary many times per step, runs on one thread, and cannot be moved to a GPU. It is also opaque: a checkpoint cannot record it, so a resumed run would need the original source file and a check that the file had not changed. With rules as data, a step costs Python one call whatever the population, and a model serializes completely. A definition is a Model document, a run of it is a Run document, and both are specified under [`spec/`](../../spec/README.md) and described in [Model and Run documents](../reference/model-documents.md). A [checkpoint](../reference/checkpoints.md) holds the Run document beside the state, so loading one rebuilds the model on any backend and executes nothing.

A model that needs something the vocabulary cannot say gets a new verb with a native implementation. Python binds every type and verb under the same name as C++, with keyword arguments in place of designated initializers, so the two languages declare the same model.

## What a step does

`Model::run` advances a stated number of steps and returns, so progress reports, frames, and analysis happen between calls. Within one step the work has a fixed order:

1. Inlet compositions are set for the time at which the step ends.
2. Each strain's rules are evaluated for every cell.
3. Signal removal by cells and strain changes are applied.
4. Cells divide, in ascending cell identifier. Each daughter takes its own drawn division length, orientation jitter, share of inherited species, and counts.
5. Cells that died or left are removed.
6. The [reactions](growth.md#reactions-among-a-few-molecules) among the molecules each cell counts are played out over the step.
7. Growth and swimming are evaluated for the cells that are now there, so that a daughter grows at the rate of its own length, and a cell that has changed its strain at the rate of the new one.
8. The engine step runs: growth with [contact dynamics](mechanics.md), [species and exchange rates](growth.md), and [signal transport](transport.md).
9. Reported species are recorded, and the [flow](flow.md) is solved again around the colony when a re-solve is due.

The rules in the second stage are compiled once, when the model is built. The builder joins the strains' rules for each output (a division flag, a removal flag, a growth rate) with a selection on the cell's strain and lowers the result to a small instruction set of rate operations, emitting a shared subexpression once. A rule that reads the cell's growth rate contains the rule of growth itself, and so sees the rate that belongs to the state it is evaluated on. The backend then evaluates those instructions for every cell.

Two kinds of per-cell state feed the rules. A species is a concentration, which growth dilutes. A property is a number that only rules and reactions change: a daughter inherits it and growth leaves it alone. The length a cell will divide at, the copies of a plasmid or a message, and the anchor of a fixed lineage are properties. Rates and rules read both. Only rates may read the volume change of the current step, which exists only inside the engine step.

Random draws follow the same principle as rules. Each draw is a function of the model's seed, the cell it concerns, the step, its purpose, and its position among the draws of that purpose. A draw therefore does not depend on the order cells are visited in, the number of threads, or the backend, and there is no generator state for a checkpoint to save.

## Three native backends

The shared engine owns model semantics, state transitions, the order of a step, and checkpoints. The compute inside a step belongs to a backend, and there are three. The CPU backend is written for readability and is the reference for numerical diagnosis. The Metal backend uses Metal with kernels in the Metal Shading Language, and the CUDA backend uses CUDA C++. Each is written in the idiom of its platform and manages its own memory and scheduling.

The contract between engine and backend is stated in domain operations. `cpp/include/microsimulator/backend.hpp` declares `ComputeBackend`, whose pure-virtual methods cover the physics of a step:

| Method | What it provides |
| --- | --- |
| `contact_step_device` | growth, cell and wall contact detection, the contact solve and its response, flow drift |
| `advance_rates` | species rates, signal transport, exchange between cells and the grid |
| `evaluate_cell_rules` | evaluation of the compiled cell rules |
| `advance_reactions` | the reactions of each cell, one at a time |
| `solve_flow` | the shallow and resolved flow solves |
| `deposit_biomass` | what cells spread onto a grid |

There is no generic kernel launcher and no portable device buffer. Each backend is a final class that implements every method, and its build fails if one is missing, so no feature exists on one backend alone. Engine code reaches per-element compute only through a backend; a build-time layering check rejects a host loop over cells, grid sites, faces, or contacts anywhere outside a short list of files, which hold the work every backend does on the host, such as contact-graph construction and flow-system assembly.

Kernels are duplicated across backends on purpose. What the backends must agree on is defined once and consumed by all three: the list of rate operations, the numeric constants, the structures passed between host and device, and the iterative solver loops for flow, contact mechanics, and implicit signal steps. A backend supplies the vector operations over its own storage, while the iteration, stopping rule, and failure reporting are common code. A GPU backend keeps an iteration on the device and returns to the host only occasionally to check convergence.

A backend is always chosen explicitly. Backends enumerate their devices, accept a zero-based device index, and report the device they selected. An unavailable backend fails at construction with a message naming what is missing, and no backend falls back to another.

## Reproducibility

A run repeats exactly on its backend. Floating-point sums depend on how their terms are grouped, so every sum over many elements takes its terms in an order that scheduling cannot change. A scatter into shared grid sites is arranged as a gather in which each site sums its contributors in ascending index order, and no floating-point atomic operation feeds the state.

On the CPU this makes results independent of the thread count. A loop is cut into pieces of a fixed number of indices, which depend on the loop's length and never on how many threads run it; a reduction folds each piece and combines the pieces in index order. The thread pool is part of the core library and uses only the standard library, so there is no threading runtime to link or ship. The thread count defaults to the `MICROSIMULATOR_NUM_THREADS` environment variable when it holds a positive integer, and otherwise to the number of performance cores; `set_cpu_thread_count` changes it at run time in C++ and Python. Speedup is bounded by the work that stays on one thread and, for large systems, by memory bandwidth. Metal and CUDA runs use the same threaded host code for contact search and stepping.

Across backends, agreement is by stated tolerance. Discrete events such as divisions and removals must match, and continuous quantities must agree within the tolerances described in [numerical guarantees](numerics.md). Bitwise equality between a CPU and a GPU is not required, which leaves each backend free to fuse and schedule operations as its platform prefers. The contributor [testing policy](../development/validation.md) describes the conformance tests that hold each backend to this.

## Running a model

The `microsimulator` command is the batch entry point, and one invocation executes one run. `microsimulator devices` lists the available devices. `microsimulator run` takes exactly one source: a Python model file with `--model`, a Model or Run document with `--definition`, or a checkpoint with `--resume`. The [command line reference](../reference/command-line.md) gives the flags.

The three sources differ in trust. A model file is ordinary Python that defines `build(context)` and returns a `Model`; running it executes code the operator chose. The context carries the selected backend and device, a 64-bit seed, and immutable JSON parameters, and the runner rejects a model built on a different backend or device. A document or a checkpoint is data, and reading it executes nothing.

A run always has a maximum step count and an explicit time step, so a model that never grows still terminates. An optional cell-count threshold is checked before the first step and after every step, against active cells. Before stepping, the runner checks every path it may write and refuses to replace existing files unless `--overwrite` is given. Checkpoint writes are atomic, and each checkpoint records provenance: the input's path and SHA-256 digest, the seed, the parameters, the stopping rule, and the reason the run stopped. Scheduling, retries, and parallel sweeps are left to whatever job system calls the command.

## Presentation

The engine is headless. What a viewer sees is a scene frame: an immutable, versioned projection of the state holding simulation time, the cells in stable identifier order with their geometry and inspectable values, lineage parents, and optionally the signal grid. A frame carries no rules, solver settings, or model definition, so it is safe to open and cannot resume a run. [Scenes and session frames](../reference/frames.md) defines the format.

The [desktop app](../desktop-app.md) and programs in other languages drive a model through a session, which the [C session interface](../reference/session-c-api.md) exposes: they ask for steps and then for a frame. Color mappings and camera state belong to the viewer. Drawing is not a compute backend and takes no part in numerical conformance, so a viewer can change or be replaced without touching a kernel.

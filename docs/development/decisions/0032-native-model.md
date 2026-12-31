# ADR 0032: models declared as data and run natively

- Status: accepted
- Date: 2026-11-28

## Context

A model's logic decides, for every cell and every step, how fast the cell grows, whether it divides or leaves, and what it becomes. When that logic is a callback in a host language, each step crosses the language boundary once per cell and several times per decision. On a loose population of 20,000 cells that path took 68.7 ms per step in Python, against 0.62 ms for the native growth and signal step it surrounded. The host work is single-threaded, and no backend can take it over, because a backend cannot run a callback.

A callback is also opaque. A checkpoint cannot record it, so resuming a model needed the model's source file and a check that the file had not changed.

## Decision

**A model is data.** `cpp/include/microsimulator/model.hpp` declares `Model`, which a `ModelBuilder` assembles from three kinds of value:

- a `Strain` (`strain.hpp`) states what a kind of cell does, in verbs: it `grows`, `expresses`, `secretes`, `consumes`, `degrades`, `reports`, `divides_at`, `dies_when`, and `becomes` another strain;
- a device (`environment.hpp`: `TrapChannel`, `BiopixelTrap`, `Layout`, `Dish`, `Chamber`) states where the cells live, the media it carries, and how fast the media flows;
- options state the mechanics and how the colony feeds back on the flow.

Rates and conditions are `Expr` values (`expression.hpp`): arithmetic over named `Signal`, `Species`, and `Property` symbols and the terminals of `cell`. Nothing is addressed by index.

**No callback runs in a step.** This holds in C++ as well as Python. `Model::run` advances a stated number of steps and can be called again, so progress, frames, and analysis happen between runs. A model that needs something the vocabulary cannot say gets a new verb with a native implementation.

**The backend evaluates the rules.** Each strain's rule for one output (a growth rate, a removal flag, a division flag) is an expression. The builder joins the strains' rules with a selection on the cell's strain and lowers them to the rate instruction set, emitting a shared subexpression once. `RulesProvider::evaluate_cell_rules` evaluates the result for every cell on the CPU, Metal, or CUDA backend ([ADR 0030](0030-provider-interfaces.md)). The model then applies what the outputs decide, in a fixed order:

1. inlet compositions for the time at which the step ends;
2. rule evaluation for every cell;
3. signal removal by the cells, and strain changes;
4. divisions in ascending cell identifier, each daughter taking its own drawn division length, orientation jitter, share of inherited species, and partitioned counts;
5. removals;
6. reactions among the molecules that cells count;
7. growth and swimming, evaluated for the cells that are now there;
8. the engine step: growth with contact dynamics, species and exchange rates, and signal transport;
9. reported species, and the flow re-solved around the colony when it is due.

**Cell properties hold per-cell model state.** A property is a number each cell carries that only rules change. A daughter inherits it, and growth does not dilute it, which a species concentration cannot offer. The length a cell divides at, plasmid counts, and the anchor of a fixed lineage are properties.

**A random draw is a function, not a stream.** Each draw is computed from the model's seed, the cell it concerns, the step, its purpose, and its position among the draws of that purpose (`cpp/core/random.hpp`). A draw therefore does not depend on the order cells are visited in, the number of threads, or the backend, and the generator has no state to save.

**A model is a document.** A definition serializes to a Model document, and a run of it to a Run document, as [`spec/v1alpha1`](../../../spec/v1alpha1) specifies. A document leaves out what it does not state, and the engine fills in the defaults its own types hold. `Model(RunDefinition)` builds a model from a document, on any backend, and executes nothing.

**A checkpoint records the model.** The checkpoint's controller member holds the model's Run document, with the model inline, and the count of completed steps. `Model::load` rebuilds the model from that and continues it on any backend. Loading executes nothing.

**Python binds the same API.** `cpp/python/model_bindings.cpp` exposes each type and verb under the same name, with keyword arguments in place of designated initializers. A model file defines `build(context)` and returns a `Model`. The command line and the live viewer hold a `Model` and call `run`, `step`, and `save`.

## Consequences

- A step's cost in Python is one call, whatever the population.
- A saved model resumes with `--resume` alone. A model file is needed only to build a model the first time, and a document builds one with no model file at all.
- Results are reproducible from a seed across thread counts on one backend. A model's trajectory differs from one produced by a host random stream.
- Rates and rules read signals, species, and properties. Only rates may read the volume change rate, which exists only inside a step.
- The response of elongation to load is one setting for the whole model, because the contact solve takes one response for all cells.
- Strain changes on contact walk the backend's contact graph on the host, where contact graphs are built.
- The library installs as a CMake package, and the C++ examples under `examples/cpp` build and run as tests, so the documented API is the compiled one.

# Model and Run documents

A model, and a run of one, are each a JSON document. A Model document states what is computed: the strains and their founders, the device and its media, the constants of mechanics, and the numerics. A Run document states one execution of a model: the seed, the backend, the time step, when the run stops, and what it writes. Read this page when you want to store a model as data, hand one to the desktop app or another language, or check a document before running it.

Both documents are shaped as Kubernetes resources of the API group `microsimulator.org`, at version `v1alpha1`. Their [specification](../../spec/README.md) defines every member, the schemas, and what conformance means. A Run either names its Model or holds it inline, and a `List` document can carry a Run beside the Model it names.

## In the library

Every model built in C++ or Python can state itself as a document, and a document builds the same model back. The C++ functions are declared in `cpp/include/microsimulator/model.hpp`.

| To | C++ | Python |
| --- | --- | --- |
| Get a model's Model document | `model_definition_to_json(model.definition())` | `model.definition` |
| Get its Run document | `run_definition_to_json(model.run_definition())` | `model.run_definition` |
| Build a model from a document | `Model(resolve_document(document))` | `ms.Model.from_definition(document)` |
| Omit default parameters | `compact_document(document)` | `ms.compact_document(document)` |
| Write every default out | `normalize_document(document)` | `ms.normalize_document(document)` |
| Find where a document goes wrong | `validate_document(document)` | `ms.validate_document(document)` |
| Read and write files | `read_document`, `write_document` | `ms.read_document`, `ms.write_document` |

The [TypeScript package](../../typescript/README.md) states and validates the same documents without the engine, and runs them under Node.js with the [engine package](../../node/README.md). The [Rust crate](../../rust/README.md) states, reads, and runs them with the engine linked in.

## What gets saved

`write_document`, the desktop editor and `export-definition` omit optional parameters equal to their schema defaults. The Python, C++, Rust and TypeScript source generators do the same. For example, setting only `ms.Mechanics(pair_resistance=1)` writes the following mechanics section.

```json
{
  "mechanics": {
    "pairResistance": 1
  }
}
```

A default founder remains `{}` in the founders array. A strain's explicit `divisionOrientation` of type `Exact` remains an override of the model's division rule. Both affect which cells appear and how they divide. A compact document takes its omitted values from the defaults for its API version.

Use `normalize_document` to inspect all settings or compare models. The native and Python model definitions and the Run inside a [checkpoint](checkpoints.md) retain resolved parameters. Reading a file returns the fields it contains.

## On the command line

`export-definition` writes the document of a model file, `validate` reports each place a document goes wrong, and `run --definition` executes a document without running any model file.

```console
uv run microsimulator export-definition --model examples/microfluidic_trap.py --seed 42 --kind run --output trap.run.json
uv run microsimulator validate trap.run.json
uv run microsimulator run --definition trap.run.json --dt 0.02 --steps 100 --output results/trap.json
```

`--definition` takes a Model, a Run, or a List holding a Run and its Model. A Run supplies the seed, backend, stopping rule, checkpoint cadence, output, and time step, and the corresponding flags override it. The [command line reference](command-line.md) covers the rest.

## Where documents travel

A [checkpoint](checkpoints.md) stores the Run document of the model it saves, with the Model inline, so a saved run carries its whole definition. The [session interface](session-c-api.md) and the [desktop app](../desktop-app.md) take a document as the model to run.

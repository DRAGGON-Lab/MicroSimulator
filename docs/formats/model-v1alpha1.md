# Model and Run documents, v1alpha1

A model and a run of one are each a JSON document, shaped as a Kubernetes resource of API group `microsimulator.org`. Their specification is in [`spec/v1alpha1`](../../spec/v1alpha1):

- [Model](../../spec/v1alpha1/model.md) states what is computed: strains and their founders, a device and its media, the physical constants of mechanics, and the numerics.
- [Run](../../spec/v1alpha1/run.md) states one execution of a model: the seed, when it stops, the backend, and what it writes.

The [specification's README](../../spec/README.md) says what conformance means and how the fixtures and schemas are laid out.

## In the engine

| To | C++ | Python |
| --- | --- | --- |
| Get a model's Model document | `model_definition_to_json(model.definition())` | `model.definition` |
| Get its Run document | `run_definition_to_json(model.run_definition())` | `model.run_definition` |
| Build a model from a document | `Model(resolve_document(document))` | `ms.Model.from_definition(document)` |
| Write every default out | `normalize_document(document)` | `ms.normalize_document(document)` |
| Find where a document goes wrong | `validate_document(document)` | `ms.validate_document(document)` |
| Read and write files | `read_document`, `write_document` | `ms.read_document`, `ms.write_document` |

The C++ declarations are in `cpp/include/microsimulator/model.hpp`.

## On the command line

```console
uv run microsimulator export-definition --model examples/microfluidic_trap.py --seed 42 --kind run --output trap.run.json
uv run microsimulator validate trap.run.json
uv run microsimulator run --definition trap.run.json --dt 0.02 --steps 100 --output results/trap.json
```

`--definition` takes a Model, a Run, or a List holding a Run and the Model it names. It executes no model file. A Run supplies the seed, backend, stopping rule, checkpoint cadence, output, and time step, and the corresponding flags override it. See [copyable tutorial commands](../tutorials/commands.md#run-a-model-from-a-document).

## In a checkpoint

A checkpoint's `controller` member holds the Run document of the model it saves, with the model inline, beside the count of completed steps. See [data-only checkpoints](../architecture/0004-checkpoints.md).

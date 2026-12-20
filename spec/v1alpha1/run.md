# Run, `microsimulator.org/v1alpha1`

Status: **draft**. This version may change incompatibly.

A Run document states one execution of a [Model](model.md): which model, the seed of its random draws, when it stops, what it runs on, and what it writes. The conventions of the Model specification for documents, values, defaults, the normalized form, and `metadata` apply here unchanged.

## Document

```json
{
  "apiVersion": "microsimulator.org/v1alpha1",
  "kind": "Run",
  "metadata": { "name": "colony-seed-7" },
  "spec": {
    "model": {
      "spec": {
        "strains": [{ "name": "cell", "growth": 0.5, "founders": [{}] }],
        "numerics": { "timeStep": 0.05 }
      }
    },
    "seed": "7",
    "stop": { "steps": 200 }
  }
}
```

| Member | Required | Meaning |
| --- | --- | --- |
| `apiVersion` | yes | `microsimulator.org/v1alpha1`. |
| `kind` | yes | `Run`. |
| `metadata` | yes | The resource's identity. |
| `spec` | yes | The run. |
| `status` | no | What an engine has computed. See [Status](#status). |

## Spec

| Member | Type | Default | Meaning |
| --- | --- | --- | --- |
| `model` | object | required | The model to run. See [The model](#the-model). |
| `seed` | string | `"0"` | The seed of every random draw: an unsigned 64-bit integer written in decimal, with no leading zero. |
| `timeStep` | real | none | Positive. Overrides the model's `numerics.timeStep`, in the model's time unit. |
| `stop` | object | none | `steps`, a count, and `cellCount`, a count of at least 1. The run ends at the first it reaches. |
| `backend` | object | `{"type": "CPU", "deviceIndex": 0}` | `type` is `CPU`, `Metal`, or `CUDA`. `deviceIndex` is a count of at most 2^32 − 1. |
| `checkpoint` | object | `{"every": 0}` | Writes a checkpoint every `every` steps. Zero writes only the last. |
| `output` | object | none | `path`, required and not empty: where checkpoints go. A relative path is relative to the directory of the document. |
| `reservedCapacity` | count | `0` | Cells the model holds before its storage grows. It does not change a result. |

The seed is a string because an unsigned 64-bit integer is beyond what many JSON readers hold exactly.

### The model

`model` is a template of a Model: an object with an optional `metadata` and an optional `spec`, each as a Model document holds them. A `metadata` that states no `name` takes the run's. A run is self-contained.

**Resolving** a document gives the one run it describes. A Run resolves to itself. A Model resolves to a run of it, named as the model is, with every other member at its default.

## What a run computes

A run builds its model with the run's `seed` and advances it by the **effective time step**: the run's `timeStep` when it states one, otherwise the model's `numerics.timeStep`. When neither states one, whoever starts the run supplies it. `stop` and `output` are supplied the same way when the run states none.

`backend`, `checkpoint`, and `output` name an environment. Whoever starts a run MAY override them, and a reader on a machine without the named backend MUST NOT substitute another silently.

A run uses one device.

## Status

`status` is an object. A reader that builds a run ignores it, and the normalized form leaves it out. An engine that reports progress writes:

| Member | Type | Meaning |
| --- | --- | --- |
| `completedSteps` | count | The steps the run has taken. |
| `time` | real | The model time it has reached. |

## Open issues

This draft leaves these undecided:

- running one model across several devices;
- where a run writes on a cluster, where a path names a volume and not a directory;
- a kind that groups the runs of a study, such as a sweep over seeds.

# MicroSimulator specifications

This directory holds the specifications of the documents that describe a model and a run of one. The engine in this repository implements them. Where the engine and a specification disagree, the specification is right and the engine has a defect.

Each directory is one version of API group `microsimulator.org`.

| Version | Status | Kinds |
| --- | --- | --- |
| [`v1alpha1`](v1alpha1) | draft | [Model](v1alpha1/model.md), [Run](v1alpha1/run.md) |

A draft version may change incompatibly. A reader accepts exactly the `apiVersion` values it implements and rejects every other.

## What a version holds

| File | Purpose |
| --- | --- |
| `model.md`, `run.md` | The specification of each kind. These are normative. |
| `model.schema.json`, `run.schema.json` | JSON Schema, 2020-12, for each kind. A schema states each member, its type, its bounds, and its default. |
| `model.crd.json`, `run.crd.json` | A Kubernetes CustomResourceDefinition for each kind, derived from its schema. |
| `examples/` | Valid documents. |
| `invalid/` | Documents a reader rejects, with `index.json` saying why. |

A schema is necessary and not sufficient. It rejects what a schema can state. A rule that spans members, such as a transition naming a strain the model holds, is in the text and in the fixtures.

## Fixtures

A file under `examples/` named `<name>.model.json`, `<name>.run.json`, or `<name>.list.json` is a valid document.

- `<name>.<kind>.normalized.json`, when present, is its normalized form. Without this sibling, the document is a compact export of an example program. Normalizing it and omitting schema defaults must reproduce the saved document.
- `<name>.list.resolved.json` is the run a list resolves to.

The documents named `example-*`, `tutorial-*`, and `cpp-*` are the models of the programs under `examples/`, written by `scripts/generate_model_fixtures.py`. A test fails when one differs from what its program declares. The others are written by hand, and several leave members out to exercise the defaults.

Each entry of `invalid/index.json` describes one file of `invalid/`:

| Member | Meaning |
| --- | --- |
| `file` | The file's name. |
| `reason` | Why a reader rejects it. |
| `path` | The JSONPath of the member at fault, or null for text that is not JSON. |
| `schema` | The schema that judges the document, `model` or `run`, or null when neither does. |
| `schemaRejects` | Whether that schema alone rejects the document. |

## Conformance

An implementation conforms to a version when, for that version's fixtures:

1. it reads every valid document and reproduces the supplied normalized form or compact export, compared as RFC 8785 canonical JSON;
2. normalizing a normalized form leaves it unchanged, and compacting then normalizing preserves that form;
3. it resolves every list to the run given for it;
4. it rejects every invalid document, and one that reports where reports the `path` given.

The engine's conformance tests are `tests/cpp/model_spec_test.cpp` and `python/tests/test_model_spec.py`. The second also checks the schemas against the fixtures, and checks that filling a document in from the schemas' defaults alone gives the engine's normalized form.

The [TypeScript model API](../typescript/README.md) is a second implementation. It reads, normalizes, resolves, and validates documents without the engine, and its tests under `typescript/tests` hold it to the same fixtures.

## Kubernetes

A document is a valid custom resource: its `metadata` is Kubernetes object metadata, no member is `null`, and only an expression, which is a number or an object, takes more than one JSON type.

The CustomResourceDefinitions are written by `scripts/generate_crds.py`, and a test fails when one is out of date. A definition is looser than its schema in three places, because the schema language of an API server cannot state them: an expression is left open, a value with several shapes keeps only its `type`, and names in a list are unique by key and not by a schema rule. A definition accepts the normalized form of every valid document.

The tests check each definition as a schema. They do not start an API server, so they do not prove that a server accepts a definition as structural. To check that against a cluster:

```console
kubectl apply --dry-run=server -f spec/v1alpha1/model.crd.json -f spec/v1alpha1/run.crd.json
```

A cluster stores a resource of at most about 1.5 MB. Model and Run documents fit. A checkpoint does not, and is not a resource.

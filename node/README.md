# MicroSimulator engine for Node.js

`@microsimulator/engine` runs MicroSimulator models under Node.js. It is a native addon: the engine in [`cpp/`](../cpp), linked into one file and reached through the [session interface in C](../docs/reference/session-c-api.md). Use it to run the `Model` and `Run` documents that [`spec/`](../spec/README.md) specifies. To state a model in TypeScript, use [`@microsimulator/model`](../typescript/README.md), whose `.run()` calls this package.

## Build

The addon is built from source with CMake 3.25 or later and a C++23 compiler.

```sh
pnpm install
pnpm --filter @microsimulator/engine build
```

The build writes `node/build/microsimulator.node`. On an Apple platform it includes the Metal backend. The addon uses Node-API version 8, which is a stable binary interface, so one build serves every Node.js release that implements it.

## Run a document

```ts
import { run } from "@microsimulator/engine";

const report = await run({
  apiVersion: "microsimulator.org/v1alpha1",
  kind: "Run",
  metadata: { name: "colony" },
  spec: {
    model: {
      metadata: { name: "colony" },
      spec: {
        strains: [
          {
            name: "cell",
            growth: 0.5,
            divisionLength: { type: "Uniform", lower: 3.2, upper: 3.8 },
            founders: [{}],
          },
        ],
      },
    },
    timeStep: 0.05,
    stop: { steps: 400 },
    output: { path: "colony.json" },
  },
});
```

`run` takes a `Model` or a `Run` as an object or as JSON text, and gives a report when the run ends.

| Member                | Meaning                                                       |
| --------------------- | ------------------------------------------------------------- |
| `completedSteps`      | The steps the run took.                                       |
| `stopReason`          | `"stepLimit"`, `"cellCount"`, or `"interrupted"`.             |
| `time`                | The model time reached.                                       |
| `cellCount`           | The cells the model holds.                                    |
| `output`              | The last checkpoint's path, or `null` when none was written.  |
| `periodicCheckpoints` | The paths of the checkpoints written along the way, in order. |

The run ends at the first of `stop.steps` and `stop.cellCount` it reaches, and `stop.steps` is required. It writes a checkpoint every `checkpoint.every` steps and one at the end, at `output.path`, and none when the run states no output. A relative path is relative to the working directory.

The run is taken on a worker thread of Node.js, so the JavaScript thread stays free while it runs. Each call makes its own session, and several runs may be in progress at once.

## Check a document

```ts
import { validateDocument } from "@microsimulator/engine";

for (const { path, message } of validateDocument(document)) {
  console.error(`${path}: ${message}`); // $.spec.strains[1].name: strain 'cell' is named twice
}
```

`validateDocument` builds the document's model on the CPU and gives what stops it from being run. An empty list means the document can be run.

## Settings

A second argument says how the run is carried out.

| Setting     | Meaning                                                                                                                                        |
| ----------- | ---------------------------------------------------------------------------------------------------------------------------------------------- |
| `overwrite` | Replaces checkpoints that exist. Without it, they fail the run.                                                                                |
| `signal`    | An `AbortSignal` that ends the run after the step it is taking. The run still writes its last checkpoint, and its report says `"interrupted"`. |

## Errors

A run the engine refuses or cannot finish rejects with an `EngineError`. Its `code` is the status of the session interface in C, such as `MS_INVALID_DOCUMENT` for a document that cannot be read, `MS_MODEL_ERROR` for a model that cannot be built or stepped, `MS_BACKEND_UNAVAILABLE` for a backend this machine lacks, and `MS_IO_ERROR` for a checkpoint that cannot be written.

`version()` gives the version of the engine the addon holds.

# MicroSimulator model API for TypeScript

`@microsimulator/model` states MicroSimulator models in TypeScript and reads, writes, and checks them as the documents that [`spec/`](../spec/README.md) specifies. It writes the `Model` and `Run` documents an engine runs, in a browser or in Node, with no engine present and no dependency at run time. Under Node.js, with the [`@microsimulator/engine`](../node/README.md) package beside it, it also runs them.

The package holds four things:

- **builders** that state a model with the verbs of the Python and C++ model API;
- **document types** for `Model`, `Run`, and everything inside them, generated from the specification's JSON Schemas;
- **normalization and resolution**: every default written out, and the one run a document describes;
- **validation** that says what stops a document from being run, at the path of the member at fault.

A model's `.run()` is the one member that needs the engine.

## State a model

```ts
import {
  growthYield,
  linearLoad,
  model,
  monod,
  signal,
  strain,
  trapChannel,
  uniform,
} from "@microsimulator/model";

const nutrient = signal("nutrient");
const ecoli = strain("E. coli")
  .withRadius(0.5)
  .grows(monod(nutrient, { rate: 1, half: 5 }))
  .consumes(nutrient, growthYield(0.5))
  .dividesAt(uniform(3.2, 3.8), "XY");
const chip = trapChannel({
  trap: [40, 20, 1.5],
  channelWidth: 20,
  channelLength: 120,
})
  .flowing(20)
  .carrying(nutrient, { diffusion: 40, inlet: 10, initial: 10 })
  .washingOutBeyond(50)
  .resolvedAt([2, 2, 0.75]);
const trap = model("microfluidic trap")
  .inside(chip)
  .inoculate(ecoli, [{ position: [35, 0, 0], length: 3.5 }])
  .mechanics({ flowDrift: true, load: linearLoad(200) })
  .resolvingFlowEvery(5, {
    drag: 2,
    maxVolumeFraction: 0.5,
    movingBiomass: true,
  });

const document = trap.document(); // a Model
const run = trap.runDocument({
  seed: 42,
  timeStep: 0.02,
  stop: { steps: 200 },
}); // a Run, model inline
```

`JSON.stringify(run)` is a file that `microsimulator run --definition` runs.

### Run it

`.run()` takes what `.runDocument()` takes and runs the model, as `model.run` does in Python and C++. It needs Node.js and the [`@microsimulator/engine`](../node/README.md) package, and is rejected with a `ModelError` where that package cannot be loaded, as in a browser.

```ts
const report = await trap.run({
  seed: 42,
  timeStep: 0.02,
  stop: { steps: 200 },
  output: { path: "trap.json" },
});
// { completedSteps: 200, stopReason: "stepLimit", time: 4, cellCount: ..., output: "trap.json", ... }
```

The run is taken on a worker thread, so the promise settles when it ends and the JavaScript thread stays free. It ends at the first of `stop.steps` and `stop.cellCount` it reaches, and `stop.steps` is required. It writes the checkpoints `output` and `checkpoint` state, and none when no output is stated. A relative output path is relative to the working directory.

A second argument says how the run is carried out. `overwrite: true` replaces checkpoints that exist, which otherwise fail the run. `signal` takes an `AbortSignal` that ends the run after the step it is taking: the run still writes its last checkpoint, and reports `stopReason: "interrupted"`.

```ts
const controller = new AbortController();
const running = trap.run(
  { timeStep: 0.02, stop: { steps: 100_000 } },
  { signal: controller.signal },
);
controller.abort();
const report = await running; // stopReason: "interrupted"
```

A builder writes only the members that were stated. `normalizeDocument` writes out the rest.

### Expressions

A rule is an expression over signals, species, properties, and what a cell knows about itself. TypeScript has no operator overloading, so arithmetic is written with methods, and a number that comes first is wrapped with `Expr.of`.

| To write                                     | Use                                                                                                                                                    |
| -------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `a + b`, `a - b`, `a * b`, `a / b`, `a ** b` | `a.plus(b)`, `a.minus(b)`, `a.times(b)`, `a.over(b)`, `a.toThe(b)`                                                                                     |
| `-a`                                         | `a.negated()`                                                                                                                                          |
| `a < b`, `a <= b`, `a > b`, `a >= b`         | `a.lessThan(b)`, `a.atMost(b)`, `a.greaterThan(b)`, `a.atLeast(b)`                                                                                     |
| `a == b`, `a != b`                           | `a.equals(b)`, `a.notEquals(b)`                                                                                                                        |
| and, or, not                                 | `a.and(b)`, `a.or(b)`, `a.not()`                                                                                                                       |
| functions                                    | `max`, `min`, `pow`, `exp`, `log`, `abs`, `select`                                                                                                     |
| responses                                    | `monod(signal, { rate, half })`, `growthYield(volumePerUnit)`                                                                                          |
| what a cell knows                            | `cell.x`, `cell.y`, `cell.z`, `cell.length`, `cell.radius`, `cell.growthRate`, `cell.type`, `cell.volume`, `cell.surfaceArea`, `cell.volumeChangeRate` |

```ts
const repressor = species("repressor");
const rate = Expr.of(4).over(Expr.of(4).plus(repressor.times(repressor)));
```

### The builders beside Python's

Each verb has the name it has in Python, in camel case.

| Python                                                                         | TypeScript                                                        |
| ------------------------------------------------------------------------------ | ----------------------------------------------------------------- |
| `ms.Signal("s")`, `ms.Species("p")`, `ms.Property("n")`                        | `signal("s")`, `species("p")`, `property("n")`                    |
| `ms.Strain("cell").grows(...)`                                                 | `strain("cell").grows(...)`                                       |
| `ms.uniform`, `ms.normal`, `ms.noisy`, `.at_least`, `.at_most`                 | `uniform`, `normal`, `noisy`, `.atLeast`, `.atMost`               |
| `ms.Jitter.XY`                                                                 | `"XY"`                                                            |
| `ms.on_contact_with`, `ms.when`                                                | `onContactWith`, `when`                                           |
| `ms.TrapChannel(...)`, `ms.BiopixelTrap`, `ms.Layout`, `ms.Dish`, `ms.Chamber` | `trapChannel({...})`, `biopixelTrap`, `layout`, `dish`, `chamber` |
| `ms.Medium(diffusion=1)`, `ms.pulse`                                           | `{ diffusion: 1 }`, `pulse`                                       |
| `ms.Founder(length=3)`                                                         | `{ length: 3 }`                                                   |
| `ms.Mechanics(flow_drift=True)`, `ms.linear_load`, `ms.exponential_load`       | `{ flowDrift: true }`, `linearLoad`, `exponentialLoad`            |
| `ms.Model.builder("name")`                                                     | `model("name")`                                                   |
| `.build()`                                                                     | `.document()` and `.runDocument({...})`                           |
| `model.run(steps=..., dt=..., output=...)`                                     | `await model.run({ stop, timeStep, output })`                     |

Python's builder makes a running model, so it takes the seed, the backend, and the reserved capacity. Here they belong to the run: `.run({ seed, backend, reservedCapacity })`, and `.runDocument` with the same.

The programs under [`examples/`](examples) are the Python examples of the same names. The tests require each to declare the model its Python twin does, byte for byte. Three place their founders with random draws from a seed, and a draw in another language is another number, so those are held to the same model but for where their founders lie.

## Read, normalize, and resolve

```ts
import {
  canonicalJson,
  normalizeDocument,
  parseDocument,
  resolveDocument,
  symbolsOf,
} from "@microsimulator/model";

const document = parseDocument(text); // strict JSON: no key twice, no NaN
const normalized = normalizeDocument(document); // every default written out
const run = resolveDocument(document); // the one Run a Model, Run, or List describes
const bytes = canonicalJson(normalized); // RFC 8785, what two implementations compare
const { signals, species, properties } = symbolsOf(trap.document().spec ?? {});
```

`normalizeDocument` and `resolveDocument` throw a `DocumentError`, with the `path` of the member at fault, for a document that does not have the form the specification gives it.

`symbolsOf` gives a model's channels in the order the specification numbers them, which is the order a checkpoint stores their levels in.

## Validate

```ts
import { validateDocument } from "@microsimulator/model";

for (const { path, message } of validateDocument(document)) {
  console.error(`${path}: ${message}`); // $.spec.strains[1].name: strain 'cell' is named twice
}
```

An empty list means the document has the form the specification gives it and satisfies the rules that span its members: names that are unique, strains and signals that exist where they are named, expressions that read only what they may where they are used, and features asked only of a device that has them.

Validation needs no engine, so it does not build the device. An engine checks what only the geometry decides: that every founder lies where the device's signals can be sampled, that a founder has a direction and a length a cell can have, and that the device's dimensions describe something that can be built.

A path is the one the engine reports for the same document. Four faults are reported more exactly here, at the member a schema bounds, where the engine reports the object around it: a medium's negative `diffusion`, a medium's empty `signal`, a wall's `coefficient` that is not positive, and a `Layout` with no boxes.

## How it follows the specification

The schemas in `spec/v1alpha1` are the one authority. `scripts/generate.ts` writes [`src/generated`](src/generated) from them: the document types, and the schemas as a module. The reader in `src/schema.ts` holds a document to those schemas, which is where every type, bound, and default comes from. `src/rules.ts` holds the rules no schema can state.

The tests hold the package to the fixtures of the specification, as [`spec/README.md`](../spec/README.md#conformance) defines conformance:

- every valid document normalizes to the form given for it, byte for byte, and normalizing that form leaves it unchanged;
- every list resolves to the run given for it;
- every invalid document is rejected at the path its index gives;
- the generated sources are what the schemas give.

## Develop

The package needs Node.js 24 and [pnpm](https://pnpm.io/).

```console
pnpm --dir typescript install
pnpm --dir typescript format:check
pnpm --dir typescript check
pnpm --dir typescript test
```

After a schema changes, write the generated sources again:

```console
pnpm --dir typescript generate
```

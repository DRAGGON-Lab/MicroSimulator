// Writes tests/source at the repository's root: a set of models, each as the
// program that states it in Python, C++, and Rust. The test suites of those
// languages run the programs and hold each to its model.
// With --check, writes nothing and fails when a file differs from what the
// models give.

import { readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import * as api from "../src/index.ts";
import { sourceOf, type Model } from "../src/index.ts";

const specification = new URL("../../spec/v1alpha1/examples/", import.meta.url);
const output = new URL("../../tests/source/", import.meta.url);

// The fixtures of the specification that are written as programs.
export const written = [
  "colony",
  "chamber",
  "biopixel",
  "layout",
  "example-microfluidic-trap",
  "tutorial-conjugation",
  "tutorial-danino-clock",
  "tutorial-pillar-channel",
  "tutorial-plasmid-segregation",
  "tutorial-signaling",
];

const extensions = { python: "py", cpp: "cpp", rust: "rs" } as const;

// A model that states a little of everything a builder can.
export function everything(): Model {
  const nutrient = api.signal("nutrient");
  const cue = api.signal("Extracellular cue");
  const gfp = api.species("GFP");
  const ratio = api.species("ratio");
  const copies = api.property("copies");
  const messages = api.property("messages");
  const matrix = api.strain("matrix");
  const other = api.strain("other").grows(0.25).chains(800).reports(ratio, 0);
  const cell = api
    .strain("E. coli K-12")
    .withRadius(0.4)
    .grows(
      api
        .monod(nutrient, { rate: 1.5, half: 2 })
        .times(api.select(copies.greaterThan(2), 0.5, 1)),
    )
    .expresses(
      gfp,
      api.Expr.of(4)
        .over(api.Expr.of(4).plus(gfp.toThe(2)))
        .minus(gfp.negated().negated()),
    )
    .secretes(
      cue,
      api
        .exp(api.log(api.min(gfp, 3).plus(1)))
        .plus(api.pow(2, copies.over(10))),
    )
    .consumes(nutrient, api.growthYield(0.5))
    .degrades(cue, api.abs(gfp.minus(1)))
    .reports(ratio, copies.over(10))
    .dividesAfterAdding(api.normal(1.9, 0.45).atLeast(0.1).atMost(4), "XYZ")
    .splittingAt(api.uniform(0.4, 0.6))
    .reorienting("Across")
    .inheriting([gfp], api.noisy(0.9, 1.1))
    .partitioning([copies])
    .sharing([messages])
    .reacts({ messages: 1 }, copies.times(0.5))
    .reacts({ messages: -2, "a pair": 1 }, messages.times(messages.minus(1)))
    .anchoring()
    .swims(api.cell.length.times(0.1))
    .tumblesInPlane(api.select(copies.greaterThan(1), 0.1, 1))
    .sticksTo("E. coli K-12", 4)
    .sticksTo(other, 1.5)
    .slowsDiffusion(0.25)
    .sheds(matrix, 0.5)
    .diesWhen(
      api.cell.length
        .atMost(0.5)
        .or(copies.equals(3).not())
        .and(copies.notEquals(5)),
    )
    .startingWith(gfp, api.constant(1).atLeast(0))
    .startingWith(copies, 10)
    .becomes(other, api.onContactWith([other, "E. coli K-12"], 0.5, 0.2))
    .becomes(other, api.when(copies.lessThan(1)));
  const chip = api
    .layout({
      boxes: [
        { low: [0, 0, 0], high: [40, 20, 2] },
        { low: [40, 5, 0], high: [80, 15, 2] },
      ],
      size: [80, 20],
      wallThickness: 2,
      ports: [
        {
          side: "XLower",
          low: 0,
          high: 20,
          speed: 5,
          schedule: { times: [1, 2], values: [8, 5], ramp: true },
          media: { nutrient: 10 },
        },
        { side: "XUpper", pressure: 0 },
      ],
      resolvedFlow: true,
    })
    .withFluid({ viscosity: 0.002 })
    .withSurface({
      friction: 0.002,
      adhesion: {
        strength: 4,
        bindingRate: 2,
        unbindingRate: 0.1,
        forceScale: 4,
        sites: 3,
      },
    })
    .carrying(nutrient, {
      diffusion: 40,
      inlet: api.pulse(1, 10, 2, 4),
      outlet: 0.5,
      initial: 1,
    })
    .carrying(cue, {
      diffusion: 25,
      inlet: { initial: 0, times: [1, 2, 3], values: [1, 0.5, 0], ramp: true },
    })
    .removingCellsWhere(api.abs(api.cell.y).greaterThan(30))
    .removingCellsWhere(api.cell.z.greaterThan(1.5))
    .resolvedAt([2, 2, 1])
    .advecting("VanLeer")
    .solving({ maxIterations: 500, absoluteTolerance: 1e-9 });
  return api
    .model('Everything: a "model"')
    .resourceName("everything")
    .describing("States a little of everything.")
    .timeUnit("min")
    .about({
      authors: [{ givenName: "Ada", familyName: "Lovelace" }],
      license: "CC0-1.0",
      citations: ["https://doi.org/10.1000/example"],
    })
    .reference(
      "Model",
      "bqmodel:isDescribedBy",
      "https://doi.org/10.1000/example",
    )
    .reference(cell, "bqbiol:hasTaxon", "https://identifiers.org/taxonomy:562")
    .reference(gfp, "bqbiol:is", "https://identifiers.org/uniprot:P42212")
    .inside(chip)
    .inoculate(cell, [
      {
        position: [5, 10, 0.5],
        direction: [0, 1, 0],
        length: 2.5,
        fixed: true,
        species: { GFP: 2 },
        properties: { copies: 8 },
      },
      { position: [12.5, 4, 0.5] },
    ])
    .inoculate(other)
    .inoculate(matrix)
    .mechanics({
      load: api.exponentialLoad(0.01),
      maxIterations: 100,
      overlapTolerance: 0.002,
    })
    .solvingFlowTo(1e-5, 50000)
    .refreshingDegradationEvery(20, 3)
    .steppingBy(0.01)
    .document();
}

// The experimental fixture belongs with Lean's unproved models, outside
// the set of documents that pass standard validation.
const experimental = new URL("../../tests/well_posedness/", import.meta.url);

function readModel(name: string, directory: URL): [string, Model] {
  const path = new URL(`${name}.model.json`, directory);
  return [name, JSON.parse(readFileSync(path, "utf8")) as Model];
}

// Each model's name and the model.
export function models(): Array<[string, Model]> {
  return [
    ["everything", everything()],
    readModel("cell-adhesion", experimental),
    ...written.map((name) => readModel(name, specification)),
  ];
}

// Each file's name and the text the models give it.
export function generated(): Map<string, string> {
  const files = new Map<string, string>();
  for (const [name, model] of models()) {
    const stem = name.replaceAll("-", "_");
    if (name === "everything" || name === "cell-adhesion") {
      files.set(`${stem}.model.json`, `${JSON.stringify(model, null, 2)}\n`);
    }
    for (const language of ["python", "cpp", "rust"] as const) {
      files.set(`${stem}.${extensions[language]}`, sourceOf(model, language));
    }
  }
  return files;
}

// The names of the files whose text on disk is not current.
export function stale(): string[] {
  const names: string[] = [];
  for (const [name, text] of generated()) {
    let present: string | undefined;
    try {
      present = readFileSync(new URL(name, output), "utf8");
    } catch {
      present = undefined;
    }
    if (present !== text) {
      names.push(name);
    }
  }
  return names;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (process.argv.includes("--check")) {
    const names = stale();
    for (const name of names) {
      console.error(`tests/source/${name} is stale; run: pnpm sources`);
    }
    process.exit(names.length === 0 ? 0 : 1);
  }
  for (const [name, text] of generated()) {
    writeFileSync(new URL(name, output), text);
  }
}

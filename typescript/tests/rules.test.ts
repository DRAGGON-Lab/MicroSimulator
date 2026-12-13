import { describe, expect, it } from "vitest";

import { normalizeDocument } from "../src/normalize.ts";
import { symbolsOf } from "../src/symbols.ts";
import { validateDocument } from "../src/validate.ts";

const version = "microsimulator.org/v1alpha1";
const model = (spec: object, name = "m") => ({
  apiVersion: version,
  kind: "Model",
  metadata: { name },
  spec,
});
const run = (spec: object, name = "r") => ({
  apiVersion: version,
  kind: "Run",
  metadata: { name },
  spec,
});
const list = (...items: object[]) => ({
  apiVersion: "v1",
  kind: "List",
  items,
});

const cell = { name: "cell", founders: [{}] };
const media = [{ signal: "s", diffusion: 1 }];
const trap = { device: { type: "TrapChannel" }, media, flowSpeed: 5 };
const constant = { type: "Constant", value: 3 };
const resolving = { flow: { resolveInterval: 5 } };
const layout = (ports: object[]) => ({
  type: "Layout",
  boxes: [{ low: [0, 0, 0], high: [10, 10, 2] }],
  size: [10, 10],
  ports,
});

const paths = (document: unknown) =>
  validateDocument(document).map((issue) => issue.path);

// Each path below is the one the engine reports for the same document.
describe("a document that cannot be read", () => {
  it.each<[string, unknown, string]>([
    [
      "a division rule with a zero rotation axis",
      model({
        divisionOrientation: {
          type: "Planar",
          axis: [0, 0, 0],
          angle: constant,
        },
      }),
      "$.spec.divisionOrientation",
    ],
    [
      "a strain with two orientation rules",
      model({
        strains: [
          { ...cell, jitter: "None", divisionOrientation: { type: "Exact" } },
        ],
      }),
      "$.spec.strains[0].jitter",
    ],
    [
      "a division turn with an invalid distribution",
      model({
        strains: [
          {
            ...cell,
            divisionOrientation: {
              type: "Isotropic",
              angle: { type: "Uniform", lower: 0.1, upper: -0.1 },
            },
          },
        ],
      }),
      "$.spec.strains[0].divisionOrientation.angle",
    ],
    [
      "a founder that names a species twice",
      model({
        strains: [
          {
            name: "c",
            founders: [
              {
                species: [
                  { name: "a", value: 1 },
                  { name: "a", value: 2 },
                ],
              },
            ],
          },
        ],
      }),
      "$.spec.strains[0].founders[0].species[1].name",
    ],
    [
      "a port that names a signal twice",
      model({
        environment: {
          device: layout([
            {
              low: 1,
              high: 2,
              media: [
                { name: "s", value: 1 },
                { name: "s", value: 1 },
              ],
            },
          ]),
          media,
        },
      }),
      "$.spec.environment.device.ports[0].media[1].name",
    ],
    [
      "a normal distribution with a negative deviation",
      model({
        strains: [
          {
            name: "c",
            initialSpecies: [
              { name: "a", value: { type: "Normal", mean: 1, deviation: -1 } },
            ],
          },
        ],
      }),
      "$.spec.strains[0].initialSpecies[0].value",
    ],
    [
      "a distribution whose bounds are reversed",
      model({
        strains: [
          {
            name: "c",
            inheritance: [
              { name: "a", value: { ...constant, minimum: 2, maximum: 1 } },
            ],
          },
        ],
      }),
      "$.spec.strains[0].inheritance[0].value",
    ],
    [
      "a transition with no trigger",
      model({ strains: [{ name: "c", transitions: [{ target: "c" }] }] }),
      "$.spec.strains[0].transitions[0]",
    ],
    [
      "a negative inlet concentration",
      model({
        environment: { media: [{ signal: "s", inlet: { initial: -1 } }] },
      }),
      "$.spec.environment.media[0].inlet",
    ],
    [
      "a negative outlet concentration",
      model({ environment: { media: [{ signal: "s", outlet: -1 }] } }),
      "$.spec.environment.media[0]",
    ],
    [
      "a lattice spacing of zero",
      model({ numerics: { lattice: { spacing: [1, 0, 1] } } }),
      "$.spec.numerics.lattice.spacing",
    ],
    [
      "a negative solver tolerance",
      model({ numerics: { signals: { solver: { absoluteTolerance: -1 } } } }),
      "$.spec.numerics.signals.solver",
    ],
    [
      "a label key that is no qualified name",
      { ...model({}), metadata: { name: "m", labels: { "bad key": "v" } } },
      "$.metadata.labels.bad key",
    ],
    ["a document with no kind", { apiVersion: version }, "$"],
    ["a document that is no object", [1], "$"],
    ["a spec that is null", { ...model({}), spec: null }, "$.spec"],
    [
      "a seed with a leading zero",
      run({ model: {}, seed: "07" }),
      "$.spec.seed",
    ],
    [
      "an inline model with a name that is no resource name",
      run({ model: { metadata: { name: "Bad" } } }),
      "$.spec.model.metadata.name",
    ],
    ["a list with no items", { apiVersion: "v1", kind: "List" }, "$"],
    [
      "a list of another version",
      { ...list(), apiVersion: "v2" },
      "$.apiVersion",
    ],
    [
      "an expression with two forms",
      model({
        strains: [{ name: "c", growth: { signal: "a", species: "b" } }],
      }),
      "$.spec.strains[0].growth",
    ],
    [
      "an operation with no operands",
      model({ strains: [{ name: "c", growth: { op: "Negate" } }] }),
      "$.spec.strains[0].growth",
    ],
    [
      "a bad operand",
      model({
        strains: [
          { name: "c", growth: { op: "Negate", args: [{ cell: "q" }] } },
        ],
      }),
      "$.spec.strains[0].growth.args[0].cell",
    ],
    [
      "a count beyond its member's range",
      model({ numerics: { contact: { maxIterations: 4294967296 } } }),
      "$.spec.numerics.contact.maxIterations",
    ],
  ])("rejects %s", (_, document, path) => {
    expect(paths(document)).toEqual([path]);
    expect(() => normalizeDocument(document)).toThrowError();
  });
});

describe("a model that cannot be run", () => {
  it.each<[string, object, string]>([
    [
      "a strain named twice",
      { strains: [cell, cell] },
      "$.spec.strains[1].name",
    ],
    [
      "mechanics with no stiffness",
      { mechanics: { contactStiffness: 0 } },
      "$.spec.mechanics",
    ],
    [
      "a contact solve with no iterations",
      { numerics: { contact: { maxIterations: 0 } } },
      "$.spec.mechanics",
    ],
    [
      "a stall load below the free load",
      { mechanics: { load: { freeLoad: 2, stallLoad: 1 } } },
      "$.spec.mechanics",
    ],
    [
      "flow re-solved in a dish",
      {
        numerics: resolving,
        environment: { device: { type: "Dish" }, media, flowSpeed: 5 },
      },
      "$.spec.numerics.flow.resolveInterval",
    ],
    [
      "flow re-solved with no media",
      {
        numerics: resolving,
        environment: { device: { type: "TrapChannel" }, flowSpeed: 5 },
      },
      "$.spec.numerics.flow.resolveInterval",
    ],
    [
      "a chamber that carries signals with no lattice",
      { environment: { media } },
      "$.spec",
    ],
    [
      "a strain that degrades a signal no medium carries",
      { strains: [{ name: "c", degradation: [{ name: "s", value: 1 }] }] },
      "$.spec.strains[0].degradation",
    ],
    [
      "an exchange that reads a property",
      {
        strains: [
          { name: "c", exchange: [{ name: "s", value: { property: "p" } }] },
        ],
        environment: trap,
      },
      "$.spec.strains[0].exchange",
    ],
    [
      "a death that reads a signal no medium carries",
      { strains: [{ name: "c", death: { signal: "x" } }] },
      "$.spec.strains[0].death",
    ],
    [
      "a division condition that reads a signal no medium carries",
      { strains: [{ name: "c", divisionCondition: { signal: "x" } }] },
      "$.spec.strains[0].divisionCondition",
    ],
    [
      "a removal that reads a signal no medium carries",
      { environment: { removal: { signal: "x" } } },
      "$.spec.environment.removal",
    ],
    [
      "a transition whose condition reads a signal no medium carries",
      {
        strains: [
          {
            name: "c",
            transitions: [{ target: "c", condition: { signal: "x" } }],
          },
        ],
      },
      "$.spec.strains[0].transitions",
    ],
    [
      "a reserved property in a partition",
      { strains: [{ name: "c", partitions: [["anchor x"]] }] },
      "$.spec.strains[0].partitions",
    ],
    [
      "a reserved property on a founder",
      {
        strains: [
          {
            name: "c",
            founders: [{ properties: [{ name: "anchor z", value: 1 }] }],
          },
        ],
      },
      "$.spec.strains[0].founders",
    ],
    [
      "a port that carries a signal no medium carries",
      {
        environment: {
          device: layout([
            {
              low: 1,
              high: 5,
              speed: 1,
              media: [{ name: "x", value: 1 }],
            },
            { side: "YUpper", low: 1, high: 5 },
          ]),
          media,
        },
      },
      "$.spec",
    ],
  ])("rejects %s", (_, spec, path) => {
    expect(paths(model(spec))).toEqual([path]);
    expect(() => normalizeDocument(model(spec))).not.toThrowError();
  });

  it.each<[string, object]>([
    ["an empty model", {}],
    [
      "mechanics that are off, whatever they state",
      {
        mechanics: { enabled: false, contactStiffness: -1 },
      },
    ],
    [
      "flow re-solved in a trap with flow",
      {
        numerics: resolving,
        environment: trap,
      },
    ],
    [
      "flow re-solved between a chamber's y faces",
      {
        numerics: resolving,
        environment: {
          device: {
            type: "Chamber",
            lattice: { shape: [4, 4, 2] },
            yFlowFaces: true,
          },
          media,
          flowSpeed: 5,
        },
      },
    ],
    [
      "a division condition that a division length replaces",
      {
        strains: [
          {
            name: "c",
            divisionLength: constant,
            divisionCondition: { signal: "x" },
          },
        ],
      },
    ],
    [
      "a reference to the division length",
      {
        strains: [{ name: "c", divisionLength: constant }],
        references: [
          {
            subject: { type: "Property", name: "division length" },
            qualifier: "bqbiol:is",
            resource: "https://example.org/length",
          },
        ],
      },
    ],
    [
      "a count written as a real",
      { numerics: { contact: { maxIterations: 5.0 } } },
    ],
  ])("accepts %s", (_, spec) => {
    expect(paths(model(spec))).toEqual([]);
  });
});

describe("a run and a list", () => {
  it("reports the model a run holds at the model's place in the run", () => {
    expect(paths(run({ model: { spec: { strains: [cell, cell] } } }))).toEqual([
      "$.spec.model.spec.strains[1].name",
    ]);
  });

  it("takes the largest 64-bit seed", () => {
    expect(paths(run({ model: {}, seed: "18446744073709551615" }))).toEqual([]);
  });

  it("cannot check a run whose model is elsewhere", () => {
    expect(paths(run({ modelRef: { name: "m" } }))).toEqual([
      "$.spec.modelRef",
    ]);
  });

  it("checks each item of a list, and a named model with its run", () => {
    expect(paths(list(model({}), run({ modelRef: { name: "m" } })))).toEqual(
      [],
    );
    expect(
      paths(
        list(
          model({ strains: [cell, cell] }),
          model({ x: 1 }, "n"),
          run({ modelRef: { name: "zz" } }),
          run({ modelRef: { name: "m" } }, "r2"),
        ),
      ),
    ).toEqual([
      "$.items[1].spec",
      "$.items[0].spec.strains[1].name",
      "$.items[2].spec.modelRef.name",
      "$.items[0].spec.strains[1].name",
    ]);
  });
});

describe("the channels of a model", () => {
  it("are numbered in the order the specification states", () => {
    const symbols = symbolsOf({
      environment: {
        media: [{ signal: "nutrient" }, { signal: "AHL" }],
        removal: { op: "Greater", args: [{ property: "age" }, 9] },
      },
      strains: [
        {
          name: "sender",
          anchors: true,
          initialSpecies: [
            { name: "LuxI", value: { type: "Constant", value: 1 } },
          ],
          expression: [
            {
              name: "GFP",
              value: {
                op: "Multiply",
                args: [{ species: "LuxR" }, { species: "LuxI" }],
              },
            },
          ],
          assignment: [{ name: "report", value: { species: "GFP" } }],
          inheritance: [
            { name: "plasmid", value: { type: "Constant", value: 1 } },
          ],
          initialProperties: [
            { name: "copies", value: { type: "Constant", value: 4 } },
          ],
          partitions: [["copies", "tokens"]],
          exchange: [{ name: "AHL", value: { species: "exported" } }],
          growth: { property: "vigor" },
          founders: [{ species: [{ name: "seeded", value: 1 }] }],
        },
        {
          name: "receiver",
          divisionLength: { type: "Constant", value: 3.5 },
          death: { species: "toxin" },
        },
      ],
    });
    expect(symbols).toEqual({
      signals: ["nutrient", "AHL"],
      species: [
        "LuxI",
        "GFP",
        "LuxR",
        "report",
        "plasmid",
        "exported",
        "seeded",
        "toxin",
      ],
      properties: [
        "division length",
        "anchor x",
        "anchor y",
        "anchor z",
        "copies",
        "tokens",
        "vigor",
        "age",
      ],
    });
  });
});

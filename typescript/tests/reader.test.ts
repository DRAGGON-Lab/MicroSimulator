import { describe, expect, it } from "vitest";

import { compactDocument, normalizeDocument } from "../src/normalize.ts";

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

const coating = {
  density: 1,
  halfDensity: 0.5,
  adsorption: { bindingRate: 0, releaseRate: 1, saturationDensity: 1 },
};
function epsSpec(rules: object) {
  const media = [
    { signal: "EPS", diffusion: 0.1, coating: { ...coating, ...rules } },
  ];
  return { environment: { media } };
}

describe("EPS viscosity in model and run documents", () => {
  const relativeViscosity = { op: "Exponential", args: [{ signal: "EPS" }] };

  it.each([
    [{}, { viscosityCoefficient: 0 }],
    [{ viscosityCoefficient: 0.5 }, { viscosityCoefficient: 0.5 }],
    [{ relativeViscosity }, { relativeViscosity }],
  ])("normalizes %j to the engine's single law", (input, expected) => {
    const spec = epsSpec(input);
    for (const document of [model(spec), run({ model: { spec } })]) {
      const normalized = normalizeDocument(document);
      const held =
        normalized.kind === "Run" ? normalized.spec.model : normalized;
      expect(held.spec?.environment?.media?.[0]?.coating).toEqual({
        ...coating,
        decayRate: 0,
        ...expected,
      });
      expect(normalizeDocument(normalized)).toEqual(normalized);
      expect(normalizeDocument(compactDocument(normalized))).toEqual(
        normalized,
      );
    }
  });

  it.each([0, 0.5])(
    "rejects an expression alongside coefficient %s",
    (viscosityCoefficient) => {
      const spec = epsSpec({ relativeViscosity, viscosityCoefficient });
      expect(() => normalizeDocument(model(spec))).toThrow(
        expect.objectContaining({
          path: "$.spec.environment.media[0].coating.relativeViscosity",
        }),
      );
      expect(() => normalizeDocument(run({ model: { spec } }))).toThrow(
        expect.objectContaining({
          path: "$.spec.model.spec.environment.media[0].coating.relativeViscosity",
        }),
      );
    },
  );
});

describe("a document that cannot be read", () => {
  it("rejects duplicate signal declarations in saved documents", () => {
    const spec = epsSpec({});
    spec.environment.media.push({ signal: "EPS", diffusion: 2, coating });
    expect(() => normalizeDocument(model(spec))).toThrow(
      "$.spec.environment.media[1].signal",
    );
    expect(() => normalizeDocument(run({ model: { spec } }))).toThrow(
      "$.spec.model.spec.environment.media[1].signal",
    );
  });

  it.each([
    [{ partners: "sameCoating" }, "cellAdhesion"],
    [{ cellAdhesion: { strength: 1 } }, "partners"],
    [{ wallAdhesion: { strength: 1 } }, "wallAdsorption"],
    [
      {
        wallAdsorption: {
          bindingRate: 1,
          releaseRate: 0,
          saturationDensity: 1,
        },
      },
      "wallAdhesion",
    ],
  ] as const)("rejects incomplete EPS rules %j", (partial, missing) => {
    expect(() => normalizeDocument(model(epsSpec(partial)))).toThrow(
      `requires '${missing}'`,
    );
  });

  it.each<[string, unknown, string]>([
    [
      "a name with a part longer than 63 characters",
      { ...model({}), metadata: { name: "a".repeat(64) } },
      "$.metadata.name",
    ],
    [
      "a label in the metadata",
      { ...model({}), metadata: { name: "m", labels: {} } },
      "$.metadata",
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
    ["a document of another kind", { ...model({}), kind: "List" }, "$.kind"],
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
    expect(() => normalizeDocument(document)).toThrowError(
      expect.objectContaining({ name: "DocumentError", path }),
    );
  });
});

describe("a run", () => {
  it("takes the largest 64-bit seed", () => {
    const seed = "18446744073709551615";
    expect(normalizeDocument(run({ model: {}, seed }))).toMatchObject({
      spec: { seed },
    });
  });
});

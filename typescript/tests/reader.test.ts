import { describe, expect, it } from "vitest";

import { normalizeDocument } from "../src/normalize.ts";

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
describe("a document that cannot be read", () => {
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

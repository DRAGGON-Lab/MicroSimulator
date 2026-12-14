import { describe, expect, it } from "vitest";

import { canonicalJson } from "../src/json.ts";
import {
  compactDocument,
  normalizeDocument,
  resolveDocument,
} from "../src/normalize.ts";
import { DocumentError } from "../src/schema.ts";
import { fixture, fixtureNames, sibling, validDocuments } from "./fixtures.ts";

const present = new Set(fixtureNames("examples"));

describe("a valid document of the specification", () => {
  it.each(validDocuments())("%s normalizes to its expected form", (name) => {
    const document = fixture("examples", name);
    const normalized = normalizeDocument(document);
    const compact = compactDocument(normalized);
    expect(compactDocument(compact)).toEqual(compact);
    expect(normalizeDocument(compact)).toEqual(normalized);
    const expected = sibling(name, "normalized");
    if (present.has(expected)) {
      expect(canonicalJson(normalized)).toBe(
        canonicalJson(fixture("examples", expected)),
      );
    } else {
      expect(canonicalJson(compact)).toBe(canonicalJson(document));
    }
    expect(canonicalJson(normalizeDocument(normalized))).toBe(
      canonicalJson(normalized),
    );
  });

  it.each(validDocuments().filter((name) => name.endsWith(".list.json")))(
    "%s resolves to the run given for it",
    (name) => {
      const expected = fixture("examples", sibling(name, "resolved"));
      expect(canonicalJson(resolveDocument(fixture("examples", name)))).toBe(
        canonicalJson(expected),
      );
    },
  );

  it("is read without being changed", () => {
    const document = fixture("examples", "colony.run.json");
    const before = canonicalJson(document);
    normalizeDocument(document);
    resolveDocument(document);
    expect(canonicalJson(document)).toBe(before);
  });
});

describe("resolving", () => {
  const model = fixture("examples", "colony.model.json");
  const run = fixture("examples", "colony.run.json");

  it("gives a run with an inline model itself", () => {
    expect(canonicalJson(resolveDocument(run))).toBe(
      canonicalJson(normalizeDocument(run)),
    );
  });

  it("gives a model a run named as the model is, at its defaults", () => {
    const resolved = resolveDocument(model);
    expect(resolved.metadata).toEqual({ name: "colony" });
    expect(resolved.spec.seed).toBe("0");
    expect(resolved.spec.backend).toEqual({ type: "CPU", deviceIndex: 0 });
    expect(canonicalJson(resolved.spec.model)).toBe(
      canonicalJson({
        metadata: normalizeDocument(model).metadata,
        spec: (normalizeDocument(model) as { spec: unknown }).spec,
      }),
    );
  });

  const reference = {
    apiVersion: "microsimulator.org/v1alpha1",
    kind: "Run",
    metadata: { name: "colony-seed-7" },
    spec: { modelRef: { name: "colony" } },
  };
  const list = (...items: unknown[]) => ({
    apiVersion: "v1",
    kind: "List",
    items,
  });

  it.each([
    ["a run that names a model outside a list", reference, "$.spec.modelRef"],
    ["a list with no run", list(model), "$.items"],
    ["a list with two runs", list(model, reference, reference), "$.items"],
    [
      "a list without the named model",
      list(reference),
      "$.items[0].spec.modelRef.name",
    ],
    [
      "a list that holds a model twice",
      list(model, model, reference),
      "$.items[1].metadata.name",
    ],
  ])("rejects %s", (_, document, path) => {
    expect(() => resolveDocument(document)).toThrowError(DocumentError);
    try {
      resolveDocument(document);
    } catch (error) {
      expect((error as DocumentError).path).toBe(path);
    }
  });
});

describe("the normalized form", () => {
  const colony = (spec: object) => ({
    apiVersion: "microsimulator.org/v1alpha1",
    kind: "Model",
    metadata: { name: "colony" },
    spec,
  });
  const specOf = (document: unknown) =>
    (normalizeDocument(document) as { spec: Record<string, any> }).spec;

  it("spells a real as the binary64 holding its binary32 value", () => {
    const spec = specOf(colony({ strains: [{ name: "cell", radius: 0.1 }] }));
    expect(canonicalJson(spec["strains"][0].radius)).toBe(
      "0.10000000149011612",
    );
  });

  it("leaves out members with no value", () => {
    const spec = specOf(
      colony({
        description: "",
        about: { authors: [], license: "" },
        references: [],
        extensions: {},
        extensionsRequired: [],
      }),
    );
    const authored = specOf(
      colony({ about: { authors: [{ familyName: "Ada", givenName: "" }] } }),
    );
    expect(authored["about"]).toEqual({ authors: [{ familyName: "Ada" }] });
    for (const key of [
      "description",
      "about",
      "references",
      "extensions",
      "extensionsRequired",
    ]) {
      expect(spec).not.toHaveProperty(key);
    }
  });

  it("sets the members of a feature the model lacks to their defaults", () => {
    const spec = specOf(
      colony({
        mechanics: { enabled: false, contactStiffness: 3 },
        numerics: {
          contact: { maxIterations: 7 },
          flow: { portTolerance: 0.5 },
        },
      }),
    );
    expect(spec["mechanics"]).toMatchObject({
      enabled: false,
      contactStiffness: 10000,
    });
    expect(spec["numerics"].contact.maxIterations).toBe(20000);
    expect(spec["numerics"].flow.portTolerance).toBe(Math.fround(1e-6));
  });

  it("keeps the name, namespace, labels, and annotations of metadata", () => {
    const normalized = normalizeDocument({
      ...colony({}),
      metadata: {
        name: "colony",
        namespace: "lab",
        labels: {},
        annotations: { "example.org/note": "kept" },
        uid: "9a1f",
        creationTimestamp: null,
      },
      status: { anything: null },
    });
    expect(normalized).not.toHaveProperty("status");
    expect(normalized.metadata).toEqual({
      name: "colony",
      namespace: "lab",
      annotations: { "example.org/note": "kept" },
    });
  });
});

it("applies surface defaults without a mechanics selector", () => {
  const model = resolveDocument(fixture("examples", "colony.model.json"));
  expect(model.spec.model!.spec!.mechanics).not.toHaveProperty("version");
  expect(model.spec.model!.spec!.mechanics!.pairResistance).toBe(0);
  model.spec.model!.spec!.mechanics = { pairResistance: 3 };
  const effective = resolveDocument(model);
  expect(effective.spec.model!.spec!.mechanics).toMatchObject({
    pairResistance: 3,
    roofModulus: 0,
    roofPoissonRatio: 0.5,
    roofFootprint: 0.25,
    roofFriction: 0,
  });
});

it("rejects retired mechanics selectors", () => {
  for (const version of [1, 2]) {
    const run = resolveDocument(fixture("examples", "colony.model.json"));
    Object.assign(run.spec.model!.spec!, { mechanics: { version } });
    expect(() => normalizeDocument(run)).toThrow(/version/);
  }
});

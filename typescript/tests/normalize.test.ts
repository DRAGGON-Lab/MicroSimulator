import { describe, expect, it } from "vitest";

import { canonicalJson, JsonSyntaxError, parseDocument } from "../src/json.ts";
import {
  compactDocument,
  normalizeDocument,
  resolveDocument,
} from "../src/normalize.ts";
import {
  fixture,
  fixtureNames,
  fixtureText,
  sibling,
  validDocuments,
} from "./fixtures.ts";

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

  it("is read without being changed", () => {
    const document = fixture("examples", "colony.run.json");
    const before = canonicalJson(document);
    normalizeDocument(document);
    resolveDocument(document);
    expect(canonicalJson(document)).toBe(before);
  });
});

interface IndexEntry {
  file: string;
  path: string | null;
  schemaRejects: boolean;
}

describe("an invalid document of the specification", () => {
  const index = fixture("invalid", "index.json") as unknown as IndexEntry[];
  it.each(
    index
      .filter((entry) => entry.path === null || entry.schemaRejects)
      .map((entry) => [entry.file, entry.path] as const),
  )("%s is rejected where the index says", (file, path) => {
    const text = fixtureText("invalid", file);
    if (path === null) {
      expect(() => parseDocument(text)).toThrowError(JsonSyntaxError);
    } else {
      expect(() => normalizeDocument(parseDocument(text))).toThrowError(
        expect.objectContaining({ name: "DocumentError", path }),
      );
    }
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
        },
      }),
    );
    expect(spec["mechanics"]).toMatchObject({
      enabled: false,
      contactStiffness: 10000,
    });
    expect(spec["numerics"].contact.maxIterations).toBe(20000);
  });

  it("drops the status", () => {
    const normalized = normalizeDocument({
      ...colony({}),
      status: { anything: null },
    });
    expect(normalized).not.toHaveProperty("status");
    expect(normalized.metadata).toEqual({ name: "colony" });
  });
});

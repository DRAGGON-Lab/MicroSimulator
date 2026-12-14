import type { Model } from "@microsimulator/model";
import { describe as suite, expect, it } from "vitest";

import {
  describe,
  documentText,
  issuePath,
  issuesAt,
  modelOf,
  newModel,
  readDocument,
  setAt,
  valueAt,
} from "../src/document/document.ts";

const run = (model: object) => ({
  apiVersion: "microsimulator.org/v1alpha1",
  kind: "Run",
  metadata: { name: "r" },
  spec: { model },
});

suite("a member of a model", () => {
  it("is found by the keys and indices that lead to it", () => {
    const model = newModel();
    expect(valueAt(model, ["spec", "strains", 0, "name"])).toBe("cell");
    expect(
      valueAt(model, ["spec", "mechanics", "contactStiffness"]),
    ).toBeUndefined();
    expect(valueAt(model, ["spec", "title", "length", "x"])).toBeUndefined();
  });

  it("is set where it was, or made with what leads to it", () => {
    const model = newModel() as unknown as Record<string, unknown>;
    setAt(model, ["spec", "strains", 0, "radius"], 0.4);
    setAt(model, ["spec", "mechanics", "load", "type"], "Linear");
    setAt(model, ["spec", "strains", 0, "founders", 1, "position"], [1, 2, 3]);
    expect(valueAt(model, ["spec", "strains", 0, "radius"])).toBe(0.4);
    expect(valueAt(model, ["spec", "mechanics"])).toEqual({
      load: { type: "Linear" },
    });
    expect(valueAt(model, ["spec", "strains", 0, "founders"])).toEqual([
      {},
      { position: [1, 2, 3] },
    ]);
  });

  it("is removed with the objects its removal leaves empty", () => {
    const model = newModel() as unknown as Record<string, unknown>;
    setAt(model, ["spec", "mechanics", "load", "type"], "Linear");
    setAt(model, ["spec", "mechanics", "contactStiffness"], 2);
    setAt(model, ["spec", "mechanics", "load", "type"], undefined);
    expect(valueAt(model, ["spec", "mechanics"])).toEqual({
      contactStiffness: 2,
    });
    setAt(model, ["spec", "mechanics", "contactStiffness"], undefined);
    expect(valueAt(model, ["spec", "mechanics"])).toBeUndefined();
    // Removing what is not there changes nothing.
    setAt(model, ["spec", "flowFeedback", "hindrance"], undefined);
    expect(valueAt(model, ["spec", "flowFeedback"])).toBeUndefined();
  });

  it("is taken out of a list, which closes up", () => {
    const model = newModel() as unknown as Record<string, unknown>;
    setAt(model, ["spec", "strains", 0, "founders", 1], { length: 2 });
    setAt(model, ["spec", "strains", 0, "founders", 0], undefined);
    expect(valueAt(model, ["spec", "strains", 0, "founders"])).toEqual([
      { length: 2 },
    ]);
  });

  it("is named as an issue names it", () => {
    const model = newModel();
    expect(issuePath(model, ["spec", "strains", 1, "growth"])).toBe(
      "$.spec.strains[1].growth",
    );
    expect(
      issuePath(run({}) as never, [
        "spec",
        "environment",
        "media",
        0,
        "signal",
      ]),
    ).toBe("$.spec.model.spec.environment.media[0].signal");
    expect(issuePath(model, ["metadata", "name"])).toBe("$.metadata.name");
  });
});

suite("an open document", () => {
  it("says what the model comes to and what stops it", () => {
    const open = describe(newModel(), null);
    expect(open.run?.kind).toBe("Run");
    expect(open.effective.spec?.mechanics?.contactStiffness).toBe(10000);
    expect(open.effective.metadata?.name).toBe("untitled");
    expect(open.symbols.properties).toEqual(["division length"]);
    expect(open.issues).toEqual([]);
    expect(open.dirty).toBe(false);
  });

  it("stays open when an edit leaves it unreadable", () => {
    const first = describe(newModel(), "/m.json");
    const broken = structuredClone(first.document) as Model;
    broken.spec!.strains![0]!.name = "";
    const open = describe(broken, "/m.json", first);
    expect(open.run).toBeNull();
    expect(open.dirty).toBe(true);
    expect(open.issues.map((issue) => issue.path)).toEqual([
      "$.spec.strains[0].name",
    ]);
    // What it last came to is still there for the form to show.
    expect(open.effective.spec?.strains?.[0]?.name).toBe("cell");
    expect(issuesAt(open, ["spec", "strains", 0])).toHaveLength(1);
    expect(issuesAt(open, ["spec", "strains", 1])).toHaveLength(0);
    expect(issuesAt(open, ["spec", "environment"])).toHaveLength(0);
  });

  it("holds the model of a run that carries one", () => {
    const { metadata, spec } = newModel();
    const open = readDocument(JSON.stringify(run({ metadata, spec })), null);
    expect(modelOf(open.document).spec?.strains).toHaveLength(1);
    expect(open.effective.spec?.title).toBe("Untitled model");
  });

  it("saves only overrides and keeps the editor state intact", () => {
    const model = newModel();
    model.spec!.mechanics = {
      pairResistance: 1,
      roofModulus: 0,
      wallStiffness: 20000,
    };
    const before = structuredClone(model);
    const reopened = readDocument(documentText(model), null);
    expect(model).toEqual(before);
    expect(modelOf(reopened.document).spec?.mechanics).toEqual({
      pairResistance: 1,
    });
    expect(reopened.effective.spec?.mechanics).toMatchObject(
      before.spec!.mechanics!,
    );
  });

  it("is written as a file that reads back the same", () => {
    const text = documentText(newModel());
    expect(text.endsWith("}\n")).toBe(true);
    expect(readDocument(text, null).document).toEqual(newModel());
  });
});

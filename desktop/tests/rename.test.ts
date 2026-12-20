import {
  normalizeDocument,
  symbolsOf,
  type Model,
} from "@microsimulator/model";
import { describe, expect, it } from "vitest";

import { modelOf } from "../src/document/document.ts";
import { rename as renameIn, type Kind } from "../src/document/rename.ts";

const rename = (document: Model, kind: Kind, from: string, to: string) =>
  renameIn(modelOf(document), kind, from, to);

function model(): Model {
  return {
    apiVersion: "microsimulator.org/v1alpha1",
    kind: "Model",
    metadata: { name: "m" },
    spec: {
      strains: [
        {
          name: "sender",
          growth: {
            op: "Divide",
            args: [{ signal: "AHL" }, { species: "LuxI" }],
          },
          expression: [
            {
              name: "LuxI",
              value: { op: "Negate", args: [{ species: "LuxI" }] },
            },
          ],
          exchange: [{ name: "AHL", value: { species: "LuxI" } }],
          initialSpecies: [
            { name: "LuxI", value: { type: "Constant", value: 1 } },
          ],
          initialProperties: [
            { name: "copies", value: { type: "Constant", value: 4 } },
          ],
          partitions: [["copies"]],
          death: { op: "Equal", args: [{ property: "copies" }, 0] },
          transitions: [
            { target: "receiver", neighbors: ["receiver"], probability: 0.1 },
          ],
          founders: [
            {
              species: [{ name: "LuxI", value: 2 }],
              properties: [{ name: "copies", value: 3 }],
            },
          ],
        },
        {
          name: "receiver",
          transitions: [{ target: "sender", condition: { signal: "AHL" } }],
        },
      ],
      environment: {
        device: {
          type: "Chamber",
          ports: [{ side: "YLower", media: [{ name: "AHL", value: 1 }] }],
        },
        reservoirs: [
          {
            name: "feed",
            volume: 1,
            initial: [{ name: "AHL", value: 2 }],
            feed: [{ name: "AHL", value: 3 }],
          },
        ],
        media: [{ signal: "AHL", diffusion: 1 }],
        removal: { op: "Greater", args: [{ signal: "AHL" }, 9] },
      },
      references: [
        {
          subject: { type: "Species", name: "LuxI" },
          qualifier: "bqbiol:isVersionOf",
          resource: "https://identifiers.org/uniprot/P12747",
        },
        {
          subject: { type: "Strain", name: "receiver" },
          qualifier: "bqbiol:hasTaxon",
          resource: "https://identifiers.org/taxonomy/562",
        },
      ],
    },
  };
}

const text = (document: Model) => JSON.stringify(document);

describe("renaming what a model names", () => {
  it.each([
    ["strain", "receiver", "listener"],
    ["signal", "AHL", "autoinducer"],
    ["species", "LuxI", "synthase"],
    ["property", "copies", "plasmids"],
  ] as const)("changes a %s wherever the model names it", (kind, from, to) => {
    const document = model();
    expect(() => normalizeDocument(document)).not.toThrowError();
    rename(document, kind, from, to);
    // The old name is gone, and the model still says the same thing.
    expect(text(document)).not.toContain(`"${from}"`);
    expect(text(document)).toContain(`"${to}"`);
    expect(() => normalizeDocument(document)).not.toThrowError();
    expect(text(document).replaceAll(`"${to}"`, `"${from}"`)).toBe(
      text(model()),
    );
  });

  it("leaves another kind of the same name alone", () => {
    const document = model();
    rename(document, "species", "AHL", "other");
    rename(document, "signal", "LuxI", "other");
    rename(document, "strain", "copies", "other");
    expect(text(document)).toBe(text(model()));
  });

  it("keeps the order that numbers a model's channels", () => {
    const document = model();
    const before = symbolsOf(document.spec ?? {});
    rename(document, "species", "LuxI", "synthase");
    rename(document, "property", "copies", "plasmids");
    expect(symbolsOf(document.spec ?? {})).toEqual({
      signals: before.signals,
      species: ["synthase"],
      properties: ["division length", "plasmids"].filter(
        (name) =>
          name !== "division length" || before.properties.includes(name),
      ),
    });
  });
});

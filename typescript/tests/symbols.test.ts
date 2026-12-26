import { expect, describe, it } from "vitest";

import { symbolsOf } from "../src/symbols.ts";

describe("the channels of a model", () => {
  it("are numbered in the order the specification states", () => {
    const symbols = symbolsOf({
      environment: {
        media: [
          { signal: "nutrient", diffusion: 40 },
          { signal: "AHL", diffusion: 30 },
        ],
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

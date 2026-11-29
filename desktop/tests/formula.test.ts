import {
  symbolsOf,
  type Expression,
  type Model,
  type Symbols,
} from "@microsimulator/model";
import { describe, expect, it } from "vitest";

import {
  FormulaError,
  parseFormula,
  printFormula,
  readsOf,
} from "../src/formula/formula.ts";

const fixtures = import.meta.glob<string>(
  "../../spec/v1alpha1/examples/*.model.json",
  { query: "?raw", import: "default", eager: true },
);

const symbols: Symbols = {
  signals: ["nutrient", "AHL"],
  species: ["LuxI", "GFP", "Green reporter"],
  properties: ["copies"],
};
const parse = (text: string) => parseFormula(text, symbols);
const print = (expression: Expression) => printFormula(expression, symbols);

const nutrient = { signal: "nutrient" };
const gfp = { species: "GFP" };

// An expression with each number at binary32, as a document holds it.
function single(expression: Expression): Expression {
  if (typeof expression === "number") {
    return Math.fround(expression);
  }
  return "args" in expression
    ? ({ op: expression.op, args: expression.args.map(single) } as Expression)
    : expression;
}

// Every expression a value holds, wherever it sits.
function expressionsIn(value: unknown, found: Expression[]): void {
  if (Array.isArray(value)) {
    value.forEach((item) => expressionsIn(item, found));
  } else if (typeof value === "object" && value !== null) {
    const held = value as Record<string, unknown>;
    if (
      "op" in held ||
      (Object.keys(held).length === 1 &&
        ["signal", "species", "property", "cell"].some((key) => key in held))
    ) {
      found.push(held as Expression);
    } else {
      Object.values(held).forEach((item) => expressionsIn(item, found));
    }
  }
}

describe("a formula", () => {
  it.each<[string, Expression]>([
    ["2", 2],
    ["-4", -4],
    ["nutrient", nutrient],
    ['"Green reporter"', { species: "Green reporter" }],
    ["species(toxin)", { species: "toxin" }],
    ['property("plasmid count")', { property: "plasmid count" }],
    ["cell.length", { cell: "Length" }],
    ["cell.volumeChangeRate", { cell: "VolumeChangeRate" }],
    ["nutrient + 1", { op: "Add", args: [nutrient, 1] }],
    [
      "nutrient / (5 + nutrient)",
      { op: "Divide", args: [nutrient, { op: "Add", args: [5, nutrient] }] },
    ],
    [
      "1 - 2 - 3",
      { op: "Subtract", args: [{ op: "Subtract", args: [1, 2] }, 3] },
    ],
    [
      "2 * GFP + 1",
      { op: "Add", args: [{ op: "Multiply", args: [2, gfp] }, 1] },
    ],
    ["GFP ^ 2", { op: "Power", args: [gfp, 2] }],
    ["-GFP ^ 2", { op: "Negate", args: [{ op: "Power", args: [gfp, 2] }] }],
    ["2 ^ 3 ^ 2", { op: "Power", args: [2, { op: "Power", args: [3, 2] }] }],
    ["GFP ^ -2", { op: "Power", args: [gfp, -2] }],
    ["-GFP", { op: "Negate", args: [gfp] }],
    ["max(nutrient, 0)", { op: "Maximum", args: [nutrient, 0] }],
    ["exp(GFP)", { op: "Exponential", args: [gfp] }],
    [
      "abs(cell.y)",
      {
        op: "Maximum",
        args: [{ cell: "Y" }, { op: "Negate", args: [{ cell: "Y" }] }],
      },
    ],
    ["GFP > 9", { op: "Greater", args: [gfp, 9] }],
    [
      "copies != 0",
      {
        op: "Select",
        args: [{ op: "Equal", args: [{ property: "copies" }, 0] }, 0, 1],
      },
    ],
    ["not GFP", { op: "Select", args: [gfp, 0, 1] }],
    [
      "GFP > 1 and nutrient < 2",
      {
        op: "Select",
        args: [
          { op: "Greater", args: [gfp, 1] },
          { op: "Select", args: [{ op: "Less", args: [nutrient, 2] }, 1, 0] },
          0,
        ],
      },
    ],
    [
      "GFP or nutrient",
      {
        op: "Select",
        args: [gfp, 1, { op: "Select", args: [nutrient, 1, 0] }],
      },
    ],
    ["select(GFP, 2, 3)", { op: "Select", args: [gfp, 2, 3] }],
  ])("%s states its expression, and is written back the same", (text, tree) => {
    expect(parse(text)).toEqual(tree);
    expect(print(tree)).toBe(text);
  });

  it.each<[string, Expression]>([
    ["1.5e-3", 0.0015],
    [".5", 0.5],
    ["signal(nutrient)", nutrient],
    ["pow(GFP, 2)", { op: "Power", args: [gfp, 2] }],
    ["((nutrient))", nutrient],
    [
      "not not GFP",
      { op: "Select", args: [{ op: "Select", args: [gfp, 0, 1] }, 0, 1] },
    ],
  ])("%s is read, though it is written back another way", (text, tree) => {
    expect(parse(text)).toEqual(tree);
    expect(parse(print(tree))).toEqual(tree);
  });

  it.each<[Expression, string]>([
    [{ op: "Add", args: [1, { op: "Add", args: [2, 3] }] }, "1 + (2 + 3)"],
    [{ op: "Power", args: [{ op: "Power", args: [2, 3] }, 2] }, "(2 ^ 3) ^ 2"],
    [{ op: "Power", args: [-2, 2] }, "(-2) ^ 2"],
    [{ op: "Negate", args: [2] }, "-(2)"],
    [{ op: "Subtract", args: [1, -2] }, "1 - -2"],
    [{ op: "Less", args: [{ op: "Less", args: [1, 2] }, 3] }, "(1 < 2) < 3"],
    [{ species: "nutrient" }, "species(nutrient)"],
    [{ species: "max" }, 'species("max")'],
    [{ signal: "two words" }, 'signal("two words")'],
    [{ op: "Select", args: [gfp, 1, 0] }, "select(GFP, 1, 0)"],
  ])("writes %j so that it is read back the same", (tree, text) => {
    expect(print(tree)).toBe(text);
    expect(parse(text)).toEqual(tree);
  });

  it.each<[string, string, number, number]>([
    ["", "not empty", 0, 0],
    ["nutrient +", "ends where a value is expected", 10, 10],
    ["toxin > 9", "no signal, species, or property", 0, 5],
    ["max(nutrient)", "max takes 2 values", 0, 13],
    ["(nutrient", "')' is missing", 9, 9],
    ["nutrient $ 2", "'$' has no meaning", 9, 10],
    ["cell.mass", "A cell has no 'mass'", 5, 9],
    ["nutrient 2", "'2' is not expected here", 9, 10],
    ["1 < 2 < 3", "'<' is not expected here", 6, 7],
  ])("%s is rejected: %s", (text, message, from, to) => {
    let thrown: unknown;
    try {
      parse(text);
    } catch (error) {
      thrown = error;
    }
    expect(thrown).toBeInstanceOf(FormulaError);
    const error = thrown as FormulaError;
    expect(error.message).toContain(message);
    expect([error.from, error.to]).toEqual([from, to]);
  });

  it("asks which is meant by a name two kinds share", () => {
    const shared = { ...symbols, properties: ["GFP"] };
    expect(() => parseFormula("GFP", shared)).toThrowError(
      "both a species and a property",
    );
    expect(parseFormula("property(GFP)", shared)).toEqual({ property: "GFP" });
    expect(printFormula({ species: "GFP" }, shared)).toBe("species(GFP)");
  });

  it("says what it reads", () => {
    expect(readsOf(parse("LuxI * max(nutrient, 0) + copies / LuxI"))).toEqual({
      signals: ["nutrient"],
      species: ["LuxI"],
      properties: ["copies"],
    });
  });
});

describe("the expressions of the specification's fixtures", () => {
  it.each(Object.entries(fixtures))(
    "%s are written and read back",
    (_, text) => {
      const spec = (JSON.parse(text) as Model).spec ?? {};
      const held = symbolsOf(spec);
      const found: Expression[] = [];
      expressionsIn(spec.strains, found);
      expressionsIn(spec.environment?.removal, found);
      for (const expression of found) {
        const formula = printFormula(expression, held);
        expect(single(parseFormula(formula, held)), formula).toEqual(
          single(expression),
        );
      }
    },
  );

  it("hold expressions to test with", () => {
    const found: Expression[] = [];
    for (const text of Object.values(fixtures)) {
      expressionsIn((JSON.parse(text) as Model).spec?.strains, found);
    }
    expect(found.length).toBeGreaterThan(40);
  });
});

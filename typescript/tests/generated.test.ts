import { describe, expect, it } from "vitest";

import { stale } from "../scripts/generate.ts";
import type {
  Device,
  Distribution,
  Expression,
  Model,
  Run,
} from "../src/generated/documents.ts";

describe("the generated sources", () => {
  it("are what the schemas give", () => {
    expect(stale()).toEqual([]);
  });

  it("type the documents of the specification", () => {
    const growth: Expression = {
      op: "Divide",
      args: [
        { signal: "nutrient" },
        { op: "Add", args: [{ signal: "nutrient" }, 5] },
      ],
    };
    const length: Distribution = { type: "Uniform", lower: 3.2, upper: 3.8 };
    const model: Model = {
      apiVersion: "microsimulator.org/v1alpha1",
      kind: "Model",
      metadata: { name: "colony" },
      spec: {
        strains: [
          { name: "cell", growth, divisionLength: length, founders: [{}] },
        ],
        environment: { device: { type: "Dish", radius: 20 } },
      },
    };
    const run: Run = {
      apiVersion: "microsimulator.org/v1alpha1",
      kind: "Run",
      metadata: { name: "colony-seed-7" },
      spec: {
        model: { spec: model.spec ?? {} },
        seed: "7",
        stop: { steps: 200 },
      },
    };
    expect(run.spec.model?.spec?.strains?.[0]?.name).toBe("cell");

    // @ts-expect-error An operation takes exactly as many operands as it has.
    const arity: Expression = { op: "Add", args: [1] };
    // @ts-expect-error A device is one of the five the specification names.
    const device: Device = { type: "Flask" };
    // @ts-expect-error A run names its model or holds it, and never both.
    const both: Run["spec"] = { modelRef: { name: "colony" }, model: {} };
    expect([arity, device, both]).toHaveLength(3);
  });
});

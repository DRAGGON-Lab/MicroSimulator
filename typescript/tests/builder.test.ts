import { describe, expect, it } from "vitest";

import {
  abs,
  cell,
  chamber,
  constant,
  dish,
  exp,
  exponentialLoad,
  Expr,
  growthYield,
  layout,
  linearLoad,
  log,
  max,
  min,
  model,
  ModelError,
  monod,
  noisy,
  normal,
  normalizeDocument,
  onContactWith,
  pow,
  property,
  pulse,
  resourceNameFrom,
  select,
  signal,
  species,
  strain,
  uniform,
  when,
} from "../src/index.ts";

const json = (value: unknown) => JSON.parse(JSON.stringify(value));
const nutrient = signal("nutrient");
const gfp = species("GFP");
const copies = property("copies");

describe("an expression", () => {
  it("reads signals, species, properties, and the cell", () => {
    expect(json(nutrient)).toEqual({ signal: "nutrient" });
    expect(json(gfp)).toEqual({ species: "GFP" });
    expect(json(copies)).toEqual({ property: "copies" });
    expect(json(cell.growthRate)).toEqual({ cell: "GrowthRate" });
    expect(json(cell.volumeChangeRate)).toEqual({ cell: "VolumeChangeRate" });
  });

  it.each([
    ["plus", nutrient.plus(1), "Add"],
    ["minus", nutrient.minus(1), "Subtract"],
    ["times", nutrient.times(1), "Multiply"],
    ["over", nutrient.over(1), "Divide"],
    ["toThe", nutrient.toThe(1), "Power"],
    ["lessThan", nutrient.lessThan(1), "Less"],
    ["atMost", nutrient.atMost(1), "LessEqual"],
    ["greaterThan", nutrient.greaterThan(1), "Greater"],
    ["atLeast", nutrient.atLeast(1), "GreaterEqual"],
    ["equals", nutrient.equals(1), "Equal"],
    ["max", max(nutrient, 1), "Maximum"],
    ["min", min(nutrient, 1), "Minimum"],
    ["pow", pow(nutrient, 1), "Power"],
  ])("%s is the operation %s", (_, expression, op) => {
    expect(json(expression)).toEqual({ op, args: [{ signal: "nutrient" }, 1] });
  });

  it("writes the operations of one operand", () => {
    expect(json(nutrient.negated())).toEqual({
      op: "Negate",
      args: [{ signal: "nutrient" }],
    });
    expect(json(exp(gfp))).toEqual({
      op: "Exponential",
      args: [{ species: "GFP" }],
    });
    expect(json(log(2))).toEqual({ op: "Logarithm", args: [2] });
  });

  it("builds logic and absolute value from the operations a document has", () => {
    const a = { signal: "nutrient" };
    const b = { species: "GFP" };
    expect(json(nutrient.notEquals(gfp))).toEqual({
      op: "Select",
      args: [{ op: "Equal", args: [a, b] }, 0, 1],
    });
    expect(json(nutrient.not())).toEqual({ op: "Select", args: [a, 0, 1] });
    expect(json(nutrient.and(gfp))).toEqual({
      op: "Select",
      args: [a, { op: "Select", args: [b, 1, 0] }, 0],
    });
    expect(json(nutrient.or(gfp))).toEqual({
      op: "Select",
      args: [a, 1, { op: "Select", args: [b, 1, 0] }],
    });
    expect(json(abs(cell.y))).toEqual({
      op: "Maximum",
      args: [{ cell: "Y" }, { op: "Negate", args: [{ cell: "Y" }] }],
    });
    expect(json(select(nutrient, 2, gfp))).toEqual({
      op: "Select",
      args: [a, 2, b],
    });
  });

  it("writes a Monod response and a growth yield", () => {
    const available = { op: "Maximum", args: [{ signal: "nutrient" }, 0] };
    expect(json(monod(nutrient, { rate: 2, half: 5 }))).toEqual({
      op: "Divide",
      args: [
        { op: "Multiply", args: [2, available] },
        { op: "Add", args: [5, available] },
      ],
    });
    expect(json(growthYield(0.5))).toEqual({
      op: "Divide",
      args: [{ cell: "VolumeChangeRate" }, 0.5],
    });
  });

  it("round-trips the form a document holds", () => {
    const held = json(monod(nutrient));
    expect(json(Expr.from(held))).toEqual(held);
  });

  it("rejects what no document can hold", () => {
    expect(() => nutrient.plus(Number.NaN)).toThrowError(ModelError);
    expect(() => nutrient.times(1e39)).toThrowError(ModelError);
    expect(() => monod(nutrient, { half: 0 })).toThrowError(ModelError);
    expect(() => growthYield(0)).toThrowError(ModelError);
    expect(() => signal("")).toThrowError(ModelError);
  });
});

describe("a distribution", () => {
  it("is written with its type", () => {
    expect(json(constant(3))).toEqual({ type: "Constant", value: 3 });
    expect(json(uniform(1, 2))).toEqual({
      type: "Uniform",
      lower: 1,
      upper: 2,
    });
    expect(json(noisy(0.4, 0.6))).toEqual(json(uniform(0.4, 0.6)));
    expect(json(normal(3, 0.1).atLeast(2).atMost(4))).toEqual({
      type: "Normal",
      mean: 3,
      deviation: 0.1,
      minimum: 2,
      maximum: 4,
    });
  });

  it("is ordered", () => {
    expect(() => uniform(2, 1)).toThrowError(ModelError);
    expect(() => normal(1, -1)).toThrowError(ModelError);
    expect(() => constant(1).atLeast(2).atMost(1)).toThrowError(ModelError);
  });
});

describe("a strain", () => {
  it("states each rule with one verb", () => {
    const sender = strain("sender");
    const receiver = strain("receiver")
      .withRadius(0.4)
      .grows(0.5)
      .expresses(gfp, nutrient.times(2))
      .secretes(nutrient, 1)
      .degrades(nutrient, 0.1)
      .reports(species("report"), gfp)
      .dividesAfterAdding(2, "XYZ")
      .splittingAt(uniform(0.4, 0.6))
      .reorienting("Any")
      .inheriting([gfp], noisy(0.4, 0.6))
      .partitioning([copies])
      .sharing([property("mRNA")])
      .sticksTo("cell", 4)
      .chains(800)
      .slowsDiffusion(0.25)
      .sheds("slime", Expr.of(0.5))
      .reacts({ mRNA: 1 }, copies.times(2))
      .anchoring()
      .swims(20)
      .tumblesInPlane(gfp.times(3))
      .diesWhen(gfp.greaterThan(9))
      .becomes(sender, onContactWith([sender], 0.25))
      .becomes("sender", when(copies.equals(0)))
      .startingWith(gfp, 1)
      .startingWith(copies, uniform(2, 4));
    expect(receiver.toJSON()).toEqual({
      name: "receiver",
      radius: 0.4,
      growth: 0.5,
      expression: [{ name: "GFP", value: json(nutrient.times(2)) }],
      exchange: [{ name: "nutrient", value: 1 }],
      degradation: [{ name: "nutrient", value: 0.1 }],
      assignment: [{ name: "report", value: { species: "GFP" } }],
      divisionLength: { type: "Constant", value: 2 },
      addsLength: true,
      divisionFraction: json(uniform(0.4, 0.6)),
      jitter: "XYZ",
      divisionAxis: "Any",
      inheritance: [{ name: "GFP", value: json(uniform(0.4, 0.6)) }],
      partitions: [["copies"]],
      shares: ["mRNA"],
      cohesion: [{ name: "cell", value: 4 }],
      jointStrength: 800,
      diffusionInside: 0.25,
      shedding: [{ name: "slime", value: Expr.of(0.5).toJSON() }],
      reactions: [
        {
          changes: [{ name: "mRNA", value: 1 }],
          propensity: json(copies.times(2)),
        },
      ],
      anchors: true,
      swimming: 20,
      tumbling: json(gfp.times(3)),
      tumblesInPlane: true,
      death: json(gfp.greaterThan(9)),
      transitions: [
        { target: "sender", neighbors: ["sender"], rate: 0.25 },
        { target: "sender", condition: json(copies.equals(0)) },
      ],
      initialSpecies: [{ name: "GFP", value: { type: "Constant", value: 1 } }],
      initialProperties: [{ name: "copies", value: json(uniform(2, 4)) }],
    });
  });

  it("consumes a signal as a negative exchange", () => {
    expect(strain("c").consumes(nutrient, 2).toJSON().exchange).toEqual([
      { name: "nutrient", value: { op: "Negate", args: [2] } },
    ]);
  });

  it("keeps the last rule stated for a name, where the first was", () => {
    const stated = strain("c")
      .expresses(gfp, 1)
      .expresses(species("RFP"), 2)
      .expresses(gfp, 3)
      .toJSON();
    expect(stated.expression).toEqual([
      { name: "GFP", value: 3 },
      { name: "RFP", value: 2 },
    ]);
  });

  it("divides by the last rule stated", () => {
    const byLength = strain("c").dividesWhen(gfp).dividesAt(3).toJSON();
    expect(byLength).toMatchObject({ divisionLength: constant(3).toJSON() });
    expect(byLength).not.toHaveProperty("divisionCondition");
    const byCondition = strain("c").dividesAt(3).dividesWhen(gfp).toJSON();
    expect(byCondition).toMatchObject({
      divisionCondition: { species: "GFP" },
    });
    expect(byCondition).not.toHaveProperty("divisionLength");
  });

  it("rejects what no document can hold", () => {
    expect(() => strain("")).toThrowError(ModelError);
    expect(() => strain("c").withRadius(0)).toThrowError(ModelError);
    expect(() => strain("c").partitioning([])).toThrowError(ModelError);
    expect(() => strain("c").reacts({}, 1)).toThrowError(ModelError);
    expect(() => strain("c").reacts({ n: 0.5 }, 1)).toThrowError(ModelError);
    expect(() => onContactWith([], 0.5)).toThrowError(ModelError);
    expect(() => onContactWith(["c"], -1)).toThrowError(ModelError);
    expect(() => onContactWith(["c"], 1, 0)).toThrowError(ModelError);
  });
});

describe("an environment", () => {
  it("holds a device, its media, and what removes cells", () => {
    const environment = layout({
      boxes: [{ low: [0, 0, 0], high: [30, 120, 1.5] }],
      size: [30, 120],
      ports: [
        { side: "YLower", speed: 20, media: { nutrient: 5 } },
        { side: "YUpper" },
      ],
    })
      .carrying(nutrient, { diffusion: 40, inlet: 10 })
      .carrying(signal("AHL"), { diffusion: 30, inlet: pulse(0, 5, 10, 20) })
      .removingCellsWhere(abs(cell.y).greaterThan(50))
      .removingCellsWhere(cell.x.lessThan(-10));
    expect(environment.toJSON()).toEqual({
      device: {
        type: "Layout",
        boxes: [{ low: [0, 0, 0], high: [30, 120, 1.5] }],
        size: [30, 120],
        ports: [
          {
            side: "YLower",
            speed: 20,
            media: [{ name: "nutrient", value: 5 }],
          },
          { side: "YUpper" },
        ],
      },
      media: [
        { signal: "nutrient", diffusion: 40, inlet: { initial: 10 } },
        {
          signal: "AHL",
          diffusion: 30,
          inlet: { initial: 0, times: [10, 20], values: [5, 0] },
        },
      ],
      removal: json(abs(cell.y).greaterThan(50).or(cell.x.lessThan(-10))),
    });
    expect(environment.numerics()).toEqual({});
  });

  it("replaces the medium of a signal carried again", () => {
    const media = dish()
      .carrying(nutrient, { diffusion: 1 })
      .carrying(nutrient, { diffusion: 2 })
      .toJSON().media;
    expect(media).toEqual([{ signal: "nutrient", diffusion: 2 }]);
  });

  it("states its numerics apart from the device", () => {
    const environment = layout({
      boxes: [{ low: [0, 0, 0], high: [10, 10, 2] }],
      size: [10, 10],
      ports: [{ low: 1, high: 5, speed: 2, media: { nutrient: 3 } }],
    })
      .resolvedAt([1, 1, 0.5])
      .advecting("VanLeer")
      .solving({ maxIterations: 50 });
    expect(environment.toJSON().device).toEqual({
      type: "Layout",
      boxes: [{ low: [0, 0, 0], high: [10, 10, 2] }],
      size: [10, 10],
      ports: [
        { low: 1, high: 5, speed: 2, media: [{ name: "nutrient", value: 3 }] },
      ],
    });
    expect(environment.numerics()).toEqual({
      lattice: { spacing: [1, 1, 0.5] },
      signals: {
        advection: "VanLeer",
        solver: { maxIterations: 50 },
      },
    });
  });

  it("rejects what no document can hold", () => {
    expect(() => dish().resolvedAt([1, 0, 1])).toThrowError(ModelError);
  });
});

describe("a model builder", () => {
  const ecoli = strain("E. coli").grows(0.5).dividesAt(uniform(3.2, 3.8));

  it("writes a Model that holds only what was stated", () => {
    expect(model("Colony").inoculate(ecoli, [{}]).document()).toEqual({
      apiVersion: "microsimulator.org/v1alpha1",
      kind: "Model",
      metadata: { name: "colony" },
      spec: {
        title: "Colony",
        strains: [{ ...ecoli.toJSON(), founders: [{}] }],
      },
    });
  });

  it("puts each setting where the specification keeps it", () => {
    const { metadata, spec } = model("Quorum clock")
      .resourceName("clock")
      .describing("A synchronized oscillator.")
      .timeUnit("min")
      .about({ license: "CC-BY-4.0" })
      .reference(
        ecoli,
        "bqbiol:hasTaxon",
        "https://identifiers.org/taxonomy/562",
      )
      .reference("Model", "bqmodel:isDescribedBy", "https://doi.org/10.1000/x")
      .inside(
        dish().carrying(nutrient, { diffusion: 40 }).resolvedAt([2, 2, 0.75]),
      )
      .inoculate(ecoli, [
        {
          position: [1, 0, 0],
          fixed: true,
          species: { GFP: 2 },
          properties: { copies: 4 },
        },
      ])
      .mechanics({
        contactStiffness: 2000,
        maxIterations: 500,
        load: exponentialLoad(0.1),
      })
      .resolvingFlowEvery(5, { hindrance: 3 })
      .solvingFlowTo(1e-5, 9)
      .refreshingDegradationEvery(2, 6)
      .steppingBy(0.02)
      .document();
    expect(metadata).toEqual({ name: "clock" });
    expect(spec).toMatchObject({
      title: "Quorum clock",
      description: "A synchronized oscillator.",
      units: { time: "min" },
      about: { license: "CC-BY-4.0" },
      references: [
        {
          subject: { type: "Strain", name: "E. coli" },
          qualifier: "bqbiol:hasTaxon",
          resource: "https://identifiers.org/taxonomy/562",
        },
        {
          subject: { type: "Model" },
          qualifier: "bqmodel:isDescribedBy",
          resource: "https://doi.org/10.1000/x",
        },
      ],
      mechanics: {
        contactStiffness: 2000,
        load: { type: "Exponential", sensitivity: 0.1 },
      },
      flowFeedback: { hindrance: 3 },
      degradation: { averagingRadius: 6 },
      numerics: {
        timeStep: 0.02,
        lattice: { spacing: [2, 2, 0.75] },
        contact: { maxIterations: 500 },
        flow: { resolveInterval: 5, tolerance: 1e-5, maxIterations: 9 },
        degradation: { interval: 2 },
      },
    });
    expect(spec?.strains?.[0]?.founders).toEqual([
      {
        position: [1, 0, 0],
        fixed: true,
        species: [{ name: "GFP", value: 2 }],
        properties: [{ name: "copies", value: 4 }],
      },
    ]);
  });

  it("writes mechanics that are off", () => {
    const spec = model("m").withoutMechanics().document().spec;
    expect(spec?.mechanics).toEqual({ enabled: false });
  });

  it("writes a Run that holds the model inline", () => {
    const builder = model("Colony").inoculate(ecoli, [{}]).steppingBy(0.05);
    const run = builder.runDocument({
      name: "colony-seed-7",
      seed: 2n ** 64n - 1n,
      stop: { steps: 200 },
      backend: { type: "Metal" },
    });
    expect(run).toEqual({
      apiVersion: "microsimulator.org/v1alpha1",
      kind: "Run",
      metadata: { name: "colony-seed-7" },
      spec: {
        model: { metadata: { name: "colony" }, spec: builder.document().spec },
        seed: "18446744073709551615",
        stop: { steps: 200 },
        backend: { type: "Metal" },
      },
    });
    expect(builder.runDocument().metadata).toEqual({ name: "colony" });
    expect(builder.runDocument({ seed: 42 }).spec.seed).toBe("42");
    expect(() => normalizeDocument(run)).not.toThrowError();
  });

  it("writes documents the specification accepts", () => {
    const document = model("Dish")
      .inside(dish({ radius: 20 }))
      .inoculate(ecoli, [{}])
      .document();
    expect(normalizeDocument(document)).toMatchObject({
      spec: {
        environment: { device: { type: "Dish", radius: 20, height: 2 } },
      },
    });
    const walled = model("Chamber")
      .inside(chamber({ planes: [{ point: [0, -5, 0] }] }))
      .inoculate(ecoli, [{}])
      .mechanics({ load: linearLoad(200) });
    expect(() => normalizeDocument(walled.document())).not.toThrowError();
  });

  it("names a resource from a title", () => {
    expect(resourceNameFrom("Microfluidic trap")).toBe("microfluidic-trap");
    expect(resourceNameFrom("  E. coli / LuxI (v2)  ")).toBe("e-coli-luxi-v2");
    expect(resourceNameFrom("!!!")).toBe("model");
    expect(resourceNameFrom(`${"a".repeat(62)} colony`)).toBe("a".repeat(62));
    expect(resourceNameFrom("é".repeat(3) + "a")).toBe("a");
  });

  it("rejects what no document can hold", () => {
    expect(() => model("")).toThrowError(ModelError);
    expect(() => model("m").resourceName("Not A Name")).toThrowError(
      ModelError,
    );
    expect(() => model("m").steppingBy(0)).toThrowError(ModelError);
    expect(() => model("m").resolvingFlowEvery(0)).toThrowError(ModelError);
    expect(() => model("m").runDocument({ seed: -1 })).toThrowError(ModelError);
    expect(() => model("m").runDocument({ seed: 2n ** 64n })).toThrowError(
      ModelError,
    );
    expect(() => model("m").runDocument({ seed: 2 ** 60 })).toThrowError(
      ModelError,
    );
    expect(() => linearLoad(1, 2)).toThrowError(ModelError);
    expect(() => exponentialLoad(-1)).toThrowError(ModelError);
  });
});

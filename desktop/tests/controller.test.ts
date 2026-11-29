import { describe, expect, it } from "vitest";

import {
  readDocument,
  runWith,
  type RunSettings,
} from "../src/app/controller.ts";
import { decodeFrame } from "../src/engine/tauri.ts";
import { formatReal } from "../src/run/format.ts";
import frameFixture from "../../viewer/tests/fixtures/session-frame.txt?raw";

const colony = JSON.stringify({
  apiVersion: "microsimulator.org/v1alpha1",
  kind: "Model",
  metadata: { name: "colony" },
  spec: {
    strains: [{ name: "cell", growth: 0.5, founders: [{}] }],
    numerics: { timeStep: 0.05 },
  },
});

const settings: RunSettings = {
  seed: "7",
  timeStep: "0.02",
  stopSteps: "",
  stopCells: "",
  backend: "CPU",
  stepsPerFrame: "1",
};

describe("reading a document", () => {
  it("gives the run a model describes, with its defaults written out", () => {
    const open = readDocument(colony, "/models/colony.model.json");
    expect(open.path).toBe("/models/colony.model.json");
    expect(open.document.kind).toBe("Model");
    expect(open.run.kind).toBe("Run");
    expect(open.run.spec.seed).toBe("0");
    expect(open.run.spec.model?.spec?.title).toBe("colony");
    expect(open.issues).toEqual([]);
  });

  it("keeps a model that cannot run, with what stops it", () => {
    const twice = JSON.parse(colony);
    twice.spec.strains.push(twice.spec.strains[0]);
    const open = readDocument(JSON.stringify(twice), null);
    expect(open.issues.map((issue) => issue.path)).toEqual([
      "$.spec.strains[1].name",
    ]);
  });

  it("rejects what is no Model and no Run", () => {
    expect(() => readDocument("{", null)).toThrowError();
    expect(() =>
      readDocument('{"apiVersion":"v1","kind":"List","items":[]}', null),
    ).toThrowError("no Model and no Run");
    expect(() => readDocument('{"kind":"Model"}', null)).toThrowError();
  });
});

describe("the run a person's settings make", () => {
  const run = readDocument(colony, null).run;

  it("states the seed, time step, backend, and stop rule they set", () => {
    const made = runWith(run, {
      ...settings,
      stopSteps: "200",
      stopCells: "64",
    });
    expect(made).toMatchObject({
      kind: "Run",
      spec: {
        seed: "7",
        timeStep: 0.02,
        backend: { type: "CPU" },
        stop: { steps: 200, cellCount: 64 },
      },
    });
  });

  it("states no stop rule when none is set", () => {
    const made = runWith(
      { ...run, spec: { ...run.spec, stop: { steps: 5 } } },
      settings,
    );
    expect(made).not.toHaveProperty("spec.stop");
  });

  it.each<[Partial<RunSettings>, string]>([
    [{ seed: "-1" }, "seed"],
    [{ seed: "1.5" }, "seed"],
    [{ timeStep: "" }, "this model states none"],
    [{ timeStep: "0" }, "above zero"],
    [{ timeStep: "fast" }, "above zero"],
    [{ stopSteps: "2.5" }, "Stop after steps"],
    [{ stopCells: "0" }, "Stop at cells"],
  ])("says what is wrong with %j", (change, message) => {
    expect(runWith(run, { ...settings, ...change })).toContain(message);
  });
});

describe("a real of a document", () => {
  it("is written as the shortest decimal of its binary32 value", () => {
    expect(formatReal(Math.fround(0.05))).toBe("0.05");
    expect(formatReal(Math.fround(0.1))).toBe("0.1");
    expect(formatReal(1e-6)).toBe("0.000001");
    expect(formatReal(120)).toBe("120");
    expect(formatReal(Math.fround(3.505))).toBe("3.505");
  });
});

describe("a frame from the engine", () => {
  it("is read from a length, a header, and its levels", async () => {
    const [header = "", hex = ""] = frameFixture.split("\n");
    const text = new TextEncoder().encode(header);
    const levels = Uint8Array.from(hex.match(/../g) ?? [], (pair) =>
      Number.parseInt(pair, 16),
    );
    const message = new Uint8Array(4 + text.length + levels.length);
    new DataView(message.buffer).setUint32(0, text.length, true);
    message.set(text, 4);
    message.set(levels, 4 + text.length);

    const frame = await decodeFrame(message.buffer);
    expect(frame.completedSteps).toBe(0);
    expect(frame.scene.cells).toHaveLength(1);
    expect(frame.scene.signalGrid?.shape).toEqual([4, 4, 1]);
    expect(frame.scene.signalGrid?.levels[16]).toBe(0.75);
  });
});

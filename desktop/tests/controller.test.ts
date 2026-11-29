import { describe, expect, it } from "vitest";

import {
  channelDisplay,
  defaultDisplay,
  rangeOf,
  runWith,
  settingsProblems,
  type RunSettings,
} from "../src/app/controller.ts";
import { readDocument } from "../src/document/document.ts";
import { formatReal } from "../src/app/format.ts";
import { decodeFrame } from "../src/engine/tauri.ts";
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
  timeStep: 0.02,
  stopSteps: undefined,
  stopCells: undefined,
  backend: "CPU",
  stepsPerFrame: 1,
};

describe("reading a document", () => {
  it("gives the run a model describes, with its defaults written out", () => {
    const open = readDocument(colony, "/models/colony.model.json");
    expect(open.path).toBe("/models/colony.model.json");
    expect(open.document.kind).toBe("Model");
    expect(open.run?.kind).toBe("Run");
    expect(open.run?.spec.seed).toBe("0");
    expect(open.effective.spec?.title).toBe("colony");
    expect(open.dirty).toBe(false);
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
    expect(() =>
      readDocument(
        '{"apiVersion":"microsimulator.org/v1alpha1","kind":"Run","metadata":{"name":"r"},"spec":{"modelRef":{"name":"m"}}}',
        null,
      ),
    ).toThrowError("in another file");
  });
});

describe("the run a person's settings make", () => {
  const run = readDocument(colony, null).run!;

  it("states the seed, time step, backend, and stop rule they set", () => {
    const made = runWith(run, { ...settings, stopSteps: 200, stopCells: 64 });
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

  it.each<[Partial<RunSettings>, keyof RunSettings, string]>([
    [{ seed: "-1" }, "seed", "whole number"],
    [{ seed: "1.5" }, "seed", "whole number"],
    [{ seed: "18446744073709551616" }, "seed", "below 2 to the 64th"],
    [{ timeStep: undefined }, "timeStep", "This model states none"],
    [{ timeStep: 0 }, "timeStep", "above zero"],
  ])("says what is wrong with %j", (change, setting, message) => {
    const changed = { ...settings, ...change };
    expect(settingsProblems(changed)[setting]).toContain(message);
    expect(runWith(run, changed)).toContain(message);
  });

  it("finds nothing wrong with settings that can run", () => {
    expect(settingsProblems(settings)).toEqual({});
  });
});

describe("what the stage shows", () => {
  it("blends the first few channels, each in a tint of its own", () => {
    expect(channelDisplay(defaultDisplay, "species", 0)).toEqual({
      enabled: true,
      tint: "#ff0000",
    });
    expect(channelDisplay(defaultDisplay, "species", 2).enabled).toBe(false);
    expect(channelDisplay(defaultDisplay, "signals", 2).enabled).toBe(true);
    const changed = {
      ...defaultDisplay,
      composite: {
        species: { 2: { enabled: true, tint: "#00ffff" } },
        signals: {},
      },
    };
    expect(channelDisplay(changed, "species", 2).tint).toBe("#00ffff");
  });

  it("spans the values on show until a range is fixed", () => {
    expect(rangeOf(defaultDisplay, "signals", 0)).toEqual({
      mode: "automatic",
    });
    const fixed = { mode: "fixed", minimum: 0, maximum: 10 } as const;
    const display = { ...defaultDisplay, ranges: { "signals:1": fixed } };
    expect(rangeOf(display, "signals", 1)).toEqual(fixed);
    expect(rangeOf(display, "species", 1)).toEqual({ mode: "automatic" });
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

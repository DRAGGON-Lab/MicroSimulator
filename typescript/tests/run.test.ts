// A model stated with the builders is run by the engine, as `model.run` runs
// one in Python and C++. The engine is native, so these tests are skipped
// where its addon has not been built.

import { existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { afterAll, describe, expect, it } from "vitest";

import {
  abs,
  cell,
  growthYield,
  layout,
  linearLoad,
  model,
  monod,
  signal,
  strain,
  uniform,
} from "../src/index.ts";

const addon = join(import.meta.dirname, "../../node/build/microsimulator.node");
const scratch = mkdtempSync(join(tmpdir(), "microsimulator-model-"));
afterAll(() => rmSync(scratch, { recursive: true, force: true }));

// The trap of the repository's quick start.
function trap() {
  const nutrient = signal("nutrient");
  const ecoli = strain("E. coli")
    .grows(monod(nutrient, { rate: 1, half: 5 }))
    .consumes(nutrient, growthYield(0.5))
    .dividesAt(uniform(3.2, 3.8), "XY");
  const chip = layout({
    boxes: [
      { low: [0, 0, 0], high: [20, 120, 1.5] },
      { low: [20, 50, 0], high: [60, 70, 1.5] },
    ],
    size: [60, 120],
    ports: [{ side: "YLower", speed: 20 }, { side: "YUpper" }],
  })
    .carrying(nutrient, { diffusion: 40, inlet: 10, initial: 10 })
    .removingCellsWhere(abs(cell.y.minus(60)).greaterThan(50));
  return model("trap")
    .inside(chip)
    .inoculate(ecoli, [{ position: [55, 60, 0.75], length: 3.5 }])
    .mechanics({ load: linearLoad(200) });
}

describe.skipIf(!existsSync(addon))("running a model", () => {
  it("runs to its step count and writes the checkpoint it states", async () => {
    const output = join(scratch, "trap.json");
    const report = await trap().run({
      seed: 42,
      timeStep: 0.02,
      stop: { steps: 100 },
      output: { path: output },
    });
    expect(report).toMatchObject({
      completedSteps: 100,
      stopReason: "stepLimit",
      output,
      periodicCheckpoints: [],
    });
    expect(report.time).toBeCloseTo(2, 4);
    expect(report.cellCount).toBeGreaterThan(1);

    // The checkpoint holds the run the builder states.
    const checkpoint = JSON.parse(readFileSync(output, "utf8")) as {
      controller: { definition: { spec: { seed: string } } };
    };
    expect(checkpoint.controller.definition.spec.seed).toBe("42");

    await expect(
      trap().run({
        timeStep: 0.02,
        stop: { steps: 1 },
        output: { path: output },
      }),
    ).rejects.toMatchObject({ code: "MS_IO_ERROR" });
  });

  it("is repeated exactly by the same seed, and ended by a signal", async () => {
    const options = { seed: 7, timeStep: 0.02, stop: { steps: 150 } };
    const first = await trap().run(options);
    expect(await trap().run(options)).toEqual(first);
    expect(first.output).toBeNull();

    const ended = await trap().run(options, { signal: AbortSignal.abort() });
    expect(ended).toMatchObject({
      completedSteps: 0,
      stopReason: "interrupted",
    });
  });
});

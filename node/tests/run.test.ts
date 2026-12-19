// The engine runs the documents of the specification: a run goes to its end
// off the JavaScript thread, writes its checkpoints, and reports where it
// arrived.

import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { afterAll, describe, expect, it } from "vitest";

import { EngineError, run, validateDocument, version } from "../src/index.ts";

const examples = join(import.meta.dirname, "../../spec/v1alpha1/examples");
const scratch = mkdtempSync(join(tmpdir(), "microsimulator-engine-"));
afterAll(() => rmSync(scratch, { recursive: true, force: true }));

interface Colony {
  spec: {
    stop: { steps?: number; cellCount?: number };
    backend: { type: string };
    checkpoint: { every: number };
    output?: { path: string };
  };
}

// The colony of the specification's examples, on the CPU, writing to `name`
// under the scratch folder, or nowhere.
function colony(name?: string): Colony {
  const document = JSON.parse(
    readFileSync(join(examples, "colony.run.json"), "utf8"),
  ) as Colony;
  document.spec.backend = { type: "CPU" };
  if (name === undefined) {
    delete document.spec.output;
    document.spec.checkpoint = { every: 0 };
  } else {
    document.spec.output = { path: join(scratch, name) };
  }
  return document;
}

describe("the engine", () => {
  it("states its version", () => {
    expect(version()).toMatch(/^\d+\.\d+\.\d+/);
  });

  it("says what stops a document from being run", () => {
    expect(validateDocument(colony())).toEqual([]);
    const twice = {
      apiVersion: "microsimulator.org/v1alpha1",
      kind: "Model",
      metadata: { name: "twice" },
      spec: { strains: [{ name: "cell" }, { name: "cell" }] },
    };
    const [issue] = validateDocument(JSON.stringify(twice));
    expect(issue?.path).toBe("$.spec.strains[1].name");
    expect(issue?.message).toContain("named twice");
    expect(() => validateDocument("{")).toThrowError(EngineError);
  });

  it("runs a run to its end and writes its checkpoints", async () => {
    const report = await run(colony("colony.json"));
    expect(report.completedSteps).toBe(400);
    expect(report.stopReason).toBe("stepLimit");
    expect(report.time).toBeCloseTo(10, 4);
    expect(report.cellCount).toBeGreaterThan(1);
    expect(report.output).toBe(join(scratch, "colony.json"));
    expect(report.periodicCheckpoints).toEqual(
      [100, 200, 300, 400].map((step) =>
        join(scratch, `colony.step-00000${step}.json`),
      ),
    );
    const checkpoint = JSON.parse(readFileSync(report.output!, "utf8")) as {
      provenance: { run: { status: string; completed_steps: number } };
    };
    expect(checkpoint.provenance.run).toMatchObject({
      status: "complete",
      completed_steps: 400,
    });

    // Checkpoints that exist fail a run unless it is told to replace them.
    await expect(run(colony("colony.json"))).rejects.toMatchObject({
      name: "EngineError",
      code: "MS_IO_ERROR",
    });
    const again = await run(colony("colony.json"), { overwrite: true });
    expect(again).toEqual(report);
  });

  it("takes a document as text, and writes nothing for a run with no output", async () => {
    const document = colony();
    document.spec.stop = { steps: 1000, cellCount: 4 };
    const report = await run(JSON.stringify(document));
    expect(report.stopReason).toBe("cellCount");
    expect(report.cellCount).toBeGreaterThanOrEqual(4);
    expect(report.completedSteps).toBeLessThan(1000);
    expect(report.output).toBeNull();
    expect(report.periodicCheckpoints).toEqual([]);
  });

  it("leaves the JavaScript thread free, and ends a run that is interrupted", async () => {
    const document = colony();
    document.spec.stop = { steps: 2 ** 40 };
    const controller = new AbortController();
    const running = run(document, { signal: controller.signal });
    let ticks = 0;
    const timer = setInterval(() => ticks++, 1);
    await new Promise((resolve) => setTimeout(resolve, 50));
    clearInterval(timer);
    expect(ticks).toBeGreaterThan(0);
    controller.abort();
    const report = await running;
    expect(report.stopReason).toBe("interrupted");
    expect(report.completedSteps).toBeLessThan(2 ** 40);

    // A signal that has fired ends the run before its first step.
    const ended = await run(document, { signal: AbortSignal.abort() });
    expect(ended.completedSteps).toBe(0);
    expect(ended.stopReason).toBe("interrupted");
  });

  it("refuses what cannot be run, naming the status", async () => {
    await expect(run("{")).rejects.toBeInstanceOf(EngineError);
    await expect(run("{")).rejects.toMatchObject({
      code: "MS_INVALID_DOCUMENT",
    });
    const open = colony();
    open.spec.stop = {};
    await expect(run(open)).rejects.toMatchObject({
      code: "MS_INVALID_DOCUMENT",
      message: expect.stringContaining("stop.steps") as string,
    });
    const absent = colony();
    absent.spec.backend = { type: "CUDA" };
    if (process.platform === "darwin") {
      await expect(run(absent)).rejects.toMatchObject({
        code: "MS_BACKEND_UNAVAILABLE",
      });
    }
  });
});

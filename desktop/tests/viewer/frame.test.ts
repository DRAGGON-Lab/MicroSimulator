import { describe, expect, it } from "vitest";

import { parseFrame } from "../../src/viewer/frame.ts";

const SCENE = {
  backend: {
    device: "host",
    device_index: 0,
    kind: "cpu",
    name: "CPU reference",
    native: false,
  },
  cells: [] as unknown[],
  channel_metadata: { species: [], signals: [] as (string | null)[] },
  constraints: { boxes: [], cylinders: [], planes: [], spheres: [] },
  signal_grid: null as unknown,
  species_count: 0,
  time: 0,
};

const HEADER = {
  revision: 2,
  completed_steps: 8,
  biomass: 0 as unknown,
  growth: null as unknown,
  scene: SCENE,
  velocity: false,
};

const LEVELS = [0, 0.5, 1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 5.5];
const BYTES = new Float32Array(LEVELS).buffer;
const OPEN = { kind: "no_flux", values: [] };

/** A frame whose signal grid holds two signals on 2 by 1 by 3 sites. */
const GRID_HEADER = {
  ...HEADER,
  scene: {
    ...SCENE,
    channel_metadata: { species: [], signals: ["Nutrient", null] },
    signal_grid: {
      signal_count: 2,
      shape: [2, 1, 3],
      origin: [0, 0, 0],
      spacing: [1, 2, 0.5],
      boundaries: {
        x_lower: { kind: "fixed", values: [1, 0] },
        x_upper: OPEN,
        y_lower: OPEN,
        y_upper: OPEN,
        z_lower: OPEN,
        z_upper: OPEN,
      },
    },
  },
};

const read = (header: unknown, levels?: ArrayBuffer) =>
  parseFrame(JSON.stringify(header), levels);

describe("a session's frame", () => {
  it("says where the run stands and holds its scene", () => {
    const message = read(HEADER);
    expect(message.revision).toBe(2);
    expect(message.completedSteps).toBe(8);
    expect(message.frame.backend.kind).toBe("cpu");
    expect(message.frame.signalGrid).toBeNull();
  });

  it("reads total biomass even before a mechanical step", () => {
    const { frame } = read(HEADER);
    expect(frame.biomass).toBe(0);
    expect(frame.growth).toBeUndefined();
    for (const biomass of [-1, null, "1"]) {
      expect(() => read({ ...HEADER, biomass })).toThrow("$.biomass");
    }
  });

  it("rejects unknown fields and malformed scene data", () => {
    expect(() => read({ ...HEADER, source: "hidden" })).toThrow(
      /unknown keys.*source/,
    );
    expect(() => read({ ...HEADER, scene: { ...SCENE, time: -1 } })).toThrow(
      "$.scene.time",
    );
  });

  it("joins a frame's binary levels to the grid its header describes", () => {
    const { frame } = read(GRID_HEADER, BYTES);
    const grid = frame.signalGrid;
    expect(grid?.signalCount).toBe(2);
    expect(grid?.shape).toEqual([2, 1, 3]);
    expect(grid?.spacing).toEqual([1, 2, 0.5]);
    expect(grid?.boundaries.xLower).toEqual({ kind: "fixed", values: [1, 0] });
    expect(Array.from(grid?.levels ?? [])).toEqual(LEVELS);
    expect(grid?.velocityFaces).toBeUndefined();
    expect(frame.channelMetadata.signals).toEqual(["Nutrient", null]);
  });

  it("splits staggered face data after the signal levels", () => {
    const faces = Array.from({ length: 9 + 12 + 8 }, (_, i) => i - 5);
    const packet = new Float32Array([...LEVELS, ...faces]).buffer;
    const header = { ...GRID_HEADER, velocity: true };
    const grid = read(header, packet).frame.signalGrid;
    expect(Array.from(grid!.levels)).toEqual(LEVELS);
    expect(grid!.velocityFaces!.map((a) => [a.length, a[0]])).toEqual([
      [9, -5],
      [12, 4],
      [8, 16],
    ]);
    expect(() => read(header, BYTES)).toThrow("expected 164 bytes, got 48");
  });

  it("refuses levels that are missing, short, not finite or unannounced", () => {
    expect(() => read(GRID_HEADER)).toThrow("levels did not arrive");
    expect(() => read(GRID_HEADER, BYTES.slice(4))).toThrow(
      "expected 48 bytes, got 44",
    );
    const altered = BYTES.slice(0);
    new Float32Array(altered)[0] = Number.NaN;
    expect(() => read(GRID_HEADER, altered)).toThrow("expected finite values");
    expect(() => read(HEADER, BYTES)).toThrow(
      "levels arrived for a frame without a grid",
    );
  });

  it("joins mechanical measurements by slot and rejects incomplete reports", () => {
    const cell = {
      id: "1",
      parent_id: null,
      slot: 0,
      position: [0, 0, 0],
      direction: [1, 0, 0],
      length: 2,
      radius: 0.5,
      growth_rate: 1,
      cell_type: 0,
      fixed: false,
      species: [],
    };
    const header = {
      ...HEADER,
      biomass: 2.5,
      growth: { axial_loads: [15], loaded_rates: [0.25] },
      scene: { ...SCENE, cells: [cell] },
    };
    const { frame } = read(header);
    expect(frame.biomass).toBe(2.5);
    expect(frame.growth).toEqual({ axialLoads: [15], loadedRates: [0.25] });
    for (const loaded_rates of [[], [1, 2], [null]]) {
      expect(() =>
        read({ ...header, growth: { axial_loads: [15], loaded_rates } }),
      ).toThrow("$.growth.loaded_rates");
    }
  });
});

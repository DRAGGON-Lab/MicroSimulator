import canonicalize from "canonicalize";
import { describe, expect, it } from "vitest";

import { parseFrame } from "../../src/viewer/frame.ts";

const FRAME = {
  backend: {
    device: "host",
    device_index: 0,
    kind: "cpu",
    name: "CPU reference",
    native: false,
  },
  cells: [],
  constraints: { boxes: [], cylinders: [], planes: [], spheres: [] },
  signal_grid: null,
  species_count: 0,
  time: 0,
};

async function scene(cells: unknown[] = []): Promise<Record<string, unknown>> {
  const frame = { ...FRAME, cells };
  const canonical = canonicalize(frame);
  if (canonical === undefined) {
    throw new Error("fixture is not canonicalizable");
  }
  const digest = await crypto.subtle.digest(
    "SHA-256",
    new TextEncoder().encode(canonical),
  );
  return {
    format: "microsimulator-scene",
    version: 2,
    producer: { name: "microsimulator", version: "0.1.0" },
    integrity: {
      algorithm: "sha256",
      frame: [...new Uint8Array(digest)]
        .map((byte) => byte.toString(16).padStart(2, "0"))
        .join(""),
    },
    frame,
  };
}

const LEVELS = [0, 0.5, 1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 5.5];

/** A frame whose signal grid, two signals on 2 by 1 by 3 sites, travels as bytes. */
async function gridFrame(): Promise<{
  header: Record<string, unknown>;
  bytes: ArrayBuffer;
}> {
  const bytes = new Float32Array(LEVELS).buffer;
  const digest = await crypto.subtle.digest("SHA-256", bytes);
  const open = { kind: "no_flux", values: [] };
  return {
    bytes,
    header: {
      type: "frame",
      revision: 3,
      completed_steps: 5,
      playing: false,
      checkpoint_enabled: false,
      scene: await scene(),
      signal_grid: {
        signal_count: 2,
        shape: [2, 1, 3],
        origin: [0, 0, 0],
        spacing: [1, 2, 0.5],
        boundaries: {
          x_lower: { kind: "fixed", values: [1, 0] },
          x_upper: open,
          y_lower: open,
          y_upper: open,
          z_lower: open,
          z_upper: open,
        },
        labels: ["Nutrient", null],
        levels: {
          encoding: "float32-le",
          byte_length: bytes.byteLength,
          sha256: [...new Uint8Array(digest)]
            .map((byte) => byte.toString(16).padStart(2, "0"))
            .join(""),
        },
      },
    },
  };
}

describe("a session's frame", () => {
  it("verifies embedded scene documents", async () => {
    const message = await parseFrame(
      JSON.stringify({
        type: "frame",
        revision: 2,
        completed_steps: 8,
        playing: true,
        checkpoint_enabled: false,
        scene: await scene(),
        signal_grid: null,
      }),
    );
    expect(message.revision).toBe(2);
    expect(message.completedSteps).toBe(8);
    expect(message.frame.backend.kind).toBe("cpu");
  });

  it("reads total biomass even before a mechanical step", async () => {
    const { header, bytes } = await gridFrame();
    header.biomass = 0;
    const { frame } = await parseFrame(JSON.stringify(header), bytes);
    expect(frame.biomass).toBe(0);
    for (const value of [-1, null, "1"]) {
      header.biomass = value;
      await expect(parseFrame(JSON.stringify(header), bytes)).rejects.toThrow(
        "$.biomass",
      );
    }
  });

  it("rejects unknown fields and malformed scene data", async () => {
    await expect(
      parseFrame(
        JSON.stringify({
          type: "frame",
          revision: 0,
          completed_steps: 0,
          playing: false,
          checkpoint_enabled: false,
          scene: await scene(),
          signal_grid: null,
          source: "hidden",
        }),
      ),
    ).rejects.toThrow(/unknown keys.*source/);

    const document = await scene();
    (document.frame as { time: number }).time = 1;
    await expect(
      parseFrame(
        JSON.stringify({
          type: "frame",
          revision: 0,
          completed_steps: 0,
          playing: false,
          checkpoint_enabled: false,
          scene: document,
          signal_grid: null,
        }),
      ),
    ).rejects.toThrow("frame digest does not match");
  });

  it("joins a frame's binary levels to the grid its header describes", async () => {
    const { header, bytes } = await gridFrame();
    const message = await parseFrame(JSON.stringify(header), bytes);
    const grid = message.frame.signalGrid;
    expect(grid).not.toBeNull();
    expect(grid?.signalCount).toBe(2);
    expect(grid?.shape).toEqual([2, 1, 3]);
    expect(grid?.spacing).toEqual([1, 2, 0.5]);
    expect(grid?.boundaries.xLower).toEqual({ kind: "fixed", values: [1, 0] });
    expect(Array.from(grid?.levels ?? [])).toEqual(LEVELS);
    expect(message.frame.channelMetadata.signals).toEqual(["Nutrient", null]);
  });

  it("verifies and splits staggered face data after the signal levels", async () => {
    const { header, bytes } = await gridFrame();
    const faces = Float32Array.from({ length: 9 + 12 + 8 }, (_, i) => i - 5);
    const hash = await crypto.subtle.digest("SHA-256", faces.buffer);
    Object.assign(header.signal_grid as object, {
      velocity_faces: {
        encoding: "float32-le",
        byte_length: faces.byteLength,
        sha256: Array.from(new Uint8Array(hash), (b) =>
          b.toString(16).padStart(2, "0"),
        ).join(""),
      },
    });
    const packet = new Uint8Array(bytes.byteLength + faces.byteLength);
    packet.set(new Uint8Array(bytes));
    packet.set(new Uint8Array(faces.buffer), bytes.byteLength);
    const encoded = JSON.stringify(header);
    const message = await parseFrame(encoded, packet.buffer);
    const grid = message.frame.signalGrid;
    expect(Array.from(grid!.levels)).toEqual(LEVELS);
    expect(grid!.velocityFaces!.map((a) => [a.length, a[0]])).toEqual([
      [9, -5],
      [12, 4],
      [8, 16],
    ]);
    packet[packet.byteLength - 1] = 255;
    await expect(parseFrame(encoded, packet.buffer)).rejects.toThrow(
      "velocity digest",
    );
  });

  it("refuses levels that are missing, short, altered or unannounced", async () => {
    const { header, bytes } = await gridFrame();
    const encoded = JSON.stringify(header);
    await expect(parseFrame(encoded)).rejects.toThrow("levels did not arrive");
    await expect(parseFrame(encoded, bytes.slice(4))).rejects.toThrow(
      "expected 48 bytes, got 44",
    );
    const altered = bytes.slice(0);
    new Float32Array(altered)[0] = 9;
    await expect(parseFrame(encoded, altered)).rejects.toThrow(
      "level digest does not match",
    );
    const grid = header.signal_grid as { levels: { byte_length: number } };
    grid.levels.byte_length = 44;
    await expect(parseFrame(JSON.stringify(header), bytes)).rejects.toThrow(
      "expected 48 bytes for the grid",
    );

    const plain = JSON.stringify({
      type: "frame",
      revision: 0,
      completed_steps: 0,
      playing: false,
      checkpoint_enabled: false,
      scene: await scene(),
      signal_grid: null,
    });
    await expect(parseFrame(plain, bytes)).rejects.toThrow(
      "levels arrived for a frame without a grid",
    );
    await expect(
      parseFrame(plain.replace('"frame"', '"error"'), bytes),
    ).rejects.toThrow("expected a frame");
  });
});

it("joins mechanical measurements by slot and rejects incomplete reports", async () => {
  const { header, bytes } = await gridFrame();
  header.scene = await scene([
    {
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
    },
  ]);
  header.growth = { axial_loads: [15], loaded_rates: [0.25] };
  header.biomass = 2.5;
  const { frame } = await parseFrame(JSON.stringify(header), bytes);
  expect(frame.biomass).toBe(2.5);
  expect(frame.growth).toEqual({ axialLoads: [15], loadedRates: [0.25] });
  for (const loaded_rates of [[], [1, 2], [null]]) {
    header.growth = { axial_loads: [15], loaded_rates };
    await expect(parseFrame(JSON.stringify(header), bytes)).rejects.toThrow(
      "$.growth.loaded_rates",
    );
  }
});

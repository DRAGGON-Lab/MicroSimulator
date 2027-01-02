import { Group, InstancedMesh, Matrix4, Vector3 } from "three";
import {
  defaultMatrixDisplay,
  drawMatrix,
  wallPatch,
} from "../../src/viewer/matrix.ts";
import type { SceneSignalGrid } from "../../src/viewer/scene.ts";
import { describe, expect, it } from "vitest";

import { parseFrame } from "../../src/viewer/frame.ts";
import fixture from "../fixtures/session-frame.txt?raw";

// A frame the engine's session interface wrote, which
// tests/cpp/session_frame_test.cpp keeps current: the header on the first
// line and the bytes that follow it, in hexadecimal, on the second.
const [header = "", hex = ""] = fixture.split("\n");

function bytes(digits: string): ArrayBuffer {
  const held = new Uint8Array(digits.length / 2);
  for (let index = 0; index < held.length; index += 1) {
    held[index] = Number.parseInt(digits.slice(2 * index, 2 * index + 2), 16);
  }
  return held.buffer;
}

describe("a frame of the session interface", () => {
  it("is read by the app", () => {
    const message = parseFrame(header, bytes(hex));
    expect(message.revision).toBe(0);
    expect(message.completedSteps).toBe(0);
    expect(message.frame.cells).toHaveLength(1);
    const grid = message.frame.signalGrid;
    expect(grid?.shape).toEqual([4, 4, 1]);
    expect(grid?.signalCount).toBe(2);
    expect(grid?.levels).toHaveLength(32);
    expect(grid?.levels[0]).toBe(0.25);
    expect(grid?.levels[16]).toBe(0.75);
    expect(message.frame.channelMetadata.signals).toEqual([
      "Nutrient",
      "Extracellular cue",
    ]);
  });

  it("is rejected when its levels do not fill its grid", () => {
    expect(() => parseFrame(header, bytes(hex.slice(8)))).toThrow(
      "expected 128 bytes, got 124",
    );
  });
});

it("projects EPS onto the right cells and separates free and wall-bound fragments", () => {
  const held = JSON.parse(header);
  held.scene.matrix = [
    {
      signal: 1,
      mobile_amount: 4,
      coatings: [{ slot: 0, amount: 1, thickness: 0.125 }],
      film: [
        { face: 4, amount: 0.5 },
        { face: 5, amount: 1e-12 },
      ],
      fragments: [0, 1].map((i) => ({
        id: String(i + 2),
        position: [i, 2, 3],
        radius: 0.25,
        amount: 1,
        wall_links: i,
        wall_tension: 0,
      })),
    },
  ];
  const { frame } = parseFrame(JSON.stringify(held), bytes(hex));
  expect(frame.matrix?.[0]?.mobileAmount).toBe(4);
  const group = new Group();
  drawMatrix(group, frame, defaultMatrixDisplay);
  expect(group.children).toHaveLength(6);
  const matrix = new Matrix4();
  const cylinder = group.children[0] as InstancedMesh;
  cylinder.getMatrixAt(0, matrix);
  expect(new Vector3().setFromMatrixScale(matrix).x).toBeCloseTo(
    frame.cells[0]!.radius + 0.125,
  );
  expect((group.children[5] as InstancedMesh).count).toBe(1);
  const attached = new Group();
  const bounds = drawMatrix(attached, frame, {
    ...defaultMatrixDisplay,
    coating: false,
    film: false,
    free: false,
  });
  expect(attached.children).toHaveLength(1);
  expect(bounds.getCenter(new Vector3()).toArray()).toEqual([1, 2, 3]);
  expect(bounds.getSize(new Vector3()).x).toBeCloseTo(0.5);
});

it("places both sides of each anisotropic grid axis relative to the site centre", () => {
  const { frame } = parseFrame(header, bytes(hex));
  expect(frame.matrix).toBeUndefined();
  const grid: SceneSignalGrid = {
    ...frame.signalGrid!,
    origin: [1, 2, 3],
    spacing: [2, 4, 6],
    shape: [2, 3, 4],
  };
  // Site (1, 2, 1) is at (3, 10, 9).
  const centers = [
    [2, 10, 9],
    [4, 10, 9],
    [3, 8, 9],
    [3, 12, 9],
    [3, 10, 6],
    [3, 10, 12],
  ];
  for (const [side, expected] of centers.entries()) {
    const patch = wallPatch(grid, 6 * 21 + side);
    expect(new Vector3().setFromMatrixPosition(patch).toArray()).toEqual(
      expected,
    );
    expect(
      new Vector3(0, 0, 1)
        .transformDirection(patch)
        .getComponent(Math.floor(side / 2)),
    ).toBe(side % 2 === 0 ? 1 : -1);
    expect(patch.determinant()).toEqual([24, 24, 12, 12, 8, 8][side]);
  }
});

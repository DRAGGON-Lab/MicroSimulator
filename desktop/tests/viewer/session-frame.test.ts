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

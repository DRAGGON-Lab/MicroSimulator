import { describe, expect, it } from "vitest";

import { changeRamps } from "../../src/viewer/flow-layer.ts";

// How bright a stop is, as the eye weighs its channels.
function brightness(stop: readonly number[]): number {
  return 0.2126 * stop[0]! + 0.7152 * stop[1]! + 0.0722 * stop[2]!;
}

describe("the colors of a flow's change", () => {
  it("leave no change clear on both grounds", () => {
    expect(changeRamps.dark[0]![3]).toBe(0);
    expect(changeRamps.light[0]![3]).toBe(0);
  });

  it("grow more opaque with the change", () => {
    for (const ramp of Object.values(changeRamps)) {
      const opacities = ramp.map((stop) => stop[3]);
      expect(opacities).toEqual(opacities.toSorted((a, b) => a - b));
    }
  });

  it("move away from the ground: brighter on the dark, darker on the light", () => {
    const most = (ramp: (typeof changeRamps)["dark"]) => ramp[ramp.length - 1]!;
    expect(brightness(most(changeRamps.dark))).toBeGreaterThan(
      brightness(changeRamps.dark[1]!),
    );
    expect(brightness(most(changeRamps.light))).toBeLessThan(
      brightness(changeRamps.light[1]!),
    );
  });
});

import { expect, it } from "vitest";

import { openBoxBounds } from "../../src/viewer/open-box.ts";
import type { ScenePlaneConstraint } from "../../src/viewer/scene.ts";

const planes: ScenePlaneConstraint[] = [
  { id: "1", point: [0, 0, 2], inwardNormal: [0, 0, 1], coefficient: 1 },
  { id: "2", point: [-8, 0, 0], inwardNormal: [1, 0, 0], coefficient: 1 },
  { id: "3", point: [12, 0, 0], inwardNormal: [-1, 0, 0], coefficient: 1 },
  { id: "4", point: [0, -15, 0], inwardNormal: [0, 1, 0], coefficient: 1 },
  { id: "5", point: [0, 25, 0], inwardNormal: [0, -1, 0], coefficient: 1 },
];

it("keeps the floor and footprint fixed as the colony rises", () => {
  for (const [top, height] of [
    [-Infinity, 7],
    [3, 7],
    [50, 51],
  ] as const) {
    const box = openBoxBounds(planes, top);
    expect(box?.min.toArray()).toEqual([-8, -15, 2]);
    expect(box?.max.toArray()).toEqual([12, 25, height]);
  }
});

it("leaves incomplete, inverted and oblique arrangements alone", () => {
  expect(openBoxBounds(planes.slice(1), 5)).toBeNull();
  for (const inwardNormal of [
    [0, 0, -1],
    [0, 1, 1],
    [1, 0, 0],
  ] as const) {
    expect(
      openBoxBounds([{ ...planes[0]!, inwardNormal }, ...planes.slice(1)], 5),
    ).toBeNull();
  }
});
